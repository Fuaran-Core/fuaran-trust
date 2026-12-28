// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

namespace Fuaran.Trust

open System
open Fuaran.Core
open Fuaran.Policy
open Fuaran.AI

/// Package-internal UTF-16 code-unit and string validation helpers shared across `Fuaran.Trust`.
module internal TrustTextHelpers =

    /// Locale-independent UTF-16 code-unit ordinal comparison matching .NET `String.CompareOrdinal` and F* `list int` ordering.
    let compareOrdinal (left: string) (right: string) : int =
        let a = if isNull left then "" else left
        let b = if isNull right then "" else right
        let minLen = min a.Length b.Length
        let mutable i = 0
        let mutable diff = 0

        while i < minLen && diff = 0 do
            diff <- compare (int a.[i]) (int b.[i])
            i <- i + 1

        if diff <> 0 then diff else compare a.Length b.Length

    let sortOrdinal (items: string list) : string list = items |> List.sortWith compareOrdinal

    let sortUniqueOrdinal (items: string list) : string list =
        items |> List.distinct |> List.sortWith compareOrdinal

    let hasIllFormedUtf16 (text: string) : bool =
        not (isNull text) && (Hash.firstIllFormedUnit text).IsSome

    let isValidToken (text: string) : bool =
        not (isNull text) && text.Length > 0 && not (hasIllFormedUtf16 text)

/// Content address of a canonical governance policy document under the `fuaran-trust-sha256-v1` scheme.
type TrustHash =
    private
    | TrustHash of string

    /// Full scheme-prefixed content address (`fuaran-trust-sha256-v1:` followed by 64 lowercase hex digits).
    member this.Value =
        let (TrustHash v) = this
        v

    /// The 64 lowercase hexadecimal SHA-256 digits after the scheme prefix.
    member this.Hex =
        let (TrustHash v) = this
        v.Substring 23

    override this.ToString() = this.Value

[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module TrustHash =

    /// Canonical scheme identifier for version 1 trust policy content addresses.
    [<Literal>]
    let Scheme = "fuaran-trust-sha256-v1"

    [<Literal>]
    let internal Prefix = "fuaran-trust-sha256-v1:"

    /// Domain-separation prefix (terminated by NUL) prepended to canonical UTF-8 policy JSON before SHA-256.
    [<Literal>]
    let DomainSeparator = "fuaran-trust-sha256-v1\u0000"

    let private isLowerHex (s: string) : bool =
        s.Length = 64
        && s |> Seq.forall (fun c -> (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))

    /// Build a `TrustHash` from verified 64-character lowercase SHA-256 hex.
    let internal ofVerifiedHex (hex: string) : TrustHash = TrustHash(Prefix + hex)

    /// Parse and validate a `fuaran-trust-sha256-v1:` content address string.
    let tryParse (text: string) : Result<TrustHash, string> =
        if isNull text then
            Error "trust hash is null"
        elif not (text.StartsWith Prefix) then
            Error("trust hash must start with '" + Prefix + "'")
        else
            let hex = text.Substring Prefix.Length

            if isLowerHex hex then
                Ok(TrustHash text)
            else
                Error "trust hash digest must be 64 lowercase hexadecimal characters"

    /// Render a `TrustHash` to its canonical string representation.
    let value (hash: TrustHash) : string = hash.Value

/// Verified, non-empty caller or tenant scope identifier binding disclosed items, passages, and `ModelInput`.
type ResolvedScope =
    private
    | ResolvedScope of string

    member this.Value =
        let (ResolvedScope s) = this
        s

    override this.ToString() = this.Value

[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module ResolvedScope =

    /// Validate and construct a `ResolvedScope` from a non-empty, well-formed UTF-8 identifier with no leading or trailing whitespace.
    let tryCreate (scopeId: string) : Result<ResolvedScope, string> =
        if isNull scopeId || String.IsNullOrWhiteSpace scopeId then
            Error "resolved scope must be non-empty"
        elif scopeId.Trim() <> scopeId then
            Error "resolved scope must not carry leading or trailing whitespace"
        elif TrustTextHelpers.hasIllFormedUtf16 scopeId then
            Error "resolved scope contains ill-formed UTF-16"
        else
            Ok(ResolvedScope scopeId)

    /// Render a `ResolvedScope` to its canonical string identifier.
    let value (scope: ResolvedScope) : string = scope.Value

/// Propagation stance of a `Restricted` policy rule across downstream derivations.
[<RequireQualifiedAccess>]
type TrustMode =
    /// Governs direct egress of items carrying this policy reference without tainting downstream derivations.
    | Plain
    /// Propagates across downstream derivations until cleared by an entitled `DeclassificationRoutine`.
    | TaintPropagating

/// One restricted disclosure policy rule declared inside a `TrustPolicyDocument`.
type TrustPolicyRule = {
    PolicyRef: string
    Mode: TrustMode
    PermittedSurfaces: Set<string>
    PermittedPurposes: Set<string> option
    MinimumViewerLevel: string option
    ContributorScope: string option
}

/// Declared deterministic operation allowed to clear upstream taint for entitled contributor scopes and operation versions.
type DeclassificationRoutine = {
    OperationId: string
    /// Empty clears all versions (`unnarrowed_is_version_blind`); non-empty clears only named versions and never `None` (`unnamed_version_clears_nothing`).
    Versions: Set<string>
    /// Contributor scopes accepting this routine; unscoped policies clear under any declared routine at a matching version.
    AcceptedScopes: Set<string>
    Rationale: string
    BudgetKey: string option
}

/// Canonical, content-addressed governance policy document (`formatVersion = 1`).
type TrustPolicyDocument = {
    FormatVersion: int
    DocumentId: string
    /// Optional companion `Fuaran.Policy` content address binding effect-ceiling governance to data governance.
    EffectPolicy: PolicyHash option
    /// Viewer privilege vocabulary ordered strictly from least-privileged (index 0) to highest-privileged.
    ViewerLevels: string list
    /// Declared egress surface vocabulary.
    Surfaces: string list
    /// Declared request purpose vocabulary.
    Purposes: string list
    /// Subset of `Surfaces` permitting derivations tainted by ephemeral ad-hoc scratch inputs (`AdHocDerived = true`).
    AdHocPermittedSurfaces: Set<string>
    Policies: Map<string, TrustPolicyRule>
    DeclassificationRoutines: Map<string, DeclassificationRoutine>
    /// Maximum allowed declassification crossings per budget key, evaluated purely over caller-supplied counter snapshots.
    Budgets: Map<string, int64>
}

/// Classification carried by a governed item, node, column, or passage.
[<RequireQualifiedAccess>]
type TrustClassification =
    /// Disclosable at any declared surface (subject to request vocabulary validity and upstream taint).
    | Surfaceable
    /// Internal-only; never disclosable at any egress surface (`NotDisclosable "Internal"`).
    | Internal
    /// Governed by the named policy rule in `TrustPolicyDocument.Policies` (unknown references refuse fail-closed).
    | Restricted of policyRef: string

/// Egress request parameters evaluated against a `TrustPolicyDocument`.
type EgressContext = {
    Surface: string
    Purpose: string option
    ViewerLevel: string option
    /// Optional Cedar-shaped principal identifier (`Fuaran.Policy.EntityRef`) for caller audit correlation.
    Principal: EntityRef option
}

[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module EgressContext =

    /// Create an `EgressContext` for `surface` with optional `purpose` and `viewerLevel`.
    let create (surface: string) (purpose: string option) (viewerLevel: string option) : EgressContext = {
        Surface = surface
        Purpose = purpose
        ViewerLevel = viewerLevel
        Principal = None
    }

    /// Attach a `Fuaran.Policy.EntityRef` principal to `context`.
    let withPrincipal (principal: EntityRef) (context: EgressContext) : EgressContext = {
        context with
            Principal = Some principal
    }

/// Binary disclosure decision naming the withholding policy or fail-closed refusal code when denied, never any withheld value.
[<RequireQualifiedAccess>]
type DisclosureVerdict =
    | Disclosable
    | NotDisclosable of policyRef: string

/// Closed diagnostic reason classifying why a disclosure evaluation refused fail-closed.
[<RequireQualifiedAccess>]
type DisclosureRefusalReason =
    | InvalidDocument of detail: string
    | UndeclaredSurface of surface: string
    | UndeclaredPurpose of purpose: string
    | UndeclaredViewerLevel of viewerLevel: string
    | InternalClassification
    | UnknownPolicyRef of policyRef: string
    | SurfaceNotPermitted of policyRef: string
    | PurposeRequired of policyRef: string
    | PurposeNotPermitted of policyRef: string * purpose: string
    | ViewerLevelRequired of policyRef: string * minimumLevel: string
    | ViewerLevelInsufficient of policyRef: string * actualLevel: string * minimumLevel: string
    | UnknownNode of nodeId: string
    | InheritedTaint of policyRef: string * unsatisfiedScopes: string list
    | AdHocScratchTaint
    | InvalidBudgetSnapshot of detail: string
    | BudgetExhausted of budgetKey: string * operationId: string

/// Summary statistics over a matched population, separating value-revealing magnitudes from existence-level metadata.
type PopulationStats<'Magnitude, 'Existence> = {
    Minimum: 'Magnitude option
    Maximum: 'Magnitude option
    Mean: 'Magnitude option
    Existence: 'Existence
}

/// Partition of a ranked item population into true-rank disclosable items and value-blind withheld policy counts.
type PopulationDisclosure<'Item> = {
    /// Disclosable items paired with their original one-based rank (`1 .. N`).
    Disclosable: (int * 'Item) list
    /// Total number of withheld items.
    WithheldCount: int
    /// Withheld counts grouped by policy reference, sorted in ascending UTF-16 code-unit order.
    WithheldByPolicy: (string * int) list
}

/// Product join-semilattice element tracking inherited taint-propagating policy references and monotone ad-hoc scratch derivation.
type TaintLabel = internal {
    Refs: Set<string>
    AdHoc: bool
} with

    member this.PolicyRefs: Set<string> = this.Refs
    member this.AdHocDerived: bool = this.AdHoc

/// Abstract node in a derivation graph, decoupled from any concrete storage or warehouse record format.
type TrustNode = {
    NodeId: string
    Classification: TrustClassification
    /// Optional deterministic `(operationId, operationVersion option)` that produced this node.
    Operation: (string * string option) option
    /// Upstream node identifiers feeding into this node in the derivation graph.
    UpstreamIds: string list
    /// `true` when this node originates from an ephemeral user-uploaded scratch table or ad-hoc input.
    IsAdHocScratch: bool
}

/// Non-verdict qualification describing how lineage evidence was obtained during taint analysis.
[<RequireQualifiedAccess>]
type TrustFinding =
    /// Upstream lineage for the listed sorted node identifiers was walked from graph edges rather than supplied by `ComputedLineage`.
    | LineageInferred of nodeIds: string list

/// Audit record of one declassification routine crossing along a derivation path that cleared at least one inherited policy reference.
type TaintCrossing = {
    NodeId: string
    OperationId: string
    OperationVersion: string option
    Rationale: string
    ClearedPolicies: string list
    AcceptedScopes: string list
    BudgetKey: string option
}

/// Complete lineage taint outcome for a target node in a derivation graph.
type TaintOutcome = {
    /// Nearest surviving inherited policy reference, or `None` when no restricted policy taint survives.
    InheritedPolicyRef: string option
    /// All surviving inherited policy references in nearest-first discovery order.
    InheritedPolicyRefs: string list
    /// Distinct sorted contributor scopes among `InheritedPolicyRefs` whose consent was not satisfied.
    UnsatisfiedScopes: string list
    /// Distinct sorted contributor scopes encountered anywhere on the walked lineage, cleared or uncleared.
    ContributorScopes: string list
    /// Declassification crossings recorded along the derivation.
    Crossings: TaintCrossing list
    /// Surviving taint as a product-lattice `TaintLabel` (`PolicyRefs` and monotone `AdHocDerived`).
    InheritedLabel: TaintLabel
    /// Honesty findings qualifying whether any non-leaf lineage fell back from `ComputedLineage` to graph edges.
    Findings: TrustFinding list
}

/// Pure staged evaluation result of `TrustGate.evaluateNode` over a policy document, derivation graph, and budget counter snapshot.
type DisclosureEvaluation = {
    Verdict: DisclosureVerdict
    Refusal: DisclosureRefusalReason option
    Taint: TaintOutcome option
    ConsumedBudgets: (string * int64) list
    /// Counter snapshot advanced solely when `Verdict = DisclosureVerdict.Disclosable`.
    UpdatedBudgets: Map<string, int64>
    PolicyHash: TrustHash option
}

/// Closed seven-kind grounding citation reference algebra.
[<RequireQualifiedAccess>]
type CitationRef =
    /// Direct content-addressed record or fact citation (`fact:<id>`).
    | Fact of id: string
    /// Authorised calculation citation (`calc:<id>`).
    | Calc of id: string
    /// Forecast citation (`fcst:<id>`).
    | Forecast of id: string
    /// Published model output citation (`mfact:<id>`).
    | ModelledFact of id: string
    /// View or table-backed citation (`view:<id>`).
    | View of id: string
    /// Knowledge collection passage citation (`knowledge:<id>`).
    | Knowledge of id: string
    /// Session query commitment citation (`session:<sessionId>:<commitment>`, where `sessionId` contains no `:`).
    | Session of sessionId: string * commitment: string

/// Table-run watermark and Merkle-root commitment validating a table-backed citation without per-cell record enumeration.
type TableWatermark = {
    TableId: string
    RunId: string
    MerkleRoot: string
    /// Non-empty set of column or slice classifications covered by this table run.
    Classifications: TrustClassification list
}

/// Pure host snapshot used to evaluate transitive `CitationRef` graphs for passage admission.
type CitationContext = {
    /// Direct classification of non-watermark, non-session citations.
    CitationClassifications: Map<CitationRef, TrustClassification>
    /// Table-run watermarks backing `view:` or table-derived citations.
    CitationWatermarks: Map<CitationRef, TableWatermark>
    /// Current verified `(tableId, runId) -> merkleRoot` watermarks held by the host store.
    ActiveWatermarks: Map<string * string, string>
    /// Verified `(sessionId, commitment) -> DisclosureVerdict` commitments when a session commitment verifier is composed.
    VerifiedSessions: Map<string * string, DisclosureVerdict>
    /// Transitive outgoing citation edges (`parent -> cited children`).
    TransitiveEdges: Map<CitationRef, CitationRef list>
}

/// Prompt-injection framing stance applied to an admitted passage before inclusion in `ModelInput`.
[<RequireQualifiedAccess>]
type PassageFraming =
    /// Text not authored by the host deployment; neutralised and wrapped in unforgable `⟦untrusted-document⟧` boundary markers.
    | UntrustedDocument
    /// Trusted text authored by the host deployment; carried without untrusted-document boundary markers.
    | HostAuthored

/// Verified passage payload carried inside `PassageVerdict.Admitted` and `ModelInput`.
type AdmittedPassage = internal {
    Id: string
    RawText: string
    Framed: string
    FramingMode: PassageFraming
    ResolvedScopeId: string
    SourceRef: string option
    VerifiedCitations: CitationRef list
} with

    member this.PassageId: string = this.Id
    member this.Text: string = this.RawText
    member this.FramedText: string = this.Framed
    member this.Framing: PassageFraming = this.FramingMode
    member this.Scope: string = this.ResolvedScopeId
    member this.Source: string option = this.SourceRef
    member this.Citations: CitationRef list = this.VerifiedCitations

/// Scope-bound admission witness required to admit a retrieved passage into `RetrievalAdmission` or `ModelInput`.
[<RequireQualifiedAccess>]
type PassageVerdict =
    | Admitted of passage: AdmittedPassage
    | Refused of passageId: string * reason: string

/// Unfiltered retrieval candidate evaluated by `PassageAdmission.evaluate`.
type PassageCandidate = {
    PassageId: string
    Scope: string
    Text: string
    Source: string option
    Framing: PassageFraming
    Classification: TrustClassification
    Citations: CitationRef list
}

/// Scored candidate entering pre-normalisation `RetrievalAdmission`.
type RetrievalCandidate<'Payload> = {
    Id: string
    RawScore: float
    Verdict: PassageVerdict
    Payload: 'Payload
}

/// Admitted retrieval match carrying both its original `RawScore` and its post-admission min-max `NormalizedScore` in `[0.0, 1.0]`.
type NormalizedCandidate<'Payload> = {
    Id: string
    RawScore: float
    NormalizedScore: float
    Passage: AdmittedPassage
    Payload: 'Payload
}

/// Scope-bound disclosed structured item ready for guarded insertion into `ModelInput`.
type DisclosedItem = {
    ItemId: string
    Kind: string
    Summary: string
    Payload: JDoc option
    Verdict: DisclosureVerdict
    Scope: string
    Citations: CitationRef list
    Withheld: WithheldCount list
}

/// Admitted tool-execution reply payload neutralised via `PassageFraming` and carrying content SHA-256 digests and joined `TaintLabel`.
type AdmittedToolResult = internal {
    UseId: string
    Name: string option
    RawOutput: string
    FramedOutput: string
    OutputSha256: string
    FramedSha256: string
    ErrorFlag: bool
    FramingMode: PassageFraming
    ResolvedScopeId: string
    SourceRef: string option
    Label: TaintLabel
    VerifiedCitations: CitationRef list
} with

    member this.ToolUseId: string = this.UseId
    member this.ToolName: string option = this.Name
    member this.RawText: string = this.RawOutput
    member this.FramedText: string = this.FramedOutput
    member this.ContentSha256: string = this.OutputSha256
    member this.FramedContentSha256: string = this.FramedSha256
    member this.IsError: bool = this.ErrorFlag
    member this.Framing: PassageFraming = this.FramingMode
    member this.Scope: string = this.ResolvedScopeId
    member this.Source: string option = this.SourceRef
    member this.Taint: TaintLabel = this.Label
    member this.Citations: CitationRef list = this.VerifiedCitations

/// Scope-bound admission witness required to admit a `ToolResult` into `ModelInput`.
[<RequireQualifiedAccess>]
type ToolResultVerdict =
    | Admitted of result: AdmittedToolResult * framedBlock: ContentBlock
    | Refused of toolUseId: string * reason: string

/// Authority downgrade enforced when a session's accumulated `TaintLabel` exceeds an action's `MaxPermittedTaint`.
[<RequireQualifiedAccess>]
type OnTaintedAuthority =
    /// Immediately deny the action (`Deny`).
    | Deny
    /// Downgrade `Allow` to human approval (`NeedsApproval`), requiring a single-use `Approver`-signed `ApprovalGrant`.
    | RequireApproval

/// Per-action or per-action-class taint ceiling rule inside an `EffectTaintPolicyTable`.
type ActionTaintCeiling = {
    /// Maximum `TaintLabel` permitted without triggering `OnTaintedAuthority` (`TaintLabel.below activeTaint MaxPermittedTaint`).
    MaxPermittedTaint: TaintLabel
    /// Deterministic authority downgrade applied whenever `not (TaintLabel.below activeTaint MaxPermittedTaint)`.
    OnTaintedAuthority: OnTaintedAuthority
}

/// Explicit taint-ceiling policy table bound fail-closed to `TrustPolicyDocument.EffectPolicy` (`Fuaran.Policy.PolicyHash`).
type EffectTaintPolicyTable = {
    FormatVersion: int
    /// Companion `Fuaran.Policy` content address; must match `TrustPolicyDocument.EffectPolicy`.
    EffectPolicy: PolicyHash
    /// Optional fallback ceiling applied when neither `ActionCeilings` nor `ClassCeilings` matches.
    DefaultCeiling: ActionTaintCeiling option
    /// Exact `ActionId -> ActionTaintCeiling` rules.
    ActionCeilings: Map<string, ActionTaintCeiling>
    /// Action-class `className -> ActionTaintCeiling` rules.
    ClassCeilings: Map<string, ActionTaintCeiling>
}

/// Result of evaluating an active session `TaintLabel` against a bound `EffectTaintPolicyTable`.
[<RequireQualifiedAccess>]
type TaintAuthorityVerdict =
    /// `activeTaint` lies within every applicable `MaxPermittedTaint` ceiling.
    | Permitted
    /// `activeTaint` exceeded `maxPermittedTaint` under `OnTaintedAuthority.RequireApproval`.
    | DowngradeToApproval of matchedRule: string * activeTaint: TaintLabel * maxPermittedTaint: TaintLabel
    /// `activeTaint` exceeded `maxPermittedTaint` under `OnTaintedAuthority.Deny`, or policy binding validation failed closed.
    | DeniedByTaint of code: string * reason: string * activeTaint: TaintLabel * maxPermittedTaint: TaintLabel option

/// Closed, scope-bound accumulator of everything a model invocation is permitted to see, projecting directly to `Fuaran.AI.CallRequest`.
type ModelInput = internal {
    TargetScope: ResolvedScope
    AdmittedItems: DisclosedItem list
    AdmittedPassages: AdmittedPassage list
    AdmittedToolResults: AdmittedToolResult list
    AccumulatedTaint: TaintLabel
    BaseSystemBlocks: ContentBlock list
    ConversationMessages: Message list
    DeclaredTools: ToolDefinition list
    CallOpts: CallOptions
} with

    member this.Scope: ResolvedScope = this.TargetScope
    member this.Items: DisclosedItem list = this.AdmittedItems
    member this.Passages: AdmittedPassage list = this.AdmittedPassages
    member this.ToolResults: AdmittedToolResult list = this.AdmittedToolResults
    member this.Taint: TaintLabel = this.AccumulatedTaint
    member this.SystemBlocks: ContentBlock list = this.BaseSystemBlocks
    member this.Messages: Message list = this.ConversationMessages
    member this.Tools: ToolDefinition list = this.DeclaredTools
    member this.Options: CallOptions = this.CallOpts

/// Host-supplied secret HMAC key (`>= 16` bytes) used for keyed-commitment session-log redaction.
type CommitmentKey =
    private
    | CommitmentKey of byte[]

    member internal this.Bytes =
        let (CommitmentKey b) = this
        b

/// Redacted field record emitted for a withheld session-log value: policy reference and keyed `HMAC-SHA256` commitment, zero raw value.
type RedactedCommitment = {
    PolicyRef: string
    Commitment: string
}

/// Session-log field egress outcome: disclosed raw text or keyed `HMAC-SHA256` commitment.
[<RequireQualifiedAccess>]
type LogFieldOutcome =
    | Disclosed of value: string
    | Redacted of redacted: RedactedCommitment
