# Fuaran.Trust Specification (`fuaran-trust-sha256-v1`, Draft `0.1.0`)

## 1. Scope and Principles

`Fuaran.Trust` defines a domain-neutral, pure-data governance kernel for disclosure evaluation, population folding, lineage taint propagation, score-noninterfering retrieval admission, scope-bound model-input construction over `Fuaran.AI`, and keyed-commitment session-log redaction.

Four explicit-governance rules govern the kernel:

1. **Policy as canonical, content-addressed data (`fuaran-trust-sha256-v1`)**: evaluators accept a `TrustPolicyDocument` value, never a function-typed policy resolver. Every valid document has one canonical UTF-8 JSON representation and one SHA-256 content address (`TrustHash`).
2. **Ordered host-declared viewer level vocabulary as data**: viewer privilege levels are declared as an ordered list (`ViewerLevels`, least-privileged first to highest-privileged last) inside the hashed policy document.
3. **Fail-closed refusal on unknown or malformed conditions**: any malformed document, unknown policy reference, undeclared surface, undeclared purpose, undeclared viewer level, negative budget snapshot, stale or unclassified table watermark, or unverified session commitment refuses.
4. **Semantics pinned by a cross-host verdict corpus**: `corpus/` records canonical `(policy, input) -> verdict` vectors that every release reproduces identically on `.NET` and `Fable / Node`.

---

## 2. Policy Document and Content Address (`fuaran-trust-sha256-v1`)

### 2.1 Logical Structure

A `TrustPolicyDocument` (`formatVersion = 1`) carries:

- `FormatVersion : int` — MUST equal `1`.
- `DocumentId : string` — non-empty UTF-8 identifier.
- `EffectPolicy : Fuaran.Policy.PolicyHash option` — optional companion `fuaran-policy-sha256-v1:<64-hex>` content address linking data governance to effect-ceiling governance.
- `ViewerLevels : string list` — ordered strictly from least-privileged (index `0`) to highest-privileged (index `n - 1`). Every entry MUST be non-empty and unique (`Ordinal`); list order is semantically significant and preserved verbatim on the wire.
- `Surfaces : string list` — non-empty, unique (`Ordinal`) egress surface identifiers; canonically sorted in ascending UTF-16 code-unit (`Ordinal`) order on the wire.
- `Purposes : string list` — unique (`Ordinal`) purpose identifiers (each non-empty); canonically sorted in ascending `Ordinal` order on the wire.
- `AdHocPermittedSurfaces : Set<string>` — subset of `Surfaces` on which derivations tainted by ephemeral ad-hoc scratch inputs (`AdHocDerived = true`) may egress. Defaults to empty (refusing ad-hoc scratch derivations at every surface).
- `Policies : Map<string, TrustPolicyRule>` — keyed by `PolicyRef`, where each `TrustPolicyRule` holds:
  - `PolicyRef : string` — non-empty, MUST equal its map key and MUST NOT equal `"Internal"`;
  - `Mode : TrustMode` — `"plain"` (`TrustMode.Plain`) or `"taintPropagating"` (`TrustMode.TaintPropagating`);
  - `PermittedSurfaces : Set<string>` — subset of `Surfaces` permitting direct egress;
  - `PermittedPurposes : Set<string> option` — `None` (no rule-level purpose restriction beyond declared request purposes) or `Some set` where every member belongs to `Purposes`;
  - `MinimumViewerLevel : string option` — `None` or `Some level` where `level` belongs to `ViewerLevels`;
  - `ContributorScope : string option` — `None` (unscoped policy) or `Some party` (non-empty contributor scope opting into multi-party declassification conjunction).
- `DeclassificationRoutines : Map<string, DeclassificationRoutine>` — keyed by `OperationId`, where each `DeclassificationRoutine` holds:
  - `OperationId : string` — non-empty, MUST equal its map key;
  - `Versions : Set<string>` — non-empty version tokens; empty clears all versions (`unnarrowed_is_version_blind`), whereas non-empty clears **only** named versions and never `None` (`unnamed_version_clears_nothing`);
  - `AcceptedScopes : Set<string>` — non-empty contributor-scope tokens accepting this routine;
  - `Rationale : string` — non-empty audit rationale;
  - `BudgetKey : string option` — `None` or `Some key` where `key` exists in `Budgets`.
- `Budgets : Map<string, int64>` — non-empty budget keys mapped to non-negative exact safe JSON integers (`0 <= limit <= 9007199254740991`).

### 2.2 Canonical JSON Wire Format and `TrustHash`

- Every JSON object in a policy document is **closed**: unknown properties, duplicate properties, wrong JSON value types, lone UTF-16 surrogates, or integers outside `[-(2^53 - 1), 2^53 - 1]` fail closed.
- Canonical JSON rendering uses `Fuaran.Core.Rendering.CrossHost` (lexicographically sorted object members by UTF-16 code units, zero insignificant whitespace, lowercase hex escapes for control characters).
- Optional fields on `TrustPolicyDocument` (`effectPolicy` when `None`) and `TrustPolicyRule` / `DeclassificationRoutine` (`permittedPurposes`, `minimumViewerLevel`, `contributorScope`, `budgetKey` when `None`) are omitted in canonical object output (JSON `null` is absent from `Fuaran.Core.JVal` and fails closed on `Canonical.read`).
- Sets (`PermittedSurfaces`, `PermittedPurposes`, `AdHocPermittedSurfaces`, `Versions`, `AcceptedScopes`) and vocabulary sets (`Surfaces`, `Purposes`) encode as arrays sorted in ascending `Ordinal` order with duplicates rejected on decode and deduplicated on `normalizeDocument` (except `ViewerLevels`, `Surfaces`, and `Purposes`, where duplicates in raw input are explicitly rejected as document validation errors).
- **Content address**:
  $$\text{TrustHash}(D) = \texttt{"fuaran-trust-sha256-v1:"} \,\|\, \operatorname{hex}_{\text{lower}}\!\bigl(\operatorname{SHA-256}(\texttt{"fuaran-trust-sha256-v1\textbackslash 0"} \,\|\, \operatorname{UTF8}(\operatorname{CanonicalJSON}(D)))\bigr)$$

---

## 3. Disclosure Evaluation and Population Fold

### 3.1 Classification and Egress Context

- `TrustClassification`:
  - `Surfaceable` — unrestricted own classification (subject to request vocabulary validity and, for derived nodes, upstream taint);
  - `Internal` — never disclosable at any surface (`NotDisclosable "Internal"`);
  - `Restricted of policyRef: string` — governed by `Policies.[policyRef]`.
- `EgressContext`:
  - `Surface : string`
  - `Purpose : string option`
  - `ViewerLevel : string option`
  - `Principal : Fuaran.Policy.EntityRef option`

### 3.2 Fail-Closed Egress Decision (`DisclosureEgress.evaluate`)

Given `(doc, context, classification)`:

1. **Document validity**: if `TrustCodec.validateDocument doc` fails, return `NotDisclosable "invalid-policy-document"` (`InvalidDocument`).
2. **Surface declaration**: if `context.Surface` is not in `doc.Surfaces`, return `NotDisclosable ("undeclared-surface:" + context.Surface)` (`UndeclaredSurface`).
3. **Purpose declaration**: if `context.Purpose = Some p` and `p` is not in `doc.Purposes`, return `NotDisclosable ("undeclared-purpose:" + p)` (`UndeclaredPurpose`).
4. **Viewer level declaration**: if `context.ViewerLevel = Some v` and `v` is not in `doc.ViewerLevels`, return `NotDisclosable ("undeclared-viewer-level:" + v)` (`UndeclaredViewerLevel`).
5. **Classification**:
   - `Internal` -> `NotDisclosable "Internal"` (`InternalClassification`).
   - `Surfaceable` -> `Disclosable`.
   - `Restricted policyRef`:
     - If `policyRef` is null/empty -> `NotDisclosable "unknown-policy"` (`UnknownPolicyRef ""`).
     - If `doc.Policies.TryFind policyRef = None` -> `NotDisclosable policyRef` (`UnknownPolicyRef policyRef`).
     - Otherwise let `rule = doc.Policies.[policyRef]`:
       1. If `not (rule.PermittedSurfaces.Contains context.Surface)` -> `NotDisclosable policyRef` (`SurfaceNotPermitted policyRef`).
       2. If `rule.PermittedPurposes = Some allowed`:
          - `context.Purpose = None` -> `NotDisclosable policyRef` (`PurposeRequired policyRef`);
          - `context.Purpose = Some p` with `not (allowed.Contains p)` -> `NotDisclosable policyRef` (`PurposeNotPermitted(policyRef, p)`).
       3. If `rule.MinimumViewerLevel = Some minLevel`:
          - `context.ViewerLevel = None` -> `NotDisclosable policyRef` (`ViewerLevelRequired(policyRef, minLevel)`);
          - `context.ViewerLevel = Some actual` with `index(actual, doc.ViewerLevels) < index(minLevel, doc.ViewerLevels)` -> `NotDisclosable policyRef` (`ViewerLevelInsufficient(policyRef, actual, minLevel)`).
       4. Otherwise -> `Disclosable`.

### 3.3 Generic Population Fold (`PopulationDisclosure.fold`)

Over any ranked list `items : 'Item list` with identifier projection `idOf : 'Item -> string` and total verdict lookup `verdictFor : string -> DisclosureVerdict`:

- One-based true ranks `1 .. List.length items` are paired with each item.
- `Disclosable : (int * 'Item) list` retains only items whose verdict is `DisclosureVerdict.Disclosable`, preserving their original one-based ranks (withheld items leave rank gaps rather than contiguously renumbering).
- `WithheldCount : int` is the total count of `NotDisclosable` items.
- `WithheldByPolicy : (string * int) list` groups `NotDisclosable policyRef` occurrences by `policyRef`, sorted in ascending `Ordinal` order of `policyRef`. Neither withheld item values nor withheld item identifiers appear in the projection (`withheld_is_count_only`).
- `PopulationDisclosure.disclosedStats` clears `Minimum`, `Maximum`, and `Mean` to `None` whenever `WithheldCount > 0`, leaving existence-level metadata untouched.

---

## 4. Taint Lattice, Derivation Walk, and Crossing Budgets

### 4.1 Product Taint Lattice (`TaintLabel`)

`TaintLabel` is the pair `(PolicyRefs: Set<string>, AdHocDerived: bool)`:

- `bottom = (Set.empty, false)`
- `join a b = (Set.union a.PolicyRefs b.PolicyRefs, a.AdHocDerived || b.AdHocDerived)`
- `below a b = (join a b = b)`
- `narrowsTo clears label = (label.PolicyRefs |> Set.filter (clears >> not), label.AdHocDerived)` — declassification can only remove `PolicyRefs` cleared by `clears` and **never** clears `AdHocDerived`.

### 4.2 Scoped and Version-Narrowed Declassification (`RoutineEntitlement.clears`)

For a declared `routine : DeclassificationRoutine`, operation crossing version `crossedVersion : string option`, and `policyRef : string`:

1. **Version gate**:
   - If `Set.isEmpty routine.Versions`, version matches (`true` for every `Some v` and for `None`).
   - If `not (Set.isEmpty routine.Versions)`, version matches iff `crossedVersion = Some v` and `routine.Versions.Contains v` (`false` when `crossedVersion = None` or `v` is unnamed).
2. **Contributor-scope conjunction gate**:
   - Look up `policyRef` in `doc.Policies`:
     - If missing -> `false` (unknown policies never clear);
     - If `rule.ContributorScope = None` -> `true` (unscoped policies clear under any declared routine at a matching version);
     - If `rule.ContributorScope = Some party` -> `routine.AcceptedScopes.Contains party`.

### 4.3 Derivation Graph (`TrustNode`), Lineage Honesty, and `TrustGate.evaluateNode`

A `TrustNode` carries `{ NodeId; Classification; Operation: (string * string option) option; UpstreamIds: string list; IsAdHocScratch: bool }`.

During `TrustTaint.analyze doc computedLineage graph targetId`:

- A node's own taint contribution includes its `PolicyRef` when `Classification = Restricted r` and `doc.Policies.[r].Mode = TrustMode.TaintPropagating`, plus `AdHocDerived = true` when `IsAdHocScratch = true`.
- A node's input taint is `computedLineage.[nodeId]` when present (emitting **no** `LineageInferred` finding for `nodeId`); otherwise, if `UpstreamIds` is non-empty, input taint is the join of its upstream nodes' output taints and `nodeId` is recorded in `TrustFinding.LineageInferred` (cycle-guarded so malformed cyclic graphs terminate fail-safe).
- If `node.Operation = Some(opId, verOpt)` and `doc.DeclassificationRoutines.TryFind opId = Some routine`, `narrowsTo (RoutineEntitlement.clears doc routine verOpt)` narrows `PolicyRefs` (recording a `TaintCrossing` whenever at least one policy reference was cleared) while keeping `AdHocDerived` monotone.
- At `TrustGate.evaluateNode`:
  1. Own classification is evaluated via `DisclosureEgress.evaluateDetailed`. If refused, the node refuses immediately with zero budget consumption.
  2. Taint analysis runs on `targetId`:
     - If `InheritedPolicyRefs` is non-empty, refuse with `multi-party-unsatisfied:<sorted-scopes>` when `UnsatisfiedScopes` is non-empty, else the nearest `InheritedPolicyRef`.
     - If `(InheritedLabel.AdHocDerived || targetNode.IsAdHocScratch)` and `not (doc.AdHocPermittedSurfaces.Contains context.Surface)`, refuse with `"ad-hoc-derived"` (`AdHocScratchTaint`).
  3. Pure budget check over `budgets : Map<string, int64>`:
     - Any negative entry in `budgets` refuses fail-closed (`"invalid-budget-snapshot"`).
     - Each crossing on `Crossings` whose routine has `BudgetKey = Some key` requires `1L` unit against `doc.Budgets.[key]`. If `(budgets.TryFind key |> Option.defaultValue 0L) + required > doc.Budgets.[key]`, refuse with `"budget-exhausted:" + key` (`BudgetExhausted`) and return `budgets` unchanged.
     - Otherwise return `Disclosable` and `UpdatedBudgets` incremented by `required` for each charged key.

---

## 5. Citations, Pre-Normalisation Retrieval Admission, `ModelInput`, and Log Redaction

### 5.1 Closed Seven-Kind `CitationRef` and `TableWatermark`

`CitationRef` has seven closed cases and injective canonical string spellings:

1. `Fact of id` -> `"fact:<id>"`
2. `Calc of id` -> `"calc:<id>"`
3. `Forecast of id` -> `"fcst:<id>"`
4. `ModelledFact of id` -> `"mfact:<id>"`
5. `View of id` -> `"view:<id>"`
6. `Knowledge of id` -> `"knowledge:<id>"`
7. `Session of sessionId * commitment` -> `"session:<sessionId>:<commitment>"` (`sessionId` contains no `:`; all segments non-empty)

Transitive citation resolution (`CitationContext`) checks every reachable `CitationRef` from a passage:

- `CitationRef.Session(sid, commitment)` looks up `(sid, commitment)` in `VerifiedSessions : Map<string * string, DisclosureVerdict>`; when absent, it fails closed as `NotDisclosable "session-verifier-uncomposed"`.
- Any citation bound to a `TableWatermark` (`{ TableId; RunId; MerkleRoot; Classifications }`) requires `ActiveWatermarks.TryFind (TableId, RunId) = Some MerkleRoot` and a **non-empty** `Classifications` list where every classification evaluates to `Disclosable` under `(doc, context)`.
- Every non-session, non-watermark citation looks up its classification or verdict in `CitationClassifications : Map<CitationRef, TrustClassification>` (failing closed as `"unresolved-citation"` when absent).

### 5.2 `PassageVerdict` and Pre-Normalisation `RetrievalAdmission`

`PassageAdmission.evaluate` mints `PassageVerdict.Admitted` **only** when the passage has a non-empty `PassageId`, `passage.Scope = resolvedScope.Value`, its own `Classification` evaluates to `Disclosable`, and every reachable transitive `CitationRef` evaluates to `Disclosable` (with cycle detection failing closed on unresolved or refused edges).

`RetrievalAdmission.admitThenNormalizeAndTopK scope topK minNormalizedScore candidates`:

1. **Filter first**: retain only candidates with finite `RawScore` (`not NaN && not Infinity`) and `PassageVerdict.Admitted p` where `p.Scope = scope.Value`.
2. **Deterministic sort**: sort retained candidates by `RawScore` descending, then `Id` ascending (`Ordinal`).
3. **Min-max normalisation over admitted pool only**: if retained pool is non-empty, let `minS` and `maxS` be the minimum and maximum `RawScore` among retained candidates; set `NormalizedScore = 1.0` when `maxS = minS`, else `(RawScore - minS) / (maxS - minS)`.
4. **Threshold and `TopK`**: apply optional `minNormalizedScore` floor and take at most `max 0 topK` items.

Because step 1 precedes step 3, inadmissible candidates have **zero influence** on admitted candidates' normalised scores, threshold survival, or `TopK` membership (`admission_score_noninterference`).

### 5.3 Scope-Bound `ModelInput` over `Fuaran.AI`

- `ModelInput` is initialised for one `Scope : ResolvedScope`.
- `ModelInput.tryAddItem` admits only `DisclosedItem` records with non-empty `ItemId`, `Verdict = Disclosable`, and `Scope = input.Scope.Value`.
- `ModelInput.tryAddPassage` admits only `PassageVerdict.Admitted passage` with non-empty `PassageId` and `passage.Scope = input.Scope.Value`.
- `PassageFraming.apply`:
  - `HostAuthored` preserves `Text` as-is;
  - `UntrustedDocument` neutralises `'⟦'` -> `'['` and `'⟧'` -> `']'` before wrapping in `"⟦untrusted-document⟧\n...\n⟦/untrusted-document⟧"`. When at least one `UntrustedDocument` passage is present, `ModelInput.toCallRequest` prepends `ContentBlock.Text PassageFraming.Instruction` to `CallRequest.System`.
- `ModelInput.toCallRequest` emits a `Fuaran.AI.CallRequest` containing `System` blocks (standing framing instruction when untrusted passages exist, caller `SystemBlocks`, governed blocks for admitted `Items`, and framed text blocks for admitted `Passages`), `Messages`, `Tools`, and `Options`.

### 5.4 Keyed-Commitment Session-Log Redaction (`SessionLogRedaction`)

- `CommitmentKey.tryCreate` accepts only keys of length `>= 16` bytes (`128` bits minimum). Empty or short keys fail closed.
- Given `(key, fieldId, rawValue)` over valid UTF-8 strings, the commitment preimage is:
  $$\texttt{"fuaran-trust-commitment-v1\textbackslash 0"} \,\|\, \operatorname{uint32_{BE}}(|\operatorname{UTF8}(\text{fieldId})|) \,\|\, \operatorname{UTF8}(\text{fieldId}) \,\|\, \operatorname{uint32_{BE}}(|\operatorname{UTF8}(\text{rawValue})|) \,\|\, \operatorname{UTF8}(\text{rawValue})$$
- The commitment token is `"fuaran-trust-hmac-sha256-v1:" + lowerHex(HMAC_SHA256(key, preimage))` per RFC 2104.
- `SessionLogRedaction.redactField` evaluates `DisclosureEgress.evaluate doc context classification`: when `Disclosable`, it returns `LogFieldOutcome.Disclosed rawValue`; when `NotDisclosable policyRef`, it omits `rawValue` completely and returns `LogFieldOutcome.Redacted { PolicyRef = policyRef; Commitment = token }`.
