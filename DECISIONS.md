# Decisions

The architectural and design decisions of `Fuaran.Trust`, numbered in the order they were ruled. Later decisions that refine an earlier entry state the amendment explicitly.

## D1 — Domain-neutral, fact-free foundation in `Fuaran-Core`

`Fuaran.Trust` is chartered as a standalone, domain-neutral governance kernel in `Fuaran-Core/fuaran-trust` under the `Apache-2.0` licence, depending solely on `FSharp.Core`, `Fuaran.Core.Text`, `Fuaran.Core.Wire`, `Fuaran.Policy`, and `Fuaran.AI`. It takes **zero** dependency on `Fuaran.Facts` or any database, warehouse, or web framework package, so UI state machines, program runtimes, API guards, standalone retrieval hosts, and fact-store companions can all share one proved trust kernel without importing metric or bitemporal storage types. `PackageTests.fs` pins the exact `.nupkg` dependency set on every build.

## D2 — Governance is one hash (`fuaran-trust-sha256-v1`, pure data, zero function resolvers)

Function-typed policy resolvers are excluded from the kernel's surface. Every evaluator takes a pure `TrustPolicyDocument` whose wire representation is closed-object canonical JSON (`Rendering.CrossHost`) hashed with SHA-256 behind the domain separator `"fuaran-trust-sha256-v1\u0000"` to produce `TrustHash` (`fuaran-trust-sha256-v1:<64-lowercase-hex>`). Viewer privilege levels (`ViewerLevels`, ordered strictly from least-privileged to highest-privileged), egress surfaces (`Surfaces`), purposes (`Purposes`), ad-hoc scratch surfaces (`AdHocPermittedSurfaces`), policy rules (`Policies`), declassification routines (`DeclassificationRoutines`), and crossing budgets (`Budgets`) are all explicit data inside the hashed document, optionally paired with an `EffectPolicy` (`Fuaran.Policy.PolicyHash`) so a deployment's data and effect governance are citable by content address and pinned by `corpus/`.

## D3 — Fail-closed vocabulary and document validation

Any malformed `TrustPolicyDocument` (wrong `FormatVersion`, duplicate or empty `ViewerLevels` / `Surfaces` / `Purposes`, negative budget ceilings, or rules/routines referencing undeclared surfaces, purposes, viewer levels, or budget keys) refuses at parse and at evaluation. Any evaluation request naming an undeclared surface, undeclared purpose, undeclared viewer level, or unknown `Restricted` policy reference refuses fail-closed (`DisclosureVerdict.NotDisclosable`). Nothing in the kernel reads unknown vocabulary leniently.

## D4 — Product taint lattice with monotone `AdHocDerived` scratch taint and lineage honesty

`TaintLabel` is the product join-semilattice `(PolicyRefs: Set<string>, AdHocDerived: bool)` ordered by `(Set.isSubset, ==> )` with bottom `(Set.empty, false)`. Two rules keep lineage sound:

1. **Scoped and version-narrowed declassification lowers `PolicyRefs` only**: `RoutineEntitlement.clears` clears an unscoped `TaintPropagating` policy at a matching version and clears a contributor-scoped policy (`ContributorScope = Some party`) **only** when `AcceptedScopes` contains `party`, preventing one contributing party's routine acceptance from laundering another party's data. When `routine.Versions` is empty, all versions clear (`unnarrowed_is_version_blind`); when `routine.Versions` is non-empty, only named versions clear and `None` (unknown version) clears nothing (`unnamed_version_clears_nothing`). `AdHocDerived` taint from ephemeral user-uploaded scratch tables (`TrustNode.IsAdHocScratch = true`) is **never** cleared by declassification routines and refuses egress on every surface outside `AdHocPermittedSurfaces`.
2. **Honesty between `ComputedLineage` and `LineageInferred`**: when a transform pipeline supplies a node's upstream `TaintLabel` in `ComputedLineage`, that computed label governs directly; when a non-leaf node (`UpstreamIds <> []`) lacks a `ComputedLineage` entry and falls back to graph traversal, the outcome records `TrustFinding.LineageInferred` naming the node without weakening the verdict.

## D5 — Pure crossing budgets over immutable counter snapshots

Declassification crossing budgets (`TrustPolicyDocument.Budgets : Map<string, int64>`) are evaluated purely over caller-supplied counter snapshots (`Map<string, int64>`), matching `Fuaran.Policy`'s counter discipline. Negative snapshot entries fail closed; crossings are charged (`1L` per distinct routine crossing carrying `BudgetKey = Some key`) only when own-classification, viewer, purpose, taint, and ad-hoc checks all succeed; and `UpdatedBudgets` advances solely when the final verdict is `Disclosable`.

## D6 — Seven-kind `CitationRef`, table-run watermarks, and pre-normalisation retrieval admission

`CitationRef` is closed at seven cases from `0.1.0`: `Fact`, `Calc`, `Forecast`, `ModelledFact`, `View`, `Knowledge`, and `Session of sessionId * commitment`. `CitationRef.Session` fails closed (`session-verifier-uncomposed` / unverified commitment) whenever the host supplies no verified commitment entry, avoiding external session-store dependencies while reserving the wire case without a future breaking union change. Table-backed `view:` citations validate via `TableWatermark` (`TableId`, `RunId`, `MerkleRoot`, `Classifications`) against active run roots and non-empty column classifications without per-cell enumeration. `RetrievalAdmission.admitThenNormalizeAndTopK` filters candidates to scope-matched `PassageVerdict.Admitted` witnesses **strictly ahead** of min-max `[0, 1]` score normalisation and `TopK` truncation, eliminating cross-collection score side-channels.

## D7 — Scope-bound `ModelInput` over `Fuaran.AI` and RFC 2104 `HMAC-SHA256` session-log redaction

`ModelInput` binds a `ResolvedScope` at construction and exposes total smart constructors (`tryAddItem` and `tryAddPassage`) that reject any refused verdict, empty identifier, or mismatched scope by construction. `UntrustedDocument` passages have embedded `⟦` / `⟧` characters neutralised to `[` / `]` before wrapping in `⟦untrusted-document⟧` markers and pairing with the standing reference-only system instruction, projecting cleanly to `Fuaran.AI.CallRequest` (`System`, `Messages`, `Tools`, `Options`). For session and access logs, withheld values are never emitted as bare unkeyed hashes (which low-entropy domain values make invertible by dictionary search); `SessionLogRedaction` requires a `CommitmentKey` of at least 16 bytes and emits domain-separated RFC 2104 `HMAC-SHA256` commitments (`fuaran-trust-hmac-sha256-v1:<64-lowercase-hex>`).

## D8 — Four Custard-extracted F\* proof modules on the `Prims`-only floor

All four formal models—`DisclosureFold.fst`, `TaintFlow.fst`, `RetrievalAlgebra.fst`, and `ModelInput.fst`—are written over self-contained `Prims`-only closed types (`list int` UTF-16 code units and exact integer rationals for min-max scores) with zero `admit` or `assume` under `--report_assumes error`. Extracting all four modules via Custard (`leg: "custard"`, `proofs-kit-0.48.0.tar`) builds `proofs/oracle/Custard.fsproj` cleanly on SDK `10.0.203` (`rollForward: latestFeature`) without `--strict-indentation-` and runs differential parity checks (`Proofs.Oracle`) on both `.NET 10` and `Fable 5 / Node 22`, anchored by `proofs.json` and `Proofs.Ladder`.
