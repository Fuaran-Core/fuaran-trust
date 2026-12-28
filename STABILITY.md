# Stability

The version record of `Fuaran.Trust`. Every package in this repository ships at the single `<Version>` declared in `Directory.Build.props`. Newest first.

## How a change moves the version

The public surface is every public type, record field, union case, and module function in `Fuaran.Trust` and `Fuaran.Trust.Room`, together with the canonical policy wire format (`fuaran-trust-sha256-v1`), the clean-room envelope and `ReleaseGrid` wire format (`fuaran-trust-room-sha256-v1`), content-addressing rules, and decision semantics in `spec/TRUST_SPEC.md` and `spec/ROOM_PROTOCOL.md`.

- **A new case on a closed union** (`TrustMode`, `TrustClassification`, `DisclosureVerdict`, `DisclosureRefusalReason`, `TrustFinding`, `CitationRef`, `PassageFraming`, `PassageVerdict`, `ToolResultVerdict`, `OnTaintedAuthority`, `TaintAuthorityVerdict`, `LogFieldOutcome`, `RoomError`, `CellOutcome`) breaks exhaustive pattern matches, and **a new field on a public record** (`TrustPolicyRule`, `DeclassificationRoutine`, `TrustPolicyDocument`, `EgressContext`, `PopulationStats`, `PopulationDisclosure`, `TrustNode`, `TaintCrossing`, `TaintOutcome`, `DisclosureEvaluation`, `TableWatermark`, `AdmittedPassage`, `AdmittedToolResult`, `ActionTaintCeiling`, `EffectTaintPolicyTable`, `RetrievalCandidate`, `NormalizedCandidate`, `DisclosedItem`, `ModelInput`, `RedactedCommitment`, `RoomAad`, `RoomKeyBinding`, `RoomEnvelope`, `HpkeKeyPair`, `MarginRollup`, `ReleaseGridSpec`, `RespondentContribution`, `CellDataset`, `ReleasedCellSummary`, `EvaluatedCell`, `ReleaseGridEvaluation`) breaks record construction. Both are breaking changes and advance the minor version while on `0.x`.
- **A change to a canonical JSON encoding, content address, or decision verdict** for any already-specified input in `spec/TRUST_SPEC.md`, `spec/ROOM_PROTOCOL.md`, or `corpus/` is breaking and is recorded in `DECISIONS.md`.
- **A new function or module beside existing ones** is additive.
- **A defect fix** bringing code into agreement with `spec/TRUST_SPEC.md` or `spec/ROOM_PROTOCOL.md` without altering public signatures moves the patch version.

An untagged draft slot carries additive work without advancing its version number.

## 0.3.0

Tagged `v0.3.0` and published to `nuget.org`. Extends `Fuaran.Trust.ModelInput` with taint-preserving `ToolResult` admission and digest provenance helpers and binds `TrustPolicyDocument.EffectPolicy` to explicit `EffectTaintPolicyTable` taint ceilings:

- **Taint-preserving `ToolResult` admission and prompt taint provenance (`Fuaran.Trust.ModelInput`)**: `AdmittedToolResult`, `ToolResultVerdict`, `ModelInput.Taint`, `ModelInput.ToolResults`, `ModelInput.joinTaint`, `ModelInput.extractToolResultText`, `ModelInput.tryContentSha256`, `ModelInput.frameUntrustedToolPayload`, `ModelInput.evaluateToolResult` (evaluating `PassageAdmission` under `PassageFraming.UntrustedDocument` to neutralise `⟦` / `⟧` delimiter escapes), `ModelInput.tryAddToolResult`, `ModelInput.recordToolOutputDigests`, and `ModelInput.computePromptTaint`.
- **Fail-closed `EffectPolicy` taint-ceiling tables (`Fuaran.Trust`)**: `OnTaintedAuthority` (`Deny | RequireApproval`), `ActionTaintCeiling` (`MaxPermittedTaint`, `OnTaintedAuthority`), `EffectTaintPolicyTable`, `TaintAuthorityVerdict`, `EffectTaintPolicy` (`create`, `validateBinding`, `evaluate`), and canonical `TrustCodec` codecs (`encodeTaintLabel`, `decodeTaintLabel`, `encodeOnTaintedAuthority`, `decodeOnTaintedAuthority`, `encodeActionTaintCeiling`, `decodeActionTaintCeiling`, `normalizeEffectTaintTable`, `encodeEffectTaintTable`, `decodeEffectTaintTable`, `renderEffectTaintTable`, `parseEffectTaintTable`).

Dependencies:
- `Fuaran.Trust`: `FSharp.Core` `10.1.300`, `Fuaran.Core.Text` `0.48.0`, `Fuaran.Core.Wire` `0.48.0`, `Fuaran.Policy` `0.1.0`, and `Fuaran.AI` `0.1.0` alone (zero `Fuaran.Facts` dependency); Fable-clean (`fable/` sources packed).
- `Fuaran.Trust.Room`: `FSharp.Core` `10.1.300`, `Fuaran.Core.Text` `0.48.0`, `Fuaran.Core.Wire` `0.48.0`, and `Fuaran.Trust` `0.3.0` alone (zero `Fuaran.Facts` dependency); Fable-clean (`fable/` sources packed).

## 0.2.0

Tagged `v0.2.0` and published to `nuget.org`. Adds `Fuaran.Trust.Room` alongside `Fuaran.Trust`:

- **Browser-to-room RFC 9180 HPKE sealing and co-signed room-key commitment (`Fuaran.Trust.Room`)**: `RoomHash` (`fuaran-trust-room-sha256-v1`), `RoomAad`, `RoomKeyBinding`, `RoomEnvelope`, `HpkeKeyPair`, `RoomError`, `RoomCodec`, `Hpke` (`DHKEM(P-256, HKDF-SHA256)` `0x0010`, `HKDF-SHA256` `0x0001`, `AES-256-GCM` `0x0002` in Base mode `0x00`, explicit `secp256r1` point validation, RFC 9180 §7.1.3 `deriveKeyPair`, `ECDSA-P256-SHA256` IEEE P1363 authority signatures, and browser `SubtleCrypto` async operations), and fail-closed `RoomSealer` (`signKeyBinding`, `verifyKeyBinding`, `verifyAadAgainstBinding`, `seal`, `sealDeterministic`, `sealUtf8`, `sealForGrid`, `sealAsync`, `openEnvelope`, `openEnvelopeUtf8`, `openEnvelopeAsync`).
- **`ReleaseGrid` statistical reconstruction defences**: `MarginRollup`, `ReleaseGridSpec`, `RespondentContribution`, `CellDataset`, `ReleasedCellSummary`, `CellOutcome` (uniform `Withheld` marker), `EvaluatedCell`, `ReleaseGridEvaluation`, and `ReleaseGrid` (`isDominated`, `hasTrackerConflict`, `evaluate`) enforcing distinct respondent grouping, $k_{\min}$ thresholds, exact-integer $(n, k)$-concentration dominance, pairwise overlapping tracker-differencing, and margin-rollup complementary suppression fixpoints.
- **Protocol specification, attack corpus, and F\* noninterference proof**: `spec/ROOM_PROTOCOL.md`, `corpus/room/hpke-and-aad.json` and `corpus/room/release-grid-attacks.json` cross-host conformance suites, and Custard-extracted `proofs/ReleaseGridNoninterference.fst` held to `.NET 10` and `Fable 5 / Node 22` by `Proofs.Oracle` and `Proofs.Ladder`.

Dependencies:
- `Fuaran.Trust`: `FSharp.Core` `10.1.300`, `Fuaran.Core.Text` `0.48.0`, `Fuaran.Core.Wire` `0.48.0`, `Fuaran.Policy` `0.1.0`, and `Fuaran.AI` `0.1.0` alone (zero `Fuaran.Facts` dependency); Fable-clean (`fable/` sources packed).
- `Fuaran.Trust.Room`: `FSharp.Core` `10.1.300`, `Fuaran.Core.Text` `0.48.0`, `Fuaran.Core.Wire` `0.48.0`, and `Fuaran.Trust` `0.2.0` alone (zero `Fuaran.Facts` dependency); Fable-clean (`fable/` sources packed).

## 0.1.0

First published cut of `Fuaran.Trust`:

- **Governance policy document and canonical wire codec (`fuaran-trust-sha256-v1`)**: `TrustHash`, `TrustMode`, `TrustPolicyRule`, `DeclassificationRoutine`, `TrustPolicyDocument`, and `TrustCodec` (`validateDocument`, `normalizeDocument`, `encodeDocument`, `decodeDocument`, `parseDocument`, `renderCanonical`, `contentHash`), pure data with zero function-typed resolvers and fail-closed validation.
- **Disclosure and population fold**: `TrustClassification` (`Surfaceable`, `Internal`, `Restricted`), `EgressContext`, `DisclosureVerdict`, `DisclosureRefusalReason`, `DisclosureEgress` (`evaluate`, `evaluateDetailed`), and generic `PopulationDisclosure` (`fold`, `valuesWithheld`, `existenceOnly`, `disclosedStats`).
- **Taint lattice, derivation graph, and pure budgets**: `TaintLabel` (`PolicyRefs` and monotone `AdHocDerived` scratch taint, join-semilattice and narrowing law checkers), `TrustNode`, `TrustFinding` (`LineageInferred` vs `ComputedLineage`), `RoutineEntitlement.clears` (multi-party scope conjunction and version-narrowed declassification), `TransformTaint`, `TrustTaint.analyze`, and `TrustGate.evaluateNode` over pure host budget counter snapshots.
- **Citation resolution, pre-normalisation retrieval admission, `ModelInput`, and session-log redaction**: closed seven-kind `CitationRef` (`Fact`, `Calc`, `Forecast`, `ModelledFact`, `View`, `Knowledge`, `Session`), `TableWatermark` Merkle-root and column-classification check, `PassageAdmission`, pre-normalisation `RetrievalAdmission` (`admitThenNormalizeAndTopK`), scope-bound `ModelInput` (`tryAddItem`, `tryAddPassage` with `PassageFraming.UntrustedDocument` markers, `toCallRequest` over `Fuaran.AI`), and RFC 2104 `HMAC-SHA256` `SessionLogRedaction`.
- **Specification, conformance corpus, and formal F\* proofs**: `spec/TRUST_SPEC.md`, `corpus/` verdict suites verified on `.NET 10` and `Fable 5 / Node 22`, Custard-extracted F\* proofs (`DisclosureFold.fst`, `TaintFlow.fst`, `RetrievalAlgebra.fst`, `ModelInput.fst`) with cross-host oracle differentials (`Proofs.Oracle`), and `proofs.json` held to the tree by `Proofs.Ladder`.

Dependencies:
- `Fuaran.Trust`: `FSharp.Core` `10.1.300`, `Fuaran.Core.Text` `0.48.0`, `Fuaran.Core.Wire` `0.48.0`, `Fuaran.Policy` `0.1.0`, and `Fuaran.AI` `0.1.0` alone (zero `Fuaran.Facts` dependency); Fable-clean (`fable/` sources packed).
