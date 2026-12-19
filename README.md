# Fuaran.Trust

Pure, formally verified governance and clean-room evaluators for disclosure, taint propagation, score-noninterfering retrieval admission, model-input admissibility over `Fuaran.AI`, keyed-commitment session-log redaction, RFC 9180 HPKE browser-to-room submission sealing, and `ReleaseGrid` statistical reconstruction defences.

## Overview

This repository ships two Fact-free, Fable-clean packages paired with formal F\* proofs and a cross-host conformance corpus:

- **Explicit data governance (`Fuaran.Trust` — `TrustPolicyDocument` / `TrustHash`)**: zero function-typed policy resolvers. Viewer privilege levels (`ViewerLevels`), egress surfaces (`Surfaces`), purposes (`Purposes`), ad-hoc scratch surfaces (`AdHocPermittedSurfaces`), restricted policy rules (`Policies`), version-narrowed and party-scoped declassification routines (`DeclassificationRoutines`), and declassification crossing budgets (`Budgets`) are all pure data with canonical JSON serialisation and a SHA-256 content address. Any unknown policy reference, surface, purpose, viewer level, or malformed document fails closed.
- **Disclosure & population fold (`DisclosureEgress`, `PopulationDisclosure`)**: evaluates `TrustClassification` (`Surfaceable`, `Internal`, `Restricted`) over ordered viewer levels, surfaces, and purposes, and folds ranked item populations while preserving true one-based ranks, reporting withheld counts by policy reference alone, and suppressing summary magnitudes (`Minimum`, `Maximum`, `Mean`) whenever any member is withheld.
- **Taint lattice, derivation graph & pure budgets (`TaintLabel`, `TrustTaint`, `TrustGate`)**: tracks taint-propagating policy sets alongside monotone `AdHocDerived` scratch taint across abstract `TrustNode` derivation graphs, distinguishes `ComputedLineage` from `LineageInferred` findings, enforces multi-party contributor-scope conjunction and version-narrowed declassification (`Versions` empty clears all versions; non-empty clears only named versions and never `None`), and evaluates crossing budgets over immutable counter snapshots.
- **Pre-normalisation retrieval admission (`CitationRef`, `TableWatermark`, `PassageAdmission`, `RetrievalAdmission`)**: validates all seven closed `CitationRef` kinds (including `session:` commitments and table-run Merkle-root watermarks) across transitive citation graphs, mints scope-bound `PassageVerdict` witnesses, and filters candidates strictly **before** min-max `[0, 1]` score normalisation and `TopK` truncation to eliminate cross-collection score side-channels.
- **Total `PassageVerdict`-guarded `ModelInput` & keyed-commitment log redaction (`ModelInput`, `SessionLogRedaction`)**: enforces scope-matched affirmative verdicts on both structured `DisclosedItem` values and retrieved passages (wrapping `UntrustedDocument` passages in unforgable `⟦untrusted-document⟧` boundary markers), projects directly to `Fuaran.AI` `CallRequest` and `Message` blocks, and redacts withheld session-log fields into RFC 2104 `HMAC-SHA256` keyed commitments rather than unkeyed hashes.
- **Auditable browser-to-room RFC 9180 HPKE sealing & `ReleaseGrid` statistical defences (`Fuaran.Trust.Room`)**: implements RFC 9180 Base mode (`DHKEM(P-256, HKDF-SHA256)`, `HKDF-SHA256`, `AES-256-GCM`) across `.NET 10`, `Fable / Node`, and browser `SubtleCrypto` (`spec/ROOM_PROTOCOL.md`), verifies `ECDSA-P256-SHA256` authority signatures on `RoomKeyBinding` and canonical JSON AAD (`roomCompositionDigest`, `releaseGridDigest`, `cohortSchemaDigest`, `epoch`) fail-closed before sealing, and enforces `ReleaseGrid` $k_{\min}$ distinct-entity floors, exact-integer $(n, k)$-concentration dominance, margin-rollup complementary suppression, and pairwise overlapping tracker-differencing fixpoints (`ReleaseGridNoninterference.fst`).

## Dependencies

- `Fuaran.Trust` depends **only** on `FSharp.Core`, `Fuaran.Core.Text`, `Fuaran.Core.Wire`, `Fuaran.Policy`, and `Fuaran.AI`.
- `Fuaran.Trust.Room` depends **only** on `FSharp.Core`, `Fuaran.Core.Text`, `Fuaran.Core.Wire`, and `Fuaran.Trust`.

Both packages carry zero warehouse or fact-store dependencies and pack `fable/` sources for JavaScript/browser/Node hosts.

## Verification

Run the full repository gate:

```powershell
pwsh ./run.ps1
```

Stages verify tool restore, the publication boundary, Fantomas formatting, `.NET 10` build and Expecto tests (including `.nupkg` dependency inspection and `Proofs.Ladder`), `Fable 5` transpilation and execution under `Node 22` (including `SubtleCrypto` WebCrypto round-trips), and the F\* Custard proof leg (`DisclosureFold.fst`, `TaintFlow.fst`, `RetrievalAlgebra.fst`, `ModelInput.fst`, `ReleaseGridNoninterference.fst`).

Apache-2.0. See `LICENSE` and `NOTICE`.
