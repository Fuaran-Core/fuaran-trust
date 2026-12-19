# The proof leg

The pure governance evaluators of `Fuaran.Trust` (`src/Fuaran.Trust/Disclosure.fs`, `src/Fuaran.Trust/Taint.fs`,
`src/Fuaran.Trust/Retrieval.fs`, and `src/Fuaran.Trust/ModelInput.fs`) are modelled and proved in F\* across four modules
(`DisclosureFold.fst`, `TaintFlow.fst`, `RetrievalAlgebra.fst`, `ModelInput.fst`), extracted to F# via F\*'s Custard backend
(`oracle/`), and held against the shipped library on both .NET and Fable/Node. What is proved, what is tested, what is assumed,
and what is policy is declared in [`../proofs.json`](../proofs.json) and checked against the repository tree by the
`Proofs.Ladder` test family.

## How the leg runs

`pwsh ./proofs/check.ps1` runs the proof leg directly, and `pwsh ./run.ps1` runs it as stage 7 (`proofs`). `proofs-kit.json`
pins one release asset of the Fuaran.Core proof kit by SHA-256 on its `custard` leg. `check.ps1` verifies the kit archive
against its pinned digest, unpacks it into the gitignored `.kit/`, installs or locates the pinned prover under the gitignored
`.fstar/`, and executes four steps:

1. **Check**: verifies `DisclosureFold.fst`, `TaintFlow.fst`, `RetrievalAlgebra.fst`, and `ModelInput.fst` from a cold module
   cache under `--z3rlimit 40 --quake 3 --report_assumes error` and records wall-clock times against `modules.json`.
2. **Extract and guard**: extracts all four models in one Custard pass (`--codegen FSharp --custard_split`), diffs
   `oracle/DisclosureFold.fs`, `oracle/TaintFlow.fs`, `oracle/RetrievalAlgebra.fs`, `oracle/ModelInput.fs`,
   `oracle/FStarCustard.fs`, and `oracle/Custard.fsproj` byte for byte against the committed oracle, builds
   `oracle/Custard.fsproj` as generated, and runs the oracle-independence guard.
3. **Fable oracle**: derives and byte-holds `../tests/Fuaran.Trust.Tests/Fable/FStarCustard.fs`, builds and transpiles
   `Fuaran.Trust.Tests.Fable.fsproj` with Fable, and runs its standalone four-module oracle checks under Node.
4. **Host families**: runs `Proofs.Oracle` (differential parity over `corpus/`, generated adversarial pools, and go-red
   perturbation probes) and `Proofs.Ladder` (`proofs.json` held to the tree with nine go-red mutation checks).

## What is proved

- **`DisclosureFold.fst`**: fail-closed unknown policy, surface, purpose, and viewer-level evaluation (`fail_closed_unknown_vocabulary`),
  viewer-level privilege monotonicity (`viewer_level_monotone`), zero undisclosed output (`no_undisclosed_output`), true one-based
  rank preservation (`ranks_preserved`), value-blind withheld policy counts (`withheld_is_count_only` / `withheld_blind_to_values`),
  summary magnitude suppression (`magnitudes_absent_iff_withheld`), and verdict noninterference (`verdict_noninterference`).
- **`TaintFlow.fst`**: product join-semilattice laws over `(PolicyRefs, AdHocDerived)` (`taint_lattice_laws`), version-narrowed
  declassification (`unnamed_version_clears_nothing` and `unnarrowed_is_version_blind`), multi-party contributor-scope conjunction
  (`multi_party_scope_conjunction`), and monotone unclearable `AdHocDerived` scratch taint (`ad_hoc_monotone_propagation`).
- **`RetrievalAlgebra.fst`**: scope-matched pre-normalisation admission and `TopK` bound (`admitted_only_and_bounded_topk`),
  invariance of admitted normalized scores and `TopK` order to inadmissible candidates (`admission_score_noninterference` and
  `insert_inadmissible_invariant`), and a constructive proof that post-normalisation filtering leaks cross-collection scores
  (`post_normalisation_side_channel_witness`).
- **`ModelInput.fst`**: total scope-bound admissibility across structured items and passages (`admissible_by_construction`),
  transitive citation enforcement and unforgable untrusted-document marker neutralisation
  (`passage_citations_enforced_and_framing_unforgable`), and joint input and `CallRequest` noninterference
  (`joint_input_noninterference`).

## Updating the models

Edit the `.fst` modules, run `pwsh ./proofs/check.ps1 -Extract` to regenerate `oracle/` and
`tests/Fuaran.Trust.Tests/Fable/FStarCustard.fs`, update `../proofs.json` if top-level lemmas changed, and commit the updated
models and extracted files together.
