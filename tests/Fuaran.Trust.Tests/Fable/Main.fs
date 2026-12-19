// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

/// Fable oracle runner executed under Node by the proof leg: exercises all four extracted Custard modules
/// (`DisclosureFold`, `TaintFlow`, `RetrievalAlgebra`, `ModelInput`) directly with zero production dependency
/// (enforced by the proof leg's oracle-independence guard).
module FableOracleMain

let private expect (what: string) (holds: bool) =
    if not holds then
        failwithf "extracted Fuaran.Trust Custard oracle disagreed under Fable: %s" what

let private ofText (s: string) : bigint list = [ for i in 0 .. s.Length - 1 -> bigint (int s.[i]) ]

// 1. DisclosureFold extracted oracle checks
let private doc: DisclosureFold.policy_doc = {
    pd_valid = true
    pd_viewer_levels = [ ofText "member"; ofText "analyst"; ofText "admin" ]
    pd_surfaces = [ ofText "ui"; ofText "export" ]
    pd_purposes = [ ofText "analytics" ]
    pd_policies = [
        {
            pr_ref = ofText "pol-a"
            pr_surfaces = [ ofText "ui" ]
            pr_purposes = DisclosureFold.OSome [ ofText "analytics" ]
            pr_min_viewer = DisclosureFold.OSome(ofText "analyst")
        }
    ]
}

let private ctxAnalyst: DisclosureFold.egress_ctx = {
    ec_surface = ofText "ui"
    ec_purpose = DisclosureFold.OSome(ofText "analytics")
    ec_viewer_level = DisclosureFold.OSome(ofText "analyst")
}

let private ctxMember: DisclosureFold.egress_ctx = {
    ec_surface = ofText "ui"
    ec_purpose = DisclosureFold.OSome(ofText "analytics")
    ec_viewer_level = DisclosureFold.OSome(ofText "member")
}

expect
    "DisclosureFold admits analyst at ui for pol-a"
    (DisclosureFold.evaluate_doc doc ctxAnalyst (DisclosureFold.CRestricted(ofText "pol-a")) = DisclosureFold.VDisclosable)

expect
    "DisclosureFold refuses member below analyst for pol-a"
    (DisclosureFold.evaluate_doc doc ctxMember (DisclosureFold.CRestricted(ofText "pol-a")) = DisclosureFold
        .VNotDisclosable(ofText "pol-a"))

expect
    "DisclosureFold refuses unknown policy fail-closed"
    (DisclosureFold.evaluate_doc doc ctxAnalyst (DisclosureFold.CRestricted(ofText "unknown")) = DisclosureFold
        .VNotDisclosable(ofText "unknown"))

// 2. TaintFlow extracted oracle checks
let private policies: TaintFlow.policy_entry list = [
    {
        pe_ref = ofText "pa"
        pe_taint_propagating = true
        pe_scope = TaintFlow.OSome(ofText "party-a")
    }
    {
        pe_ref = ofText "pb"
        pe_taint_propagating = true
        pe_scope = TaintFlow.OSome(ofText "party-b")
    }
]

let private routineAOnly: TaintFlow.routine_entry = {
    re_op_id = ofText "agg-k"
    re_versions = [ ofText "v2" ]
    re_accepted_scopes = [ ofText "party-a" ]
}

let private tree =
    TaintFlow.DTDerived(
        TaintFlow.ONone,
        TaintFlow.OSome {
            TaintFlow.pair.first = ofText "agg-k"
            second = TaintFlow.OSome(ofText "v2")
        },
        false,
        [
            TaintFlow.DTLeaf(TaintFlow.OSome(ofText "pa"), false)
            TaintFlow.DTLeaf(TaintFlow.OSome(ofText "pb"), true)
        ]
    )

let private outLbl = TaintFlow.eval_deriv policies [ routineAOnly ] tree

expect "TaintFlow clears party-a at v2" (not (TaintFlow.mem_text (ofText "pa") outLbl.tl_refs))
expect "TaintFlow retains party-b (conjunction)" (TaintFlow.mem_text (ofText "pb") outLbl.tl_refs)
expect "TaintFlow retains AdHocDerived across routine" outLbl.tl_ad_hoc

// 3. RetrievalAlgebra extracted oracle checks
let private scopeS1 = ofText "scope-1"

let private cleanPool: RetrievalAlgebra.raw_candidate list = [
    {
        rc_id = ofText "c1"
        rc_raw_score = 20I
        rc_verdict = RetrievalAlgebra.PVAdmitted(ofText "c1", scopeS1)
    }
    {
        rc_id = ofText "c2"
        rc_raw_score = 10I
        rc_verdict = RetrievalAlgebra.PVAdmitted(ofText "c2", scopeS1)
    }
]

let private poisonedPool: RetrievalAlgebra.raw_candidate list =
    {
        rc_id = ofText "secret"
        rc_raw_score = 999999I
        rc_verdict = RetrievalAlgebra.PVRefused(ofText "denied")
    }
    :: cleanPool

expect
    "RetrievalAlgebra scores and TopK are invariant to inadmissible outlier"
    (RetrievalAlgebra.admit_then_normalize_and_topk scopeS1 2I RetrievalAlgebra.ONone cleanPool = RetrievalAlgebra.admit_then_normalize_and_topk
        scopeS1
        2I
        RetrievalAlgebra.ONone
        poisonedPool)

// 4. ModelInput extracted oracle checks
let private pvOk =
    ModelInput.eval_passage_candidate
        scopeS1
        (ofText "p1")
        scopeS1
        (ofText "hello ⟦inject⟧")
        ModelInput.FUntrustedDocument
        ModelInput.VDisclosable
        [ ModelInput.VDisclosable ]

let private pvBadCit =
    ModelInput.eval_passage_candidate
        scopeS1
        (ofText "p2")
        scopeS1
        (ofText "secret")
        ModelInput.FUntrustedDocument
        ModelInput.VDisclosable
        [ ModelInput.VNotDisclosable(ofText "pol-a") ]

let private assembled =
    ModelInput.assemble_joint scopeS1 [] [] [
        {
            di_id = ofText "i1"
            di_summary = ofText "ok"
            di_verdict = ModelInput.VDisclosable
            di_scope = scopeS1
        }
        {
            di_id = ofText "i2"
            di_summary = ofText "withheld"
            di_verdict = ModelInput.VNotDisclosable(ofText "pol-a")
            di_scope = scopeS1
        }
    ] [ pvOk; pvBadCit ]

expect "ModelInput admits only disclosable items and passages" (ModelInput.is_admissible_input assembled)
expect "ModelInput keeps 1 item and 1 passage" (assembled.mi_items.Length = 1 && assembled.mi_passages.Length = 1)

// 5. ReleaseGridNoninterference extracted oracle checks
let private rgOut1 =
    ReleaseGridNoninterference.evaluate_release_grid
        ReleaseGridNoninterference.witness_spec
        ReleaseGridNoninterference.witness_ds1

let private rgOut2 =
    ReleaseGridNoninterference.evaluate_release_grid
        ReleaseGridNoninterference.witness_spec
        ReleaseGridNoninterference.witness_ds2

let private rgNaive1 =
    ReleaseGridNoninterference.evaluate_without_tracker
        ReleaseGridNoninterference.witness_spec
        ReleaseGridNoninterference.witness_ds1

let private rgNaive2 =
    ReleaseGridNoninterference.evaluate_without_tracker
        ReleaseGridNoninterference.witness_spec
        ReleaseGridNoninterference.witness_ds2

expect
    "ReleaseGridNoninterference suppresses tracker-differenced pair identically across witness datasets"
    (rgOut1 = rgOut2)

expect "ReleaseGridNoninterference naive evaluator without tracker check leaks difference" (rgNaive1 <> rgNaive2)

printfn "fable oracle: green"
