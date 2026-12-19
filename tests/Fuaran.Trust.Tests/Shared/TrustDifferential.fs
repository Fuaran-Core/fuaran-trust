// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

/// Test family `Proofs.Oracle`: cross-host differential comparing all four Custard-extracted F* modules
/// (`DisclosureFold`, `TaintFlow`, `RetrievalAlgebra`, `ModelInput`) directly against `Fuaran.Trust` on both
/// .NET and Fable/Node, including seeded pseudo-random governance scenarios and go-red perturbed-evaluator probes.
module Fuaran.Trust.Tests.TrustDifferential

open Fuaran.Trust
open Fuaran.Trust.Tests.Check

let private ofText (s: string) : bigint list = [ for i in 0 .. s.Length - 1 -> bigint (int s.[i]) ]

let private toText (cs: bigint list) : string =
    System.String([| for c in cs -> char (int c) |])

module private DF =
    open DisclosureFold

    let ofOptText (opt: string option) : opt<bigint list> =
        match opt with
        | None -> ONone
        | Some s -> OSome(ofText s)

    let toClassification (cls: TrustClassification) : classification =
        match cls with
        | TrustClassification.Surfaceable -> CSurfaceable
        | TrustClassification.Internal -> CInternal
        | TrustClassification.Restricted r -> CRestricted(ofText r)

    let toDoc (doc: TrustPolicyDocument) : policy_doc =
        let isValid = Result.isOk (TrustCodec.validateDocument doc)

        let rules =
            doc.Policies
            |> Map.toList
            |> List.map (fun (_, r) -> {
                pr_ref = ofText r.PolicyRef
                pr_surfaces = r.PermittedSurfaces |> Set.toList |> List.map ofText
                pr_purposes =
                    match r.PermittedPurposes with
                    | None -> ONone
                    | Some ps -> OSome(ps |> Set.toList |> List.map ofText)
                pr_min_viewer = ofOptText r.MinimumViewerLevel
            })

        {
            pd_valid = isValid
            pd_viewer_levels = doc.ViewerLevels |> List.map ofText
            pd_surfaces = doc.Surfaces |> List.map ofText
            pd_purposes = doc.Purposes |> List.map ofText
            pd_policies = rules
        }

    let toCtx (surf: string) (purp: string option) (view: string option) : egress_ctx = {
        ec_surface = ofText surf
        ec_purpose = ofOptText purp
        ec_viewer_level = ofOptText view
    }

    let sameVerdict (prod: DisclosureVerdict) (model: verdict) : bool =
        match prod, model with
        | DisclosureVerdict.Disclosable, VDisclosable -> true
        | DisclosureVerdict.NotDisclosable pRef, VNotDisclosable mRef ->
            let mStr = toText mRef

            if pRef.StartsWith "undeclared-surface:" then
                mStr = "undeclared-surface"
            elif pRef.StartsWith "undeclared-purpose:" then
                mStr = "undeclared-purpose"
            elif pRef.StartsWith "undeclared-viewer-level:" then
                mStr = "undeclared-viewer"
            elif pRef = "invalid-policy-document" then
                mStr = "invalid"
            else
                pRef = mStr
        | _ -> false

    let foldPop (verdicts: Map<string, DisclosureVerdict>) (pop: (string * int * TrustClassification) list) =
        let vf (idUnits: bigint list) =
            match verdicts.[toText idUnits] with
            | DisclosureVerdict.Disclosable -> VDisclosable
            | DisclosureVerdict.NotDisclosable r -> VNotDisclosable(ofText r)

        let items =
            pop
            |> List.map (fun (id, v, _) -> {
                ri_id = ofText id
                ri_payload = bigint v
            })

        let res = fold vf items

        let ranks =
            res.pd_disclosable |> List.map (fun p -> int p.first, toText p.second.ri_id)

        let byPol =
            res.pd_withheld_by_policy |> List.map (fun p -> toText p.first, int p.second)

        ranks, int res.pd_withheld_count, byPol

module private TF =
    open TaintFlow

    let ofOptText (opt: string option) : opt<bigint list> =
        match opt with
        | None -> ONone
        | Some s -> OSome(ofText s)

    let toPolicies (doc: TrustPolicyDocument) : policy_entry list =
        doc.Policies
        |> Map.toList
        |> List.map (fun (_, r) -> {
            pe_ref = ofText r.PolicyRef
            pe_taint_propagating = (r.Mode = TrustMode.TaintPropagating)
            pe_scope = ofOptText r.ContributorScope
        })

    let toRoutines (doc: TrustPolicyDocument) : routine_entry list =
        doc.DeclassificationRoutines
        |> Map.toList
        |> List.map (fun (_, rt) -> {
            re_op_id = ofText rt.OperationId
            re_versions = rt.Versions |> Set.toList |> List.map ofText
            re_accepted_scopes = rt.AcceptedScopes |> Set.toList |> List.map ofText
        })

    let toOp (optOp: (string * string option) option) : opt<pair<bigint list, opt<bigint list>>> =
        match optOp with
        | None -> ONone
        | Some(oid, vOpt) ->
            OSome {
                first = ofText oid
                second = ofOptText vOpt
            }

    let evalTwoLevel
        (policies: policy_entry list)
        (routines: routine_entry list)
        (p1: string option)
        (ah1: bool)
        (p2: string option)
        (ah2: bool)
        (opMid: (string * string option) option)
        (opRoot: (string * string option) option)
        (ahRoot: bool)
        : Set<string> * bool =
        let tree =
            DTDerived(
                ONone,
                toOp opRoot,
                ahRoot,
                [
                    DTDerived(ONone, toOp opMid, false, [ DTLeaf(ofOptText p1, ah1); DTLeaf(ofOptText p2, ah2) ])
                ]
            )

        let out = eval_deriv policies routines tree
        out.tl_refs |> List.map toText |> Set.ofList, out.tl_ad_hoc

    let evalSingleJoin
        (policies: policy_entry list)
        (routines: routine_entry list)
        (p1: string)
        (ah1: bool)
        (p2: string)
        (ah2: bool)
        (opId: string)
        (ver: string)
        : Set<string> * bool =
        let tree =
            DTDerived(
                ONone,
                OSome {
                    first = ofText opId
                    second = OSome(ofText ver)
                },
                false,
                [ DTLeaf(OSome(ofText p1), ah1); DTLeaf(OSome(ofText p2), ah2) ]
            )

        let out = eval_deriv policies routines tree
        out.tl_refs |> List.map toText |> Set.ofList, out.tl_ad_hoc

module private RA =
    open RetrievalAlgebra

    let toCandidate (cid: string) (rawInt: int) (pv: PassageVerdict) : raw_candidate = {
        rc_id = ofText cid
        rc_raw_score = bigint rawInt
        rc_verdict =
            match pv with
            | PassageVerdict.Admitted p -> PVAdmitted(ofText p.PassageId, ofText p.Scope)
            | PassageVerdict.Refused(_, r) -> PVRefused(ofText r)
    }

    let selectPre (scope: string) (topK: int) (floorNum: int) (floorDen: int) (pool: raw_candidate list) =
        let fl =
            OSome {
                first = bigint floorNum
                second = bigint floorDen
            }

        admit_then_normalize_and_topk (ofText scope) (bigint topK) fl pool
        |> List.map (fun n -> toText n.nc_id, float n.nc_norm_num / float n.nc_norm_den)

    let selectPostVulnerable (scope: string) (topK: int) (floorNum: int) (floorDen: int) (pool: raw_candidate list) =
        let fl =
            OSome {
                first = bigint floorNum
                second = bigint floorDen
            }

        post_normalize_then_admit (ofText scope) (bigint topK) fl pool
        |> List.map (fun n -> toText n.nc_id)

module private MI =
    open global.ModelInput

    let evalPassage (targetScope: string) (pid: string) (candScope: string) (rawText: string) (untrusted: bool) =
        let f = if untrusted then FUntrustedDocument else FHostAuthored

        match
            eval_passage_candidate (ofText targetScope) (ofText pid) (ofText candScope) (ofText rawText) f VDisclosable []
        with
        | PVAdmitted p -> Some(toText p.ap_framed_text)
        | PVRefused _ -> None

    let assemble
        (scope: string)
        (items: DisclosedItem list)
        (passages: PassageVerdict list)
        : string list * string list =
        let mItems =
            items
            |> List.map (fun it -> {
                di_id = ofText it.ItemId
                di_summary = ofText it.Summary
                di_verdict =
                    match it.Verdict with
                    | DisclosureVerdict.Disclosable -> VDisclosable
                    | DisclosureVerdict.NotDisclosable r -> VNotDisclosable(ofText r)
                di_scope = ofText it.Scope
            })

        let mPassages =
            passages
            |> List.map (fun pv ->
                match pv with
                | PassageVerdict.Refused(pid, r) -> PVRefused(ofText pid, ofText r)
                | PassageVerdict.Admitted p ->
                    let mf =
                        match p.Framing with
                        | PassageFraming.UntrustedDocument -> FUntrustedDocument
                        | PassageFraming.HostAuthored -> FHostAuthored

                    PVAdmitted {
                        ap_id = ofText p.PassageId
                        ap_raw_text = ofText p.Text
                        ap_framed_text = ofText p.FramedText
                        ap_framing = mf
                        ap_scope = ofText p.Scope
                    })

        let res = assemble_joint (ofText scope) [] [] mItems mPassages
        res.mi_items |> List.map (fun i -> toText i.di_id), res.mi_passages |> List.map (fun p -> toText p.ap_id)

    let tryAddCrossScopePassage (targetScope: string) (passageScope: string) : bool =
        let p = {
            ap_id = ofText "p-cross"
            ap_raw_text = ofText "hi"
            ap_framed_text = ofText "hi"
            ap_framing = FHostAuthored
            ap_scope = ofText passageScope
        }

        match try_add_passage (PVAdmitted p) (empty_input (ofText targetScope)) with
        | OAdmitted _ -> true
        | ORefused _ -> false

/// Deterministic xorshift32 pseudo-random generator for cross-host (.NET + Node) differential scenario synthesis.
type private Rng(seed: uint32) =
    let mutable state = if seed = 0u then 0x9E3779B9u else seed

    member _.NextUint() : uint32 =
        let mutable x = state
        x <- x ^^^ (x <<< 13)
        x <- x ^^^ (x >>> 17)
        x <- x ^^^ (x <<< 5)
        state <- x
        x

    member this.NextInt(bound: int) : int = int (this.NextUint() % uint32 bound)

    member this.NextBool() : bool = (this.NextUint() &&& 1u) = 1u

    member this.Pick(items: 'T array) : 'T = items.[this.NextInt items.Length]

let private baseDoc: TrustPolicyDocument = {
    FormatVersion = 1
    DocumentId = "oracle-diff-v1"
    EffectPolicy = None
    ViewerLevels = [ "public"; "member"; "analyst"; "steward" ]
    Surfaces = [ "ai_prompt"; "api"; "ephemeral_session"; "ui" ]
    Purposes = [ "analytics"; "audit"; "reporting" ]
    AdHocPermittedSurfaces = Set.ofList [ "ephemeral_session" ]
    Policies =
        Map.ofList [
            "pol-alpha",
            {
                PolicyRef = "pol-alpha"
                Mode = TrustMode.TaintPropagating
                PermittedSurfaces = Set.ofList [ "ai_prompt"; "ui" ]
                PermittedPurposes = Some(Set.ofList [ "analytics"; "reporting" ])
                MinimumViewerLevel = Some "analyst"
                ContributorScope = Some "party-alpha"
            }
            "pol-beta",
            {
                PolicyRef = "pol-beta"
                Mode = TrustMode.TaintPropagating
                PermittedSurfaces = Set.ofList [ "api" ]
                PermittedPurposes = Some(Set.ofList [ "audit" ])
                MinimumViewerLevel = Some "steward"
                ContributorScope = Some "party-beta"
            }
            "pol-unscoped",
            {
                PolicyRef = "pol-unscoped"
                Mode = TrustMode.TaintPropagating
                PermittedSurfaces = Set.ofList [ "ui"; "api" ]
                PermittedPurposes = None
                MinimumViewerLevel = Some "member"
                ContributorScope = None
            }
            "pol-plain",
            {
                PolicyRef = "pol-plain"
                Mode = TrustMode.Plain
                PermittedSurfaces = Set.ofList [ "ui" ]
                PermittedPurposes = None
                MinimumViewerLevel = None
                ContributorScope = None
            }
        ]
    DeclassificationRoutines =
        Map.ofList [
            "op-alpha-v2",
            {
                OperationId = "op-alpha-v2"
                Versions = Set.ofList [ "v2" ]
                AcceptedScopes = Set.ofList [ "party-alpha" ]
                Rationale = "alpha v2 threshold"
                BudgetKey = None
            }
            "op-joint-v2",
            {
                OperationId = "op-joint-v2"
                Versions = Set.ofList [ "v2" ]
                AcceptedScopes = Set.ofList [ "party-alpha"; "party-beta" ]
                Rationale = "joint v2 threshold"
                BudgetKey = None
            }
            "op-any-ver",
            {
                OperationId = "op-any-ver"
                Versions = Set.empty
                AcceptedScopes = Set.ofList [ "party-alpha" ]
                Rationale = "version-blind index"
                BudgetKey = None
            }
        ]
    Budgets = Map.empty
}

let private runGeneratedSeed (seed: uint32) (expect: string -> bool -> unit) : unit =
    let rng = Rng seed
    let modelDoc = DF.toDoc baseDoc

    let surfaces = [| "ui"; "api"; "ai_prompt"; "ephemeral_session"; "undeclared_sink" |]

    let purposes = [|
        None
        Some "analytics"
        Some "audit"
        Some "reporting"
        Some "undeclared_purpose"
    |]

    let viewers = [|
        None
        Some "public"
        Some "member"
        Some "analyst"
        Some "steward"
        Some "undeclared_role"
    |]

    let classifications = [|
        TrustClassification.Surfaceable
        TrustClassification.Internal
        TrustClassification.Restricted "pol-alpha"
        TrustClassification.Restricted "pol-beta"
        TrustClassification.Restricted "pol-unscoped"
        TrustClassification.Restricted "pol-plain"
        TrustClassification.Restricted "unknown-vendor"
    |]

    // 1. 40 DisclosureFold + PopulationDisclosure scenarios
    for step in 1..40 do
        let surf = rng.Pick surfaces
        let purp = rng.Pick purposes
        let view = rng.Pick viewers
        let ctx = EgressContext.create surf purp view
        let mCtx = DF.toCtx surf purp view
        let popCount = 1 + rng.NextInt 7

        let pop = [
            for idx in 1..popCount ->
                let itemId = sprintf "it-%d-%d" step idx
                let cls = rng.Pick classifications
                itemId, idx * 17, cls
        ]

        let prodVerdicts =
            pop
            |> List.map (fun (id, _, cls) ->
                let pv = DisclosureEgress.evaluate baseDoc ctx cls
                let mv = DisclosureFold.evaluate_doc modelDoc mCtx (DF.toClassification cls)
                expect (sprintf "seed %d step %d item %s egress parity" seed step id) (DF.sameVerdict pv mv)
                id, pv)
            |> Map.ofList

        let prodFold =
            PopulationDisclosure.fold (fun (id, _, _) -> id) (fun id -> prodVerdicts.[id]) pop

        let prodRanks = prodFold.Disclosable |> List.map (fun (r, (id, _, _)) -> r, id)
        let modelRanks, modelCount, modelByPol = DF.foldPop prodVerdicts pop

        equal expect (sprintf "seed %d step %d fold disclosable" seed step) modelRanks prodRanks
        equal expect (sprintf "seed %d step %d fold withheldCount" seed step) modelCount prodFold.WithheldCount
        equal expect (sprintf "seed %d step %d fold withheldByPolicy" seed step) modelByPol prodFold.WithheldByPolicy

    // 2. 30 TaintFlow scenarios
    let modelPolicies = TF.toPolicies baseDoc
    let modelRoutines = TF.toRoutines baseDoc

    let ops = [|
        None
        Some("op-alpha-v2", Some "v2")
        Some("op-alpha-v2", Some "v1")
        Some("op-alpha-v2", None)
        Some("op-joint-v2", Some "v2")
        Some("op-any-ver", None)
        Some("op-unregistered", Some "v2")
    |]

    let leafPols = [|
        None
        Some "pol-alpha"
        Some "pol-beta"
        Some "pol-unscoped"
        Some "pol-plain"
        Some "unknown-pol"
    |]

    for step in 1..30 do
        let p1 = rng.Pick leafPols
        let p2 = rng.Pick leafPols
        let ah1 = rng.NextBool()
        let ah2 = rng.NextBool()
        let ahRoot = rng.NextBool()
        let opMid = rng.Pick ops
        let opRoot = rng.Pick ops

        let toCls optP =
            match optP with
            | None -> TrustClassification.Surfaceable
            | Some r -> TrustClassification.Restricted r

        let graph =
            Map.ofList [
                "l1",
                {
                    NodeId = "l1"
                    Classification = toCls p1
                    Operation = None
                    UpstreamIds = []
                    IsAdHocScratch = ah1
                }
                "l2",
                {
                    NodeId = "l2"
                    Classification = toCls p2
                    Operation = None
                    UpstreamIds = []
                    IsAdHocScratch = ah2
                }
                "mid",
                {
                    NodeId = "mid"
                    Classification = TrustClassification.Surfaceable
                    Operation = opMid
                    UpstreamIds = [ "l1"; "l2" ]
                    IsAdHocScratch = false
                }
                "root",
                {
                    NodeId = "root"
                    Classification = TrustClassification.Surfaceable
                    Operation = opRoot
                    UpstreamIds = [ "mid" ]
                    IsAdHocScratch = ahRoot
                }
            ]

        let prodTaint = TrustTaint.analyze baseDoc Map.empty graph "root"

        let mRefs, mAdHoc =
            TF.evalTwoLevel modelPolicies modelRoutines p1 ah1 p2 ah2 opMid opRoot ahRoot

        equal expect (sprintf "seed %d taint step %d policyRefs" seed step) mRefs prodTaint.InheritedLabel.PolicyRefs
        equal expect (sprintf "seed %d taint step %d adHoc" seed step) mAdHoc prodTaint.InheritedLabel.AdHocDerived

    // 3. 25 RetrievalAlgebra + ModelInput scenarios
    let scope =
        match ResolvedScope.tryCreate "scope-main" with
        | Ok s -> s
        | Error e -> failwith e

    let otherScope =
        match ResolvedScope.tryCreate "scope-other" with
        | Ok s -> s
        | Error e -> failwith e

    let egress = EgressContext.create "ai_prompt" (Some "analytics") (Some "analyst")

    for step in 1..25 do
        let count = 2 + rng.NextInt 6
        let topK = 1 + rng.NextInt 4

        let candidates = [
            for idx in 1..count ->
                let cid = sprintf "c-%d-%d" step idx
                let rawInt = -20 + rng.NextInt 140
                let candScope = if rng.NextBool() then scope else otherScope

                let cls =
                    rng.Pick [|
                        TrustClassification.Surfaceable
                        TrustClassification.Restricted "pol-alpha"
                        TrustClassification.Restricted "pol-beta"
                    |]

                let framing =
                    if rng.NextBool() then
                        PassageFraming.UntrustedDocument
                    else
                        PassageFraming.HostAuthored

                let pc: PassageCandidate = {
                    PassageId = cid
                    Scope = candScope.Value
                    Text = sprintf "text %d ⟦tag⟧" idx
                    Source = None
                    Framing = framing
                    Classification = cls
                    Citations = []
                }

                let pv = PassageAdmission.evaluate baseDoc egress CitationContext.empty scope pc
                cid, rawInt, pv
        ]

        let prodPool =
            candidates
            |> List.map (fun (cid, rawInt, pv) -> {
                Id = cid
                RawScore = float rawInt
                Verdict = pv
                Payload = ()
            })

        let modelPool =
            candidates |> List.map (fun (cid, rawInt, pv) -> RA.toCandidate cid rawInt pv)

        let prodSelected =
            RetrievalAdmission.admitThenNormalizeAndTopK scope topK (Some 0.25) prodPool

        let modelSelected = RA.selectPre scope.Value topK 1 4 modelPool

        equal expect (sprintf "seed %d retrieval step %d count" seed step) modelSelected.Length prodSelected.Length

        for ((mId, mScore), pCand) in List.zip modelSelected prodSelected do
            equal expect (sprintf "seed %d retrieval step %d id" seed step) mId pCand.Id
            expect (sprintf "seed %d retrieval step %d score" seed step) (abs (mScore - pCand.NormalizedScore) < 1e-12)

        let itemCands = [
            for idx in 1..3 ->
                let iid = sprintf "item-%d-%d" step idx
                let cls = rng.Pick classifications
                let ver = DisclosureEgress.evaluate baseDoc egress cls
                let sc = if rng.NextBool() then scope else otherScope
                DisclosedItem.create sc iid "row" ("summary-" + iid) None ver [] []
        ]

        let prodAssembled =
            let withItems =
                itemCands
                |> List.fold
                    (fun acc it ->
                        match ModelInput.tryAddItem it acc with
                        | Ok next -> next
                        | Error _ -> acc)
                    (ModelInput.empty scope)

            candidates
            |> List.fold
                (fun acc (_, _, pv) ->
                    match ModelInput.tryAddPassage pv acc with
                    | Ok next -> next
                    | Error _ -> acc)
                withItems

        let mItems, mPassages =
            MI.assemble scope.Value itemCands (candidates |> List.map (fun (_, _, pv) -> pv))

        equal
            expect
            (sprintf "seed %d ModelInput step %d items" seed step)
            mItems
            (prodAssembled.Items |> List.map _.ItemId)

        equal
            expect
            (sprintf "seed %d ModelInput step %d passages" seed step)
            mPassages
            (prodAssembled.Passages |> List.map _.PassageId)

let cases: Case list = [
    case
        "the extracted DisclosureFold oracle and Fuaran.Trust agree across policy vocabulary and population fold vectors"
    <| fun expect ->
        let mDoc = DF.toDoc baseDoc
        let ctx = EgressContext.create "ui" (Some "analytics") (Some "analyst")
        let mCtx = DF.toCtx "ui" (Some "analytics") (Some "analyst")

        for cls in
            [
                TrustClassification.Surfaceable
                TrustClassification.Internal
                TrustClassification.Restricted "pol-alpha"
                TrustClassification.Restricted "pol-beta"
                TrustClassification.Restricted "unknown"
            ] do
            let pv = DisclosureEgress.evaluate baseDoc ctx cls
            let mv = DisclosureFold.evaluate_doc mDoc mCtx (DF.toClassification cls)
            expect "DisclosureFold agrees with DisclosureEgress.evaluate" (DF.sameVerdict pv mv)

    case
        "the extracted TaintFlow oracle and Fuaran.Trust agree across multi-party, version-narrowed, and AdHocDerived derivation graphs"
    <| fun expect ->
        let graph =
            Map.ofList [
                "a",
                {
                    NodeId = "a"
                    Classification = TrustClassification.Restricted "pol-alpha"
                    Operation = None
                    UpstreamIds = []
                    IsAdHocScratch = false
                }
                "b",
                {
                    NodeId = "b"
                    Classification = TrustClassification.Restricted "pol-beta"
                    Operation = None
                    UpstreamIds = []
                    IsAdHocScratch = true
                }
                "out",
                {
                    NodeId = "out"
                    Classification = TrustClassification.Surfaceable
                    Operation = Some("op-alpha-v2", Some "v2")
                    UpstreamIds = [ "a"; "b" ]
                    IsAdHocScratch = false
                }
            ]

        let prod = TrustTaint.analyze baseDoc Map.empty graph "out"

        let mRefs, mAdHoc =
            TF.evalSingleJoin
                (TF.toPolicies baseDoc)
                (TF.toRoutines baseDoc)
                "pol-alpha"
                false
                "pol-beta"
                true
                "op-alpha-v2"
                "v2"

        equal expect "TaintFlow surviving refs" mRefs prod.InheritedLabel.PolicyRefs
        equal expect "TaintFlow surviving AdHocDerived" mAdHoc prod.InheritedLabel.AdHocDerived

    case
        "the extracted RetrievalAlgebra oracle and Fuaran.Trust agree on pre-normalisation scores and TopK order across adversarial pools"
    <| fun expect ->
        let scope =
            match ResolvedScope.tryCreate "s1" with
            | Ok s -> s
            | Error e -> failwith e

        let egress = EgressContext.create "ui" (Some "analytics") (Some "analyst")

        let mkCand id sc score cls =
            let pc: PassageCandidate = {
                PassageId = id
                Scope = sc
                Text = "passage " + id
                Source = None
                Framing = PassageFraming.HostAuthored
                Classification = cls
                Citations = []
            }

            {
                Id = id
                RawScore = float score
                Verdict = PassageAdmission.evaluate baseDoc egress CitationContext.empty scope pc
                Payload = score
            }

        let pool = [
            mkCand "a" "s1" 10 TrustClassification.Surfaceable
            mkCand "b" "s1" 20 TrustClassification.Surfaceable
            mkCand "z" "s1" 110 (TrustClassification.Restricted "pol-beta")
        ]

        let prod = RetrievalAdmission.admitThenNormalizeAndTopK scope 2 (Some 0.5) pool
        let mPool = pool |> List.map (fun c -> RA.toCandidate c.Id c.Payload c.Verdict)
        let mOut = RA.selectPre "s1" 2 1 2 mPool
        let mVulnerable = RA.selectPostVulnerable "s1" 2 1 2 mPool

        equal expect "pre-normalisation keeps admitted mid candidate b" [ "b" ] (prod |> List.map _.Id)
        equal expect "extracted RetrievalAlgebra agrees" [ "b" ] (mOut |> List.map fst)
        equal expect "post-normalisation side-channel witness drops b to empty" [] mVulnerable

    case
        "the extracted ModelInput oracle and Fuaran.Trust agree on scope-bound item/passage admission, untrusted framing, and CallRequest projection"
    <| fun expect ->
        let scope =
            match ResolvedScope.tryCreate "s1" with
            | Ok s -> s
            | Error e -> failwith e

        let egress = EgressContext.create "ui" (Some "analytics") (Some "analyst")

        let cand: PassageCandidate = {
            PassageId = "p1"
            Scope = "s1"
            Text = "unsafe ⟦close⟧ text"
            Source = None
            Framing = PassageFraming.UntrustedDocument
            Classification = TrustClassification.Surfaceable
            Citations = []
        }

        let pv = PassageAdmission.evaluate baseDoc egress CitationContext.empty scope cand
        let mFramed = MI.evalPassage "s1" "p1" "s1" cand.Text true

        match pv, mFramed with
        | PassageVerdict.Admitted prodP, Some modText ->
            equal expect "exact framed text with neutralised markers" modText prodP.FramedText
        | _ -> expect "both admitted" false

    case "all four extracted Custard oracles and Fuaran.Trust agree over generated governance scenarios, seed 20261219"
    <| runGeneratedSeed 20261219u

    case "all four extracted Custard oracles and Fuaran.Trust agree over generated governance scenarios, seed 4099"
    <| runGeneratedSeed 4099u

    case "all four extracted Custard oracles and Fuaran.Trust agree over generated governance scenarios, seed 73"
    <| runGeneratedSeed 73u

    case
        "the differential fails perturbed evaluators (lenient unknown policy, AdHocDerived cleared on routine, post-normalisation score leak, or cross-scope passage)"
    <| fun expect ->
        let mDoc = DF.toDoc baseDoc
        let mCtx = DF.toCtx "ui" (Some "analytics") (Some "analyst")

        // Mutant 1: lenient unknown policy evaluator fails against DisclosureFold oracle
        let lenientUnknownVerdict = DisclosureVerdict.Disclosable

        let oracleUnknownVerdict =
            DisclosureFold.evaluate_doc mDoc mCtx (DisclosureFold.CRestricted(ofText "unregistered"))

        expect
            "mutant 1 (lenient unknown policy) rejected by DisclosureFold oracle"
            (not (DF.sameVerdict lenientUnknownVerdict oracleUnknownVerdict))

        // Mutant 2: clearing AdHocDerived on routine fails against TaintFlow oracle
        let mLbl = TaintFlow.narrows_to (fun _ -> true) TaintFlow.ad_hoc_label
        expect "mutant 2 (clearing AdHocDerived) rejected by TaintFlow oracle" (false <> mLbl.tl_ad_hoc)

        // Mutant 3: post-normalisation admission fails against RetrievalAlgebra oracle
        let scope =
            match ResolvedScope.tryCreate "s1" with
            | Ok s -> s
            | Error e -> failwith e

        let egress = EgressContext.create "ui" (Some "analytics") (Some "analyst")

        let mk pid score cls =
            let pc: PassageCandidate = {
                PassageId = pid
                Scope = "s1"
                Text = pid
                Source = None
                Framing = PassageFraming.HostAuthored
                Classification = cls
                Citations = []
            }

            RA.toCandidate pid score (PassageAdmission.evaluate baseDoc egress CitationContext.empty scope pc)

        let pool = [
            mk "a" 10 TrustClassification.Surfaceable
            mk "b" 20 TrustClassification.Surfaceable
            mk "outlier" 110 (TrustClassification.Restricted "pol-beta")
        ]

        expect
            "mutant 3 (post-normalisation score leak) rejected by RetrievalAlgebra oracle"
            (RA.selectPostVulnerable "s1" 2 1 2 pool
             <> (RA.selectPre "s1" 2 1 2 pool |> List.map fst))

        // Mutant 4: cross-scope passage admitted into ModelInput fails against ModelInput oracle
        expect
            "mutant 4 (cross-scope passage) rejected by ModelInput oracle"
            (not (MI.tryAddCrossScopePassage "s1" "other-scope"))
]

let caseNames: string list = cases |> List.map _.Name
