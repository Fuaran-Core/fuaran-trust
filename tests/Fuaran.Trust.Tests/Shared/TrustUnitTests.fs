// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

/// Cross-host algebraic law, pipeline, citation, ModelInput, and keyed-commitment redaction unit tests.
module Fuaran.Trust.Tests.TrustUnitTests

open Fuaran.Core
open Fuaran.AI
open Fuaran.Trust
open Fuaran.Trust.Tests.Check

let private samplePolicy: TrustPolicyDocument = {
    FormatVersion = 1
    DocumentId = "unit-policy-v1"
    EffectPolicy = None
    ViewerLevels = [ "public"; "member"; "analyst"; "steward" ]
    Surfaces = [ "ai_prompt"; "canonical_store"; "ephemeral_session"; "session_log"; "ui" ]
    Purposes = [ "analytics"; "audit" ]
    AdHocPermittedSurfaces = Set.ofList [ "ephemeral_session" ]
    Policies =
        Map.ofList [
            "pol-a",
            {
                PolicyRef = "pol-a"
                Mode = TrustMode.TaintPropagating
                PermittedSurfaces = Set.ofList [ "ui" ]
                PermittedPurposes = Some(Set.ofList [ "analytics" ])
                MinimumViewerLevel = Some "analyst"
                ContributorScope = Some "party-a"
            }
            "pol-b",
            {
                PolicyRef = "pol-b"
                Mode = TrustMode.TaintPropagating
                PermittedSurfaces = Set.ofList [ "ui" ]
                PermittedPurposes = None
                MinimumViewerLevel = None
                ContributorScope = Some "party-b"
            }
            "pol-u",
            {
                PolicyRef = "pol-u"
                Mode = TrustMode.TaintPropagating
                PermittedSurfaces = Set.empty
                PermittedPurposes = None
                MinimumViewerLevel = None
                ContributorScope = None
            }
        ]
    DeclassificationRoutines =
        Map.ofList [
            "agg-v2",
            {
                OperationId = "agg-v2"
                Versions = Set.ofList [ "v2" ]
                AcceptedScopes = Set.ofList [ "party-a" ]
                Rationale = "v2 k-threshold rollup"
                BudgetKey = Some "b-agg"
            }
        ]
    Budgets = Map.ofList [ "b-agg", 3L ]
}

let cases: Case list = [
    case "TaintLabel product lattice satisfies all join-semilattice and narrowing laws and go-red broken operators fail"
    <| fun expect ->
        let vocab = TaintLabel.vocabulary [ "pol-a"; "pol-b"; "pol-u" ]
        equal expect "16 elements in 3-policy x AdHoc product lattice" 16 vocab.Length
        equal expect "join laws hold exhaustively" [] (TaintLabel.joinLawFailures vocab)

        let clearsA r = r = "pol-a"
        equal expect "narrowing laws hold exhaustively" [] (TaintLabel.narrowingLawFailures clearsA vocab)

        // Go-red control 1: a broken join that drops the right operand's AdHocDerived flag violates commutativity & upper-bound
        let brokenJoin (l: TaintLabel) (r: TaintLabel) =
            TaintLabel.create (Set.union l.PolicyRefs r.PolicyRefs) l.AdHocDerived

        expect "broken join caught by joinLawFailuresOf" (not (TaintLabel.joinLawFailuresOf brokenJoin vocab).IsEmpty)

        // Go-red control 2: a broken narrowing that clears AdHocDerived violates narrowingLawFailuresOf
        let brokenNarrow clears (l: TaintLabel) =
            TaintLabel.create (l.PolicyRefs |> Set.filter (clears >> not)) false

        expect
            "broken narrowing clearing AdHocDerived caught by narrowingLawFailuresOf"
            (not (TaintLabel.narrowingLawFailuresOf brokenNarrow clearsA vocab).IsEmpty)

    case
        "TransformTaint computes pipeline taint across joins and version-narrowed operations without mutating AdHocDerived"
    <| fun expect ->
        let sourceLabel src =
            match src with
            | "src-a" -> TaintLabel.ofPolicyRef "pol-a"
            | "src-scratch" -> TaintLabel.adHoc
            | _ -> TaintLabel.bottom

        let stepsWrongVer = [
            TransformStep.Unary
            TransformStep.Join "src-scratch"
            TransformStep.Operation("agg-v2", Some "v1")
        ]

        let outWrongVer =
            TransformTaint.evaluatePipeline samplePolicy sourceLabel "src-a" stepsWrongVer

        equal expect "unnamed v1 retains pol-a" [ "pol-a" ] (TaintLabel.policyRefs outWrongVer)
        equal expect "unnamed v1 retains AdHocDerived" true outWrongVer.AdHocDerived

        let stepsRightVer = [
            TransformStep.Join "src-scratch"
            TransformStep.Operation("agg-v2", Some "v2")
        ]

        let outRightVer =
            TransformTaint.evaluatePipeline samplePolicy sourceLabel "src-a" stepsRightVer

        equal expect "v2 clears pol-a" [] (TaintLabel.policyRefs outRightVer)
        equal expect "v2 preserves AdHocDerived" true outRightVer.AdHocDerived

    case "TrustTaint cycle guard terminates cleanly on cyclic malformed graphs without infinite recursion"
    <| fun expect ->
        let cyclicGraph =
            Map.ofList [
                "c1",
                {
                    NodeId = "c1"
                    Classification = TrustClassification.Restricted "pol-a"
                    Operation = None
                    UpstreamIds = [ "c2" ]
                    IsAdHocScratch = false
                }
                "c2",
                {
                    NodeId = "c2"
                    Classification = TrustClassification.Surfaceable
                    Operation = None
                    UpstreamIds = [ "c1" ]
                    IsAdHocScratch = false
                }
            ]

        let outcome = TrustTaint.analyze samplePolicy Map.empty cyclicGraph "c2"
        equal expect "cyclic graph retains pol-a taint" [ "pol-a" ] outcome.InheritedPolicyRefs

    case
        "Session citation succeeds when verified in VerifiedSessions and CommitmentKey rejects short salts and changes across keys"
    <| fun expect ->
        let scope =
            match ResolvedScope.tryCreate "scope-alpha" with
            | Ok s -> s
            | Error e -> failwith e

        let egress = EgressContext.create "ai_prompt" (Some "analytics") (Some "analyst")

        let cand: PassageCandidate = {
            PassageId = "p-sess"
            Scope = "scope-alpha"
            Text = "Verified session query card"
            Source = Some "session-card"
            Framing = PassageFraming.HostAuthored
            Classification = TrustClassification.Surfaceable
            Citations = [ CitationRef.Session("sess-9", "commit-xyz") ]
        }

        let refusedUncomposed =
            PassageAdmission.evaluate samplePolicy egress CitationContext.empty scope cand

        match refusedUncomposed with
        | PassageVerdict.Refused(_, reason) ->
            expect "uncomposed session refuses fail-closed" (reason.Contains "session-verifier-uncomposed")
        | PassageVerdict.Admitted _ -> expect "uncomposed session must not admit" false

        let composedCtx = {
            CitationContext.empty with
                VerifiedSessions = Map.ofList [ ("sess-9", "commit-xyz"), DisclosureVerdict.Disclosable ]
        }

        match PassageAdmission.evaluate samplePolicy egress composedCtx scope cand with
        | PassageVerdict.Admitted p -> equal expect "verified session passage admitted" "p-sess" p.PassageId
        | PassageVerdict.Refused(_, r) -> expect ("verified session unexpectedly refused: " + r) false

        // Keyed-commitment checks: < 16 bytes rejected; distinct keys yield distinct commitments for identical field & value
        expect "empty salt rejected" (Result.isError (CommitmentKey.tryOfUtf8Salt ""))
        expect "short 8-byte salt rejected" (Result.isError (CommitmentKey.tryOfUtf8Salt "shortkey"))

        match
            CommitmentKey.tryOfUtf8Salt "0123456789abcdef-key-one",
            CommitmentKey.tryOfUtf8Salt "0123456789abcdef-key-two"
        with
        | Ok k1, Ok k2 ->
            match
                SessionLogRedaction.commit k1 "salary" "100000",
                SessionLogRedaction.commit k2 "salary" "100000",
                SessionLogRedaction.commit k1 "bonus" "100000"
            with
            | Ok c1, Ok c2, Ok cDifferentField ->
                expect "distinct host keys produce distinct commitments" (c1 <> c2)
                expect "distinct fieldIds produce distinct commitments (domain-framed)" (c1 <> cDifferentField)
            | _ -> expect "commit calls succeeded" false
        | _ -> expect "16+ byte keys accepted" false
]
