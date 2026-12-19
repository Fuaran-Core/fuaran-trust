// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

/// Cross-host verdict corpus runner executing every registered suite in `corpus/manifest.json` on both .NET and Fable/Node.
module Fuaran.Trust.Tests.CorpusTests

open System
open Fuaran.Core
open Fuaran.AI
open Fuaran.Trust
open Fuaran.Trust.Room
open Fuaran.Trust.Tests.Check

/// Host filesystem witness allowing both .NET and Node runners to read UTF-8 corpus files from the repository root.
type CorpusHost = {
    RootDir: Result<string, string>
    ReadUtf8: string -> string
}

let private parseJson (label: string) (text: string) : JVal =
    match Canonical.read text with
    | Ok v -> v
    | Error err -> failwithf "%s: JSON parse failed: %s" label (DecodeError.describe err)

let private objMap (label: string) (v: JVal) : Map<string, JVal> =
    match v with
    | JObj entries -> Map.ofList entries
    | other -> failwithf "%s: expected object, got %s" label (JVal.kindName other)

let private reqField (label: string) (name: string) (m: Map<string, JVal>) : JVal =
    match m.TryFind name with
    | Some v -> v
    | None -> failwithf "%s: missing field '%s'" label name

let private reqStr (label: string) (name: string) (m: Map<string, JVal>) : string =
    match reqField label name m with
    | JStr s -> s
    | other -> failwithf "%s.%s: expected string, got %s" label name (JVal.kindName other)

let private optStr (label: string) (name: string) (m: Map<string, JVal>) : string option =
    match m.TryFind name with
    | None -> None
    | Some(JStr s) -> Some s
    | Some other -> failwithf "%s.%s: expected string, got %s" label name (JVal.kindName other)

let private reqBool (label: string) (name: string) (m: Map<string, JVal>) : bool =
    match reqField label name m with
    | JBool b -> b
    | other -> failwithf "%s.%s: expected bool, got %s" label name (JVal.kindName other)

let private reqInt (label: string) (name: string) (m: Map<string, JVal>) : int =
    match reqField label name m with
    | JInt n -> n
    | JFloat f -> int f
    | other -> failwithf "%s.%s: expected int, got %s" label name (JVal.kindName other)

let private reqFloat (label: string) (name: string) (m: Map<string, JVal>) : float =
    match reqField label name m with
    | JInt n -> float n
    | JFloat f -> f
    | other -> failwithf "%s.%s: expected number, got %s" label name (JVal.kindName other)

let private reqArr (label: string) (name: string) (m: Map<string, JVal>) : JVal list =
    match reqField label name m with
    | JArr xs -> xs
    | other -> failwithf "%s.%s: expected array, got %s" label name (JVal.kindName other)

let private strArr (label: string) (name: string) (m: Map<string, JVal>) : string list =
    reqArr label name m
    |> List.map (fun v ->
        match v with
        | JStr s -> s
        | other -> failwithf "%s.%s: expected string element, got %s" label name (JVal.kindName other))

let private readCorpusFile (host: CorpusHost) (fileName: string) : JVal =
    match host.RootDir with
    | Error why -> failwith why
    | Ok root ->
        let fullPath = root + "/corpus/" + fileName
        parseJson fileName (host.ReadUtf8 fullPath)

let private decodeClassificationOrFail (label: string) (v: JVal) : TrustClassification =
    match TrustCodec.decodeClassification label v with
    | Ok cls -> cls
    | Error e -> failwith e

let private decodeVerdictOrFail (label: string) (v: JVal) : DisclosureVerdict =
    match TrustCodec.decodeVerdict label v with
    | Ok ver -> ver
    | Error e -> failwith e

let private decodePolicyOrFail (label: string) (v: JVal) : TrustPolicyDocument =
    match TrustCodec.decodeDocument v with
    | Ok doc -> doc
    | Error e -> failwithf "%s: %s" label e

let cases (host: CorpusHost) : Case list = [
    case "corpus/manifest.json registers all six suites and every required tag is exercised"
    <| fun expect ->
        let manifest = objMap "manifest.json" (readCorpusFile host "manifest.json")

        equal
            expect
            "manifest contentAddressScheme"
            "fuaran-trust-sha256-v1"
            (reqStr "manifest" "contentAddressScheme" manifest)

        let suites = strArr "manifest" "suites" manifest
        let requiredTags = strArr "manifest" "requiredTags" manifest |> Set.ofList
        expect "manifest declares suites" (suites.Length = 6)

        let mutable seenTags: Set<string> = Set.empty

        let recordTags (m: Map<string, JVal>) =
            if m.ContainsKey "tags" then
                for t in strArr "case" "tags" m do
                    seenTags <- seenTags.Add t

        for suiteFile in suites do
            let root = objMap suiteFile (readCorpusFile host suiteFile)

            for key in
                [
                    "validDocuments"
                    "invalidDocuments"
                    "egressCases"
                    "populationFoldCases"
                    "cases"
                    "citationRoundtrips"
                    "passageAndRetrievalCases"
                    "rfc9180BaseVectors"
                    "roomEnvelopeCases"
                    "refusalCases"
                ] do
                match root.TryFind key with
                | Some(JArr items) ->
                    for item in items do
                        recordTags (objMap suiteFile item)
                | _ -> ()

            match root.TryFind "hmacAndRedactionCases" with
            | Some(JObj subs) ->
                for (_, subVal) in subs do
                    recordTags (objMap suiteFile subVal)
            | _ -> ()

        let missing = Set.difference requiredTags seenTags
        equal expect "missing required corpus tags" Set.empty missing

    case
        "corpus/policy-hashes.json: canonical fuaran-trust-sha256-v1 round-trip, viewer-level ordering, and fail-closed wire rejections"
    <| fun expect ->
        let root = objMap "policy-hashes.json" (readCorpusFile host "policy-hashes.json")
        let mutable hashesById: Map<string, TrustHash> = Map.empty

        for item in reqArr "policy-hashes" "validDocuments" root do
            let m = objMap "validDocument" item
            let cid = reqStr "validDocument" "id" m
            let rawJson = reqStr cid "json" m

            match TrustCodec.parseDocument rawJson with
            | Error err -> expect (sprintf "%s unexpectedly failed parse: %s" cid err) false
            | Ok doc ->
                match TrustCodec.renderCanonical doc, TrustCodec.contentHash doc with
                | Ok canonical, Ok hash1 ->
                    hashesById <- hashesById.Add(cid, hash1)
                    expect (cid + " hash prefix") (hash1.Value.StartsWith "fuaran-trust-sha256-v1:")
                    equal expect (cid + " TrustHash.tryParse roundtrip") (Ok hash1) (TrustHash.tryParse hash1.Value)

                    match optStr cid "expectedEquivalentJson" m with
                    | Some eqJson ->
                        equal expect (cid + " canonical JSON exact text") eqJson canonical

                        match TrustCodec.parseDocument eqJson |> Result.bind TrustCodec.contentHash with
                        | Ok hash2 -> equal expect (cid + " re-parsed canonical hash") hash1 hash2
                        | Error e -> expect (cid + " re-parse failed: " + e) false
                    | None -> ()

                    match optStr cid "mustDifferFromId" m with
                    | Some otherId ->
                        match hashesById.TryFind otherId with
                        | Some otherHash -> expect (cid + " differs from " + otherId) (hash1 <> otherHash)
                        | None -> expect (cid + " missing reference hash " + otherId) false
                    | None -> ()
                | Error e, _
                | _, Error e -> expect (cid + " render/hash failed: " + e) false

        for item in reqArr "policy-hashes" "invalidDocuments" root do
            let m = objMap "invalidDocument" item
            let cid = reqStr "invalidDocument" "id" m
            let rawJson = reqStr cid "json" m
            expect (cid + " must refuse fail-closed") (Result.isError (TrustCodec.parseDocument rawJson))

    case "corpus/disclosure-and-fold.json: viewer hierarchy, fail-closed unknown conditions, and population fold"
    <| fun expect ->
        let root =
            objMap "disclosure-and-fold.json" (readCorpusFile host "disclosure-and-fold.json")

        let policy =
            decodePolicyOrFail "disclosure-and-fold.policy" (reqField "root" "policy" root)

        for item in reqArr "disclosure-and-fold" "egressCases" root do
            let m = objMap "egressCase" item
            let cid = reqStr "egressCase" "id" m

            let ctx =
                EgressContext.create (reqStr cid "surface" m) (optStr cid "purpose" m) (optStr cid "viewerLevel" m)

            let cls = decodeClassificationOrFail cid (reqField cid "classification" m)
            let expected = decodeVerdictOrFail cid (reqField cid "expectedVerdict" m)
            let actual = DisclosureEgress.evaluate policy ctx cls
            equal expect cid expected actual

        for item in reqArr "disclosure-and-fold" "populationFoldCases" root do
            let m = objMap "foldCase" item
            let cid = reqStr "foldCase" "id" m

            let ctx =
                EgressContext.create (reqStr cid "surface" m) (optStr cid "purpose" m) (optStr cid "viewerLevel" m)

            let ranked =
                reqArr cid "items" m
                |> List.map (fun iv ->
                    let im = objMap cid iv

                    reqStr cid "id" im,
                    reqInt cid "value" im,
                    decodeClassificationOrFail cid (reqField cid "classification" im))

            let verdictMap =
                ranked
                |> List.map (fun (id, _, cls) -> id, DisclosureEgress.evaluate policy ctx cls)
                |> Map.ofList

            let verdictFor id =
                verdictMap.TryFind id
                |> Option.defaultValue (DisclosureVerdict.NotDisclosable "unknown-item")

            let folded = PopulationDisclosure.fold (fun (id, _, _) -> id) verdictFor ranked

            let actualDisclosable =
                folded.Disclosable |> List.map (fun (rank, (id, _, _)) -> rank, id)

            let expectedDisclosable =
                reqArr cid "expectedDisclosable" m
                |> List.map (fun ev ->
                    let em = objMap cid ev
                    reqInt cid "rank" em, reqStr cid "id" em)

            let expectedByPolicy =
                reqArr cid "expectedWithheldByPolicy" m
                |> List.map (fun wp ->
                    let wm = objMap cid wp
                    reqStr cid "policyRef" wm, reqInt cid "count" wm)

            equal expect (cid + " disclosable") expectedDisclosable actualDisclosable
            equal expect (cid + " withheldCount") (reqInt cid "expectedWithheldCount" m) folded.WithheldCount
            equal expect (cid + " withheldByPolicy") expectedByPolicy folded.WithheldByPolicy

            let rawStats: PopulationStats<int, string> = {
                Minimum = Some 10
                Maximum = Some 900
                Mean = Some 440
                Existence = "count=5"
            }

            let gatedStats = PopulationDisclosure.disclosedStats folded rawStats
            let expectMags = reqBool cid "expectedStatsMagnitudesPresent" m
            equal expect (cid + " stats magnitudes present") expectMags gatedStats.Minimum.IsSome
            equal expect (cid + " stats existence preserved") "count=5" gatedStats.Existence

    case
        "corpus/taint-and-budgets.json: multi-party conjunction, version-narrowing, AdHocDerived scratch taint, lineage honesty, and budgets"
    <| fun expect ->
        let root =
            objMap "taint-and-budgets.json" (readCorpusFile host "taint-and-budgets.json")

        let policy =
            decodePolicyOrFail "taint-and-budgets.policy" (reqField "root" "policy" root)

        for item in reqArr "taint-and-budgets" "cases" root do
            let m = objMap "taintCase" item
            let cid = reqStr "taintCase" "id" m

            let ctx =
                EgressContext.create (reqStr cid "surface" m) (optStr cid "purpose" m) (optStr cid "viewerLevel" m)

            let targetId = reqStr cid "targetId" m

            let budgets =
                objMap (cid + ".budgets") (reqField cid "budgets" m)
                |> Map.map (fun k v ->
                    match v with
                    | JInt n -> int64 n
                    | JFloat f -> int64 f
                    | other -> failwithf "%s.budgets.%s: unexpected %s" cid k (JVal.kindName other))

            let computedLineage =
                objMap (cid + ".computedLineage") (reqField cid "computedLineage" m)
                |> Map.map (fun _ lv ->
                    let lm = objMap cid lv
                    TaintLabel.create (strArr cid "policyRefs" lm) (reqBool cid "adHocDerived" lm))

            let graph =
                reqArr cid "nodes" m
                |> List.map (fun nv ->
                    let nm = objMap cid nv
                    let nid = reqStr cid "nodeId" nm

                    let op =
                        match optStr cid "operationId" nm with
                        | None -> None
                        | Some opId -> Some(opId, optStr cid "operationVersion" nm)

                    nid,
                    {
                        NodeId = nid
                        Classification = decodeClassificationOrFail cid (reqField cid "classification" nm)
                        Operation = op
                        UpstreamIds = strArr cid "upstreamIds" nm
                        IsAdHocScratch = reqBool cid "isAdHocScratch" nm
                    })
                |> Map.ofList

            let evalResult =
                TrustGate.evaluateNode policy ctx computedLineage graph budgets targetId

            let expectedVerdict = decodeVerdictOrFail cid (reqField cid "expectedVerdict" m)
            equal expect (cid + " verdict") expectedVerdict evalResult.Verdict

            match evalResult.Taint with
            | None -> expect (cid + " expected taint outcome") false
            | Some taint ->
                equal
                    expect
                    (cid + " adHocDerived")
                    (reqBool cid "expectedAdHocDerived" m)
                    taint.InheritedLabel.AdHocDerived

                let actualInferred =
                    taint.Findings
                    |> List.collect (fun f ->
                        match f with
                        | TrustFinding.LineageInferred ids -> ids)

                equal expect (cid + " inferredNodes") (strArr cid "expectedInferredNodes" m) actualInferred

            let actualBudget =
                evalResult.UpdatedBudgets.TryFind "daily-rollup" |> Option.defaultValue 0L

            equal expect (cid + " updatedBudget") (int64 (reqInt cid "expectedUpdatedBudget" m)) actualBudget

    case
        "corpus/retrieval-and-model-input.json: 7-kind CitationRef, TableWatermark, pre-normalisation retrieval, ModelInput, and HMAC redaction"
    <| fun expect ->
        let root =
            objMap "retrieval-and-model-input.json" (readCorpusFile host "retrieval-and-model-input.json")

        let policy = decodePolicyOrFail "retrieval.policy" (reqField "root" "policy" root)

        for item in reqArr "retrieval" "citationRoundtrips" root do
            let m = objMap "citationCase" item
            let cid = reqStr "citationCase" "id" m
            let wire = reqStr cid "wire" m
            let expectedValid = reqBool cid "expectedValid" m

            match CitationRef.tryParse wire with
            | Ok parsed ->
                equal expect (cid + " valid") expectedValid true
                equal expect (cid + " kind") (reqStr cid "expectedKind" m) (CitationRef.kind parsed)
                equal expect (cid + " canonical render") wire (CitationRef.render parsed)
            | Error _ -> equal expect (cid + " expected invalid") expectedValid false

        for item in reqArr "retrieval" "passageAndRetrievalCases" root do
            let m = objMap "retCase" item
            let cid = reqStr "retCase" "id" m

            let scope =
                match ResolvedScope.tryCreate (reqStr cid "scope" m) with
                | Ok s -> s
                | Error e -> failwith e

            let egress =
                EgressContext.create (reqStr cid "surface" m) (optStr cid "purpose" m) (optStr cid "viewerLevel" m)

            let topK = reqInt cid "topK" m
            let minFloor = Some(reqFloat cid "minNormalizedScore" m)

            let parseCit s =
                match CitationRef.tryParse s with
                | Ok c -> c
                | Error e -> failwith e

            let activeWatermarks =
                reqArr cid "activeWatermarks" m
                |> List.map (fun wv ->
                    let wm = objMap cid wv
                    (reqStr cid "tableId" wm, reqStr cid "runId" wm), reqStr cid "merkleRoot" wm)
                |> Map.ofList

            let citationWatermarks =
                reqArr cid "citationWatermarks" m
                |> List.map (fun wv ->
                    let wm = objMap cid wv
                    let cRef = parseCit (reqStr cid "citation" wm)

                    let cols =
                        reqArr cid "classifications" wm |> List.map (decodeClassificationOrFail cid)

                    cRef,
                    {
                        TableId = reqStr cid "tableId" wm
                        RunId = reqStr cid "runId" wm
                        MerkleRoot = reqStr cid "merkleRoot" wm
                        Classifications = cols
                    })
                |> Map.ofList

            let citationClassifications =
                reqArr cid "citationClassifications" m
                |> List.map (fun cv ->
                    let cm = objMap cid cv

                    parseCit (reqStr cid "citation" cm),
                    decodeClassificationOrFail cid (reqField cid "classification" cm))
                |> Map.ofList

            let transitiveEdges =
                reqArr cid "transitiveEdges" m
                |> List.map (fun ev ->
                    let em = objMap cid ev
                    parseCit (reqStr cid "from" em), (strArr cid "to" em |> List.map parseCit))
                |> Map.ofList

            let citationCtx: CitationContext = {
                CitationClassifications = citationClassifications
                CitationWatermarks = citationWatermarks
                ActiveWatermarks = activeWatermarks
                VerifiedSessions = Map.empty
                TransitiveEdges = transitiveEdges
            }

            let parseCandidate (cv: JVal) =
                let cm = objMap cid cv

                let framing =
                    match reqStr cid "framing" cm with
                    | "untrustedDocument" -> PassageFraming.UntrustedDocument
                    | "hostAuthored" -> PassageFraming.HostAuthored
                    | other -> failwithf "unknown framing %s" other

                let candidate: PassageCandidate = {
                    PassageId = reqStr cid "passageId" cm
                    Scope = reqStr cid "scope" cm
                    Text = reqStr cid "text" cm
                    Source = None
                    Framing = framing
                    Classification = decodeClassificationOrFail cid (reqField cid "classification" cm)
                    Citations = strArr cid "citations" cm |> List.map parseCit
                }

                candidate, reqFloat cid "rawScore" cm, ()

            let fullPool = reqArr cid "candidates" m |> List.map parseCandidate

            let selectedFull =
                RetrievalAdmission.evaluateAndSelect policy egress citationCtx scope topK minFloor fullPool

            // Noninterference check: stripping every refused candidate from the raw pool produces identical ids and normalized scores!
            let admittedOnlyPool =
                fullPool
                |> List.filter (fun (cand, _, _) ->
                    match PassageAdmission.evaluate policy egress citationCtx scope cand with
                    | PassageVerdict.Admitted _ -> true
                    | PassageVerdict.Refused _ -> false)

            let selectedClean =
                RetrievalAdmission.evaluateAndSelect policy egress citationCtx scope topK minFloor admittedOnlyPool

            equal expect (cid + " noninterference against inadmissible candidates") selectedClean selectedFull

            let expectedSelected =
                reqArr cid "expectedSelected" m
                |> List.map (fun sv ->
                    let sm = objMap cid sv
                    reqStr cid "id" sm, reqFloat cid "normalizedScore" sm, reqStr cid "expectedFramedContains" sm)

            equal expect (cid + " selected count") expectedSelected.Length selectedFull.Length

            for ((expId, expScore, expSub), actual) in List.zip expectedSelected selectedFull do
                equal expect (cid + " selected id") expId actual.Id
                expect (cid + " normalized score matches") (abs (actual.NormalizedScore - expScore) < 1e-12)
                expect (cid + " framed text neutralised/contains") (actual.Passage.FramedText.Contains expSub)

            // Feed selected passages and a disclosed item into ModelInput -> Fuaran.AI.CallRequest
            let itemOk =
                DisclosedItem.create scope "item-rev-q4" "table" "Q4 revenue summary" None DisclosureVerdict.Disclosable [
                    CitationRef.View "rev-clean"
                ] [ { PolicyId = "exec-only"; Count = 1 } ]

            let itemDenied =
                DisclosedItem.create
                    scope
                    "item-exec"
                    "metric"
                    "Secret bonus"
                    None
                    (DisclosureVerdict.NotDisclosable "exec-only") [] []

            let seedInput =
                ModelInput.empty scope
                |> ModelInput.addSystemBlock (ContentBlock.Text "Base system role")
                |> ModelInput.addMessage (Message.userText "Summarise Q4")

            expect (cid + " refuses denied item") (Result.isError (ModelInput.tryAddItem itemDenied seedInput))

            let builtInput =
                match ModelInput.tryAddItem itemOk seedInput with
                | Error e -> failwith e
                | Ok withItem ->
                    selectedFull
                    |> List.fold
                        (fun acc sel ->
                            match ModelInput.tryAddPassage (PassageVerdict.Admitted sel.Passage) acc with
                            | Ok next -> next
                            | Error e -> failwith e)
                        withItem

            let callReq = ModelInput.toCallRequest builtInput
            equal expect (cid + " CallRequest system block count") 5 callReq.System.Length

            equal
                expect
                (cid + " first block is untrusted framing instruction")
                (ContentBlock.Text PassageFraming.Instruction)
                callReq.System.Head

        let hmacCases =
            objMap "hmacAndRedactionCases" (reqField "root" "hmacAndRedactionCases" root)

        let rfc = objMap "rfc4231Case2" (reqField "hmac" "rfc4231Case2" hmacCases)

        match Hash.tryUtf8Bytes (reqStr "rfc" "keyUtf8" rfc), Hash.tryUtf8Bytes (reqStr "rfc" "dataUtf8" rfc) with
        | Ok kBytes, Ok dBytes ->
            equal
                expect
                "RFC 4231 Test Case 2 HMAC-SHA256"
                (reqStr "rfc" "expectedHex" rfc)
                (SessionLogRedaction.hmacSha256Hex kBytes dBytes)
        | _ -> expect "UTF-8 encode of RFC 4231 strings" false

        let logCase =
            objMap "sessionLogFields" (reqField "hmac" "sessionLogFields" hmacCases)

        let logCtx =
            EgressContext.create
                (reqStr "log" "surface" logCase)
                (optStr "log" "purpose" logCase)
                (optStr "log" "viewerLevel" logCase)

        let key =
            match CommitmentKey.tryOfUtf8Salt (reqStr "log" "saltUtf8" logCase) with
            | Ok k -> k
            | Error e -> failwith e

        for fv in reqArr "log" "fields" logCase do
            let fm = objMap "field" fv
            let fid = reqStr "field" "fieldId" fm
            let cls = decodeClassificationOrFail fid (reqField fid "classification" fm)
            let rawVal = reqStr "field" "rawValue" fm
            let expectRedacted = reqBool "field" "expectRedacted" fm

            match SessionLogRedaction.redactField policy logCtx key fid cls rawVal with
            | Error e -> expect (fid + " redaction failed: " + e) false
            | Ok(LogFieldOutcome.Disclosed v) ->
                equal expect (fid + " expected disclosed") false expectRedacted
                equal expect (fid + " disclosed value") rawVal v
            | Ok(LogFieldOutcome.Redacted red) ->
                equal expect (fid + " expected redacted") true expectRedacted
                equal expect (fid + " redacted policyRef") (reqStr "field" "expectedPolicyRef" fm) red.PolicyRef
                expect (fid + " uses keyed hmac scheme") (red.Commitment.StartsWith "fuaran-trust-hmac-sha256-v1:")
                expect (fid + " never leaks rawValue") (not (red.Commitment.Contains rawVal))

    case
        "corpus/room/hpke-and-aad.json: RFC 9180 DHKEM(P-256) Base-mode KATs, cross-host RoomEnvelope seal/open, and fail-closed AAD/authority refusals"
    <| fun expect ->
        let hexAlphabet = "0123456789abcdef"

        let nibble (c: char) : int =
            if c >= '0' && c <= '9' then int c - int '0'
            elif c >= 'a' && c <= 'f' then 10 + (int c - int 'a')
            else failwithf "invalid hex char '%c'" c

        let fromHex (hex: string) : byte[] =
            Array.init (hex.Length / 2) (fun i -> byte ((nibble hex.[i * 2] <<< 4) ||| nibble hex.[i * 2 + 1]))

        let toHex (bytes: byte[]) : string =
            String(
                [|
                    for b in bytes do
                        yield hexAlphabet.[int b >>> 4]
                        yield hexAlphabet.[int b &&& 0x0F]
                |]
            )

        let toUtf8 (s: string) : byte[] =
            match Hash.tryUtf8Bytes s with
            | Ok b -> b
            | Error _ -> failwith "invalid UTF-8 in corpus vector"

        let root =
            objMap "room/hpke-and-aad.json" (readCorpusFile host "room/hpke-and-aad.json")

        for item in reqArr "hpke-and-aad" "rfc9180BaseVectors" root do
            let m = objMap "rfc9180BaseVector" item
            let cid = reqStr "vector" "id" m
            let ikmE = fromHex (reqStr cid "ikmEHex" m)
            let ikmR = fromHex (reqStr cid "ikmRHex" m)

            match Hpke.deriveKeyPair ikmE, Hpke.deriveKeyPair ikmR with
            | Ok kpE, Ok kpR ->
                equal expect (cid + " derived skE") (reqStr cid "expectedSkEHex" m) (toHex kpE.PrivateKey)
                equal expect (cid + " derived pkE") (reqStr cid "expectedPkEHex" m) (toHex kpE.PublicKey)
                equal expect (cid + " derived skR") (reqStr cid "expectedSkRHex" m) (toHex kpR.PrivateKey)
                equal expect (cid + " derived pkR") (reqStr cid "expectedPkRHex" m) (toHex kpR.PublicKey)

                match Hpke.encapWithEphemeral kpE kpR.PublicKey, Hpke.decap kpE.PublicKey kpR.PrivateKey with
                | Ok(ssEncap, enc), Ok ssDecap ->
                    equal expect (cid + " sharedSecret") (reqStr cid "expectedSharedSecretHex" m) (toHex ssEncap)
                    equal expect (cid + " decap sharedSecret matches") (toHex ssEncap) (toHex ssDecap)
                    equal expect (cid + " enc") (reqStr cid "expectedEncHex" m) (toHex enc)
                | e1, e2 -> expect (sprintf "%s encap/decap failed: %A / %A" cid e1 e2) false

                let infoBytes = toUtf8 (reqStr cid "infoUtf8" m)
                let aadBytes = toUtf8 (reqStr cid "aadUtf8" m)
                let ptBytes = toUtf8 (reqStr cid "plaintextUtf8" m)

                match Hpke.sealBaseDeterministic kpE kpR.PublicKey infoBytes aadBytes ptBytes with
                | Error err -> expect (cid + " sealBaseDeterministic failed: " + RoomError.describe err) false
                | Ok(enc, ct) ->
                    equal expect (cid + " KAT encHex") (reqStr cid "expectedEncHex" m) (toHex enc)
                    equal expect (cid + " KAT ciphertextHex") (reqStr cid "expectedCiphertextHex" m) (toHex ct)

                    match Hpke.openBase enc kpR.PrivateKey infoBytes aadBytes ct with
                    | Error err -> expect (cid + " openBase failed: " + RoomError.describe err) false
                    | Ok opened -> equal expect (cid + " decrypted bytes match") (toHex ptBytes) (toHex opened)
            | e1, e2 -> expect (sprintf "%s deriveKeyPair failed: %A / %A" cid e1 e2) false

        for item in reqArr "hpke-and-aad" "roomEnvelopeCases" root do
            let m = objMap "roomEnvelopeCase" item
            let cid = reqStr "roomCase" "id" m
            let authPk = fromHex (reqStr cid "authorityPublicKeyHex" m)
            let wrongAuthPk = fromHex (reqStr cid "wrongAuthorityPublicKeyHex" m)
            let roomSk = fromHex (reqStr cid "roomPrivateKeyHex" m)

            let kpE: HpkeKeyPair = {
                PrivateKey = fromHex (reqStr cid "ephemeralPrivateKeyHex" m)
                PublicKey = fromHex (reqStr cid "ephemeralPublicKeyHex" m)
            }

            let gridSpec =
                match RoomCodec.parseGridSpec (reqStr cid "releaseGridSpecJson" m) with
                | Ok g -> g
                | Error e -> failwith (RoomError.describe e)

            let gridDigest =
                match RoomCodec.gridContentHash gridSpec with
                | Ok d -> d
                | Error e -> failwith (RoomError.describe e)

            equal
                expect
                (cid + " ReleaseGridSpec contentHash")
                (reqStr cid "expectedReleaseGridDigest" m)
                gridDigest.Value

            let binding =
                match RoomCodec.parseKeyBinding (reqStr cid "keyBindingJson" m) with
                | Ok b -> b
                | Error e -> failwith (RoomError.describe e)

            let expectedEnvJson = reqStr cid "expectedEnvelopeJson" m

            let pinnedEnv =
                match RoomCodec.parseEnvelope expectedEnvJson with
                | Ok env -> env
                | Error e -> failwith (RoomError.describe e)

            let payloadUtf8 = reqStr cid "payloadUtf8" m
            let payloadBytes = toUtf8 payloadUtf8

            match RoomSealer.sealDeterministic kpE authPk binding pinnedEnv.Aad payloadBytes with
            | Error e -> expect (cid + " deterministic seal failed: " + RoomError.describe e) false
            | Ok builtEnv ->
                match RoomCodec.renderCanonicalEnvelope builtEnv with
                | Error e -> expect (cid + " render envelope failed: " + RoomError.describe e) false
                | Ok rendered -> equal expect (cid + " cross-host canonical envelope JSON") expectedEnvJson rendered

            match RoomSealer.openEnvelopeUtf8 authPk binding roomSk pinnedEnv.Aad pinnedEnv with
            | Error e -> expect (cid + " open pinned envelope failed: " + RoomError.describe e) false
            | Ok openedText -> equal expect (cid + " opened pinned payload") payloadUtf8 openedText

            // Randomized seal/open round-trip on the active host (.NET or Fable/Node)
            match RoomSealer.sealForGrid authPk binding gridSpec pinnedEnv.Aad payloadBytes with
            | Error e -> expect (cid + " randomized sealForGrid failed: " + RoomError.describe e) false
            | Ok freshEnv ->
                match RoomSealer.openEnvelopeUtf8 authPk binding roomSk pinnedEnv.Aad freshEnv with
                | Error e -> expect (cid + " open fresh envelope failed: " + RoomError.describe e) false
                | Ok openedFresh -> equal expect (cid + " randomized round-trip payload") payloadUtf8 openedFresh

            let tamperedDigest =
                match RoomHash.tryParse (reqStr cid "tamperedDigest" m) with
                | Ok h -> h
                | Error e -> failwith e

            for refItem in reqArr "hpke-and-aad" "refusalCases" root do
                let rm = objMap "refusalCase" refItem
                let rid = reqStr "refusal" "id" rm
                let mutation = reqStr rid "mutation" rm
                let expectedKind = reqStr rid "expectedErrorKind" rm

                let outcome =
                    match mutation with
                    | "wrongAuthorityKey" ->
                        RoomSealer.seal wrongAuthPk binding pinnedEnv.Aad payloadBytes
                        |> Result.map ignore
                    | "mismatchCompositionDigest" ->
                        let badAad = {
                            pinnedEnv.Aad with
                                RoomCompositionDigest = tamperedDigest
                        }

                        RoomSealer.seal authPk binding badAad payloadBytes |> Result.map ignore
                    | "mismatchReleaseGridDigest" ->
                        let badAad = {
                            pinnedEnv.Aad with
                                ReleaseGridDigest = tamperedDigest
                        }

                        RoomSealer.seal authPk binding badAad payloadBytes |> Result.map ignore
                    | "mismatchCohortSchemaDigest" ->
                        let badAad = {
                            pinnedEnv.Aad with
                                CohortSchemaDigest = tamperedDigest
                        }

                        RoomSealer.seal authPk binding badAad payloadBytes |> Result.map ignore
                    | "epochOutOfWindow" ->
                        let badAad = {
                            pinnedEnv.Aad with
                                Epoch = binding.MaxEpoch + 1L
                        }

                        RoomSealer.seal authPk binding badAad payloadBytes |> Result.map ignore
                    | "tamperAadOnOpen" ->
                        // Mutate envelope AAD epoch within [minEpoch, maxEpoch] and present matching expectedAad so binding check passes and AEAD tag rejects
                        let shiftedAad = {
                            pinnedEnv.Aad with
                                Epoch = pinnedEnv.Aad.Epoch + 1L
                        }

                        let tamperedEnv = { pinnedEnv with Aad = shiftedAad }

                        RoomSealer.openEnvelope authPk binding roomSk shiftedAad tamperedEnv
                        |> Result.map ignore
                    | "tamperCiphertextTag" ->
                        let hex = pinnedEnv.CiphertextHex
                        let lastChar = if hex.[hex.Length - 1] = '0' then "1" else "0"
                        let flippedHex = hex.Substring(0, hex.Length - 1) + lastChar

                        let tamperedEnv = {
                            pinnedEnv with
                                CiphertextHex = flippedHex
                        }

                        RoomSealer.openEnvelope authPk binding roomSk pinnedEnv.Aad tamperedEnv
                        |> Result.map ignore
                    | other -> failwithf "unknown refusal mutation '%s'" other

                let actualKind =
                    match outcome with
                    | Ok() -> "Ok"
                    | Error(RoomError.InvalidFormat _) -> "InvalidFormat"
                    | Error(RoomError.InvalidKey _) -> "InvalidKey"
                    | Error(RoomError.AuthoritySignatureInvalid _) -> "AuthoritySignatureInvalid"
                    | Error(RoomError.DigestMismatch _) -> "DigestMismatch"
                    | Error(RoomError.EpochOutOfRange _) -> "EpochOutOfRange"
                    | Error(RoomError.CryptoFailure _) -> "CryptoFailure"
                    | Error(RoomError.DecryptionFailed _) -> "DecryptionFailed"
                    | Error(RoomError.InvalidReleaseGrid _) -> "InvalidReleaseGrid"

                equal expect (rid + " error kind") expectedKind actualKind

    case
        "corpus/room/release-grid-attacks.json: k-threshold, multi-row entity inflation, exact-integer (n, k)-dominance, 1D/2D margin rollups, and tracker differencing"
    <| fun expect ->
        let root =
            objMap "room/release-grid-attacks.json" (readCorpusFile host "room/release-grid-attacks.json")

        for item in reqArr "release-grid-attacks" "cases" root do
            let m = objMap "gridCase" item
            let cid = reqStr "gridCase" "id" m

            let spec =
                match RoomCodec.decodeGridSpec (reqField cid "spec" m) with
                | Ok s -> s
                | Error e -> failwith (cid + ": " + RoomError.describe e)

            let dataset: CellDataset list =
                reqArr cid "dataset" m
                |> List.map (fun dv ->
                    let dm = objMap cid dv

                    let contribs =
                        reqArr cid "contributions" dm
                        |> List.map (fun cv ->
                            let cm = objMap cid cv

                            {
                                RespondentId = reqStr cid "respondentId" cm
                                Magnitude = int64 (reqInt cid "magnitude" cm)
                            })

                    {
                        CellId = reqStr cid "cellId" dm
                        Contributions = contribs
                    })

            let expectedCells: EvaluatedCell list =
                reqArr cid "expectedCells" m
                |> List.map (fun ev ->
                    let em = objMap cid ev
                    let cellId = reqStr cid "cellId" em

                    match reqStr cid "status" em with
                    | "withheld" -> {
                        CellId = cellId
                        Outcome = CellOutcome.Withheld
                      }
                    | "released" -> {
                        CellId = cellId
                        Outcome =
                            CellOutcome.Released {
                                DistinctCount = reqInt cid "distinctCount" em
                                TotalMagnitude = int64 (reqInt cid "totalMagnitude" em)
                            }
                      }
                    | other -> failwithf "%s: unknown expected status '%s'" cid other)

            match ReleaseGrid.evaluate spec dataset with
            | Error err -> expect (cid + " unexpectedly refused: " + RoomError.describe err) false
            | Ok evaluation -> equal expect (cid + " evaluated cells") expectedCells evaluation.Cells
]
