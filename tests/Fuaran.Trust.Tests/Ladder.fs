// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

/// Test family `Proofs.Ladder`: verifies that `proofs.json` at the repository root agrees with this tree across all
/// five formal models (`DisclosureFold.fst`, `TaintFlow.fst`, `RetrievalAlgebra.fst`, `ModelInput.fst`,
/// `ReleaseGridNoninterference.fst`), enforces `host-premise -> probe` and literal host-token matching, and includes
/// twelve go-red mutation cases proving every structural check fails when violated. .NET only.
module Fuaran.Trust.Tests.Ladder

open System
open System.IO
open System.Text.Json
open System.Text.RegularExpressions
open Fuaran.Trust.Tests.Check

let private repoRoot () : string =
    match DotNetHost.rootDir.Value with
    | Ok dir -> dir.FullName
    | Error why -> failwith why

let private levels = set [ "proved"; "tested"; "assumed"; "policy" ]

let private classes =
    set [
        "domain-obligation"
        "model-bridge"
        "premise"
        "host-premise"
        "witness-obligation"
    ]

let private textOf (e: JsonElement) : string =
    if e.ValueKind = JsonValueKind.String then
        e.GetString() |> Option.ofObj |> Option.defaultValue ""
    else
        ""

let private str (e: JsonElement) (name: string) : string option =
    match e.TryGetProperty name with
    | true, v when v.ValueKind = JsonValueKind.String -> Some(textOf v)
    | _ -> None

let private hasProp (e: JsonElement) (name: string) : bool =
    let mutable v = Unchecked.defaultof<JsonElement>
    e.TryGetProperty(name, &v)

let private strings (e: JsonElement) (name: string) : string list =
    match e.TryGetProperty name with
    | true, v when v.ValueKind = JsonValueKind.Array -> [ for x in v.EnumerateArray() -> textOf x ]
    | _ -> []

let private agreesName = "Proofs.Ladder: proofs.json agrees with this tree"

let private goRedTheorem =
    "Proofs.Ladder go-red: a theorem that is not declared is refused"

let private goRedLemma = "Proofs.Ladder go-red: a lemma no row names is refused"

let private goRedLevel =
    "Proofs.Ladder go-red: a level outside the closed set is refused"

let private goRedCase =
    "Proofs.Ladder go-red: a case the family does not hold is refused"

let private goRedFamily =
    "Proofs.Ladder go-red: a family this tree does not hold is refused"

let private goRedModel = "Proofs.Ladder go-red: a model off the roster is refused"

let private goRedClass =
    "Proofs.Ladder go-red: an assumption with no class is refused"

let private goRedHostPremiseProbe =
    "Proofs.Ladder go-red: a host-premise without a probe is refused"

let private goRedNonHostProbe =
    "Proofs.Ladder go-red: a probe on a non-host-premise row is refused"

let private goRedHostPremiseDischargedBy =
    "Proofs.Ladder go-red: a host-premise naming dischargedBy is refused"

let private goRedDocument =
    "Proofs.Ladder go-red: a document that does not exist is refused"

let private goRedBoundary = "Proofs.Ladder go-red: an empty boundary is refused"

let private goRedNames: string list = [
    goRedTheorem
    goRedLemma
    goRedLevel
    goRedCase
    goRedFamily
    goRedModel
    goRedClass
    goRedHostPremiseProbe
    goRedNonHostProbe
    goRedHostPremiseDischargedBy
    goRedDocument
    goRedBoundary
]

let private casesOf (family: string) : string list option =
    match family with
    | "Proofs.Oracle" -> Some TrustDifferential.caseNames
    | "Proofs.Ladder" -> Some(agreesName :: goRedNames)
    | _ -> None

let private lemmasOf (modelText: string) : string list = [
    for m in Regex.Matches(modelText, @"(?ms)^(?:let (?:rec )?|and )(\w+)\b[^=]*?:\s*Lemma\b") -> m.Groups.[1].Value
]

/// Check `ladderText` against the repository tree at `root`, returning any failure messages.
let check (root: string) (ladderText: string) : string list =
    let failures = ResizeArray<string>()
    let fail (s: string) = failures.Add s

    let exists (relative: string) =
        File.Exists(Path.Combine(root, relative.Replace('/', Path.DirectorySeparatorChar)))

    let roster =
        use doc =
            JsonDocument.Parse(File.ReadAllText(Path.Combine(root, "proofs", "modules.json")))

        [
            for m in doc.RootElement.GetProperty("modules").EnumerateArray() ->
                textOf (m.GetProperty "module"), textOf (m.GetProperty "kind")
        ]

    use doc = JsonDocument.Parse ladderText
    let ladder = doc.RootElement

    if str ladder "kind" <> Some "proofs" then
        fail "the ladder's kind is not \"proofs\""

    if (str ladder "subject" |> Option.defaultValue "") = "" then
        fail "the ladder names no subject"

    let claims =
        match ladder.TryGetProperty "claims" with
        | true, c when c.ValueKind = JsonValueKind.Array -> [ for x in c.EnumerateArray() -> x ]
        | _ ->
            fail "the ladder has no claims array"
            []

    for duplicate in
        claims
        |> List.choose (fun c -> str c "id")
        |> List.countBy id
        |> List.filter (fun (_, n) -> n > 1)
        |> List.map fst do
        fail (sprintf "row id %s is not unique" duplicate)

    let named = ResizeArray<string * string>()
    let usedProbes = ResizeArray<string * string>()

    for c in claims do
        let id = str c "id" |> Option.defaultValue "<no id>"
        let level = str c "level" |> Option.defaultValue ""

        if not (levels.Contains level) then
            fail (sprintf "%s: level %A is not one of proved | tested | assumed | policy" id level)

        for fieldName in [ "statement"; "boundary" ] do
            if (str c fieldName |> Option.defaultValue "").Trim() = "" then
                fail (sprintf "%s: %s is empty" id fieldName)

        if level <> "assumed" && hasProp c "probe" then
            fail (sprintf "%s: probe is carried only by a host-premise assumed row" id)

        match c.TryGetProperty "evidence" with
        | false, _ -> fail (sprintf "%s: no evidence" id)
        | true, ev ->
            match level with
            | "proved" ->
                let model = str ev "model" |> Option.defaultValue ""

                if not (model.StartsWith "proofs/" && model.EndsWith ".fst" && exists model) then
                    fail (sprintf "%s: model %A is not a model under proofs/" id model)
                else
                    let moduleName = model.Substring(7, model.Length - 11)

                    if not (roster |> List.exists (fun (m, _) -> m = moduleName)) then
                        fail (sprintf "%s: model %s is not on the roster (proofs/modules.json)" id moduleName)

                    let text =
                        File.ReadAllText(Path.Combine(root, model.Replace('/', Path.DirectorySeparatorChar)))

                    for name in (str ev "theorem" |> Option.toList) @ strings ev "supporting" do
                        named.Add(moduleName, name)

                        if
                            not (Regex.IsMatch(text, sprintf "(?m)^(let rec |let |and |val )%s\\b" (Regex.Escape name)))
                        then
                            fail (sprintf "%s: %s is not a top-level declaration of %s" id name model)

                    if str ev "theorem" = None then
                        fail (sprintf "%s: a proved row names no theorem" id)

                match str ev "prover" with
                | Some prover when not (exists prover) -> fail (sprintf "%s: prover %A does not exist" id prover)
                | _ -> ()
            | "tested" ->
                let family = str ev "family" |> Option.defaultValue ""
                let rowCases = strings ev "cases"

                match casesOf family with
                | None -> fail (sprintf "%s: family %A is not one this tree holds" id family)
                | Some known ->
                    if rowCases.IsEmpty then
                        fail (sprintf "%s: a tested row names no cases" id)

                    for rowCase in rowCases do
                        if not (List.contains rowCase known) then
                            fail (sprintf "%s: case %A is not in family %s" id rowCase family)

                for fieldName in [ "host"; "model"; "artifact" ] do
                    match str ev fieldName with
                    | Some path when not (exists path) -> fail (sprintf "%s: %s %A does not exist" id fieldName path)
                    | _ -> ()

                match str ev "host" with
                | Some host when exists host ->
                    let hostText =
                        File.ReadAllText(Path.Combine(root, host.Replace('/', Path.DirectorySeparatorChar)))

                    for token in family :: rowCases do
                        if not (hostText.Contains token) then
                            fail (sprintf "%s: host %s does not literally contain %A" id host token)
                | _ -> ()
            | "assumed" ->
                if (str ev "assumption" |> Option.defaultValue "").Trim() = "" then
                    fail (sprintf "%s: an assumed row states no assumption" id)

                let cls = str c "class" |> Option.defaultValue ""

                if not (classes.Contains cls) then
                    fail (sprintf "%s: an assumed row's class is not one of the closed set" id)

                if (str c "closes" |> Option.defaultValue "").Trim() = "" then
                    fail (sprintf "%s: an assumed row does not say what closes it" id)

                if cls = "host-premise" then
                    match str c "probe" with
                    | Some p when p.Trim() <> "" ->
                        let trimmed = p.Trim()
                        usedProbes.Add(trimmed, id)

                        if trimmed.Contains "/" && not (exists trimmed) then
                            fail (sprintf "%s: host-premise probe %A does not exist" id trimmed)
                    | _ -> fail (sprintf "%s: a host-premise row requires a non-empty probe" id)

                    if hasProp c "dischargedBy" then
                        fail (sprintf "%s: a host-premise row must not carry dischargedBy" id)
                elif hasProp c "probe" then
                    fail (sprintf "%s: probe is carried only by a host-premise row" id)
            | "policy" ->
                match str ev "document" with
                | Some d when exists d -> ()
                | d -> fail (sprintf "%s: document %A does not exist" id d)
            | _ -> ()

    for probeName, rows in usedProbes |> Seq.groupBy fst do
        let ids = rows |> Seq.map snd |> List.ofSeq

        if ids.Length > 1 then
            fail (sprintf "probe %A is named by multiple rows (%s)" probeName (String.concat ", " ids))

    for m, kind in roster do
        if kind = "extracted" || kind = "proofOnly" then
            let mine =
                named |> Seq.filter (fun (model, _) -> model = m) |> Seq.map snd |> Set.ofSeq

            if mine.IsEmpty then
                fail (sprintf "model %s is on the roster and has no proved row" m)

            for lemma in lemmasOf (File.ReadAllText(Path.Combine(root, "proofs", m + ".fst"))) do
                if not (mine.Contains lemma) then
                    fail (sprintf "lemma %s of model %s is named by no proved row" lemma m)

    List.ofSeq failures

let private ladderText =
    lazy (File.ReadAllText(Path.Combine(repoRoot (), "proofs.json")))

let private goesRed (caseName: string) (mutate: string -> string) =
    case caseName (fun expect ->
        let mutated = mutate ladderText.Value
        expect "the mutation took" (mutated <> ladderText.Value)
        expect "the checker refuses it" (not (check (repoRoot ()) mutated).IsEmpty))

let cases: Case list = [
    case agreesName (fun expect ->
        for failure in check (repoRoot ()) ladderText.Value do
            expect failure false)
    goesRed goRedTheorem (fun t ->
        t.Replace("\"theorem\": \"no_undisclosed_output\"", "\"theorem\": \"undeclared_disclosure_theorem\""))
    goesRed goRedLemma (fun t -> t.Replace("\"viewer_level_monotone\"", "\"evaluate_doc\""))
    goesRed goRedLevel (fun t -> t.Replace("\"level\": \"policy\"", "\"level\": \"guessed\""))
    goesRed goRedCase (fun t ->
        t.Replace(
            "the differential fails perturbed evaluators (lenient unknown policy, AdHocDerived cleared on routine, post-normalisation score leak, or cross-scope passage)",
            "a differential case nobody wrote"
        ))
    goesRed goRedFamily (fun t -> t.Replace("\"family\": \"Proofs.Oracle\"", "\"family\": \"Proofs.Missing\""))
    goesRed goRedModel (fun t ->
        t.Replace("\"model\": \"proofs/DisclosureFold.fst\"", "\"model\": \"proofs/check.ps1\""))
    goesRed goRedClass (fun t -> t.Replace("\"class\": \"premise\"", "\"class\": \"hope\""))
    goesRed goRedHostPremiseProbe (fun t -> t.Replace("      \"probe\": \"corpus/room/hpke-and-aad.json\",\n", ""))
    goesRed goRedNonHostProbe (fun t ->
        t.Replace("\"class\": \"premise\",", "\"class\": \"premise\",\n      \"probe\": \"unexpected-probe\","))
    goesRed goRedHostPremiseDischargedBy (fun t ->
        t.Replace(
            "\"probe\": \"corpus/room/hpke-and-aad.json\",",
            "\"probe\": \"corpus/room/hpke-and-aad.json\",\n      \"dischargedBy\": \"Conformance.roomLaws\","
        ))
    goesRed goRedDocument (fun t -> t.Replace("\"document\": \"DECISIONS.md\"", "\"document\": \"DECIDED.md\""))
    goesRed goRedBoundary (fun t ->
        Regex.Replace(t, "\"boundary\": \"[^\"]+\"", "\"boundary\": \"\"", RegexOptions.None, TimeSpan.FromSeconds 5.0))
]
