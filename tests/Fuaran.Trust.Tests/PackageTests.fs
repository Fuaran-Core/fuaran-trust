// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

/// Package boundary, Fact-free dependency pin, Fable source distribution, corpus manifest completeness,
/// and closed-union/record public-surface assertions over `Fuaran.Trust` (.NET only).
module Fuaran.Trust.Tests.PackageTests

open System
open System.IO
open System.IO.Compression
open System.Text.Json
open System.Xml.Linq
open Microsoft.FSharp.Reflection
open Fuaran.Trust
open Fuaran.Trust.Room
open Fuaran.Trust.Tests.Check

let private root () : DirectoryInfo =
    match DotNetHost.rootDir.Value with
    | Ok dir -> dir
    | Error why -> failwith why

let private attribute (name: string) (element: XElement) : string =
    match element.Attribute(XName.Get name) with
    | null -> failwithf "<%s> has no '%s' attribute" element.Name.LocalName name
    | attr -> attr.Value

let private buildProperty (fileName: string) (propName: string) : string =
    let propsPath = Path.Combine((root ()).FullName, fileName)

    XDocument.Load(propsPath).Descendants(XName.Get propName)
    |> Seq.map _.Value.Trim()
    |> Seq.tryHead
    |> Option.defaultWith (fun () -> failwithf "%s declares no <%s>" fileName propName)

let private packageVersionPin (pkgId: string) : string =
    let propsPath = Path.Combine((root ()).FullName, "Directory.Packages.props")
    let coreVer = buildProperty "Directory.Packages.props" "FuaranCoreVersion"
    let fsharpVer = buildProperty "Directory.Build.props" "FSharpCoreVersion"

    XDocument.Load(propsPath).Descendants(XName.Get "PackageVersion")
    |> Seq.tryFind (fun el -> attribute "Include" el = pkgId)
    |> Option.map (fun el ->
        (attribute "Version" el).Replace("$(FuaranCoreVersion)", coreVer).Replace("$(FSharpCoreVersion)", fsharpVer))
    |> Option.defaultWith (fun () -> failwithf "Directory.Packages.props declares no PackageVersion for %s" pkgId)

let private version () : string =
    buildProperty "Directory.Build.props" "Version"

let private nupkg (id: string) : string =
    let path =
        Path.Combine((root ()).FullName, "artifacts", "pack", sprintf "%s.%s.nupkg" id (version ()))

    if not (File.Exists path) then
        failwithf "missing packed nupkg at %s (run pwsh ./run.ps1 so the pack stage runs first)" path

    path

let private nuspec (id: string) : XDocument =
    use zip = ZipFile.OpenRead(nupkg id)
    let entry = zip.Entries |> Seq.find (fun e -> e.FullName = sprintf "%s.nuspec" id)
    use stream = entry.Open()
    XDocument.Load stream

let private dependencies (id: string) : Set<string * string> =
    (nuspec id).Descendants()
    |> Seq.filter (fun e -> e.Name.LocalName = "dependency")
    |> Seq.map (fun e -> attribute "id" e, attribute "version" e)
    |> Set.ofSeq

let cases: Case list = [
    case
        "Fuaran.Trust depends solely on FSharp.Core, Fuaran.Core.Text, Fuaran.Core.Wire, Fuaran.Policy, and Fuaran.AI with zero Fuaran.Facts dependency"
    <| fun expect ->
        let actual = dependencies "Fuaran.Trust"

        let hasFacts =
            actual
            |> Seq.exists (fun (depId, _) -> depId.IndexOf("Facts", StringComparison.OrdinalIgnoreCase) >= 0)

        equal expect "zero Fuaran.Facts dependency in Fuaran.Trust.nuspec" false hasFacts

        let expected =
            set [
                "FSharp.Core", packageVersionPin "FSharp.Core"
                "Fuaran.Core.Text", packageVersionPin "Fuaran.Core.Text"
                "Fuaran.Core.Wire", packageVersionPin "Fuaran.Core.Wire"
                "Fuaran.Policy", packageVersionPin "Fuaran.Policy"
                "Fuaran.AI", packageVersionPin "Fuaran.AI"
            ]

        equal expect "Fuaran.Trust exact nuspec dependencies" expected actual

    case
        "Fuaran.Trust.Room depends solely on FSharp.Core, Fuaran.Core.Text, Fuaran.Core.Wire, and Fuaran.Trust with zero Fuaran.Facts dependency"
    <| fun expect ->
        let actual = dependencies "Fuaran.Trust.Room"

        let hasFacts =
            actual
            |> Seq.exists (fun (depId, _) -> depId.IndexOf("Facts", StringComparison.OrdinalIgnoreCase) >= 0)

        equal expect "zero Fuaran.Facts dependency in Fuaran.Trust.Room.nuspec" false hasFacts

        let expected =
            set [
                "FSharp.Core", packageVersionPin "FSharp.Core"
                "Fuaran.Core.Text", packageVersionPin "Fuaran.Core.Text"
                "Fuaran.Core.Wire", packageVersionPin "Fuaran.Core.Wire"
                "Fuaran.Trust", version ()
            ]

        equal expect "Fuaran.Trust.Room exact nuspec dependencies" expected actual

    case "Fuaran.Trust and Fuaran.Trust.Room ship lib/net10.0 assemblies, README.md, and every source file under fable/"
    <| fun expect ->
        for id in [ "Fuaran.Trust"; "Fuaran.Trust.Room" ] do
            use zip = ZipFile.OpenRead(nupkg id)
            let entries = zip.Entries |> Seq.map _.FullName |> Set.ofSeq

            expect (sprintf "ships lib/net10.0/%s.dll" id) (entries.Contains(sprintf "lib/net10.0/%s.dll" id))
            expect (sprintf "%s ships README.md" id) (entries.Contains "README.md")

            let fsproj = Path.Combine((root ()).FullName, "src", id, sprintf "%s.fsproj" id)

            let compiled =
                XDocument.Load(fsproj).Descendants(XName.Get "Compile")
                |> Seq.map (attribute "Include")
                |> List.ofSeq

            expect (sprintf "%s compiles F# sources" id) (not compiled.IsEmpty)

            for file in sprintf "%s.fsproj" id :: compiled do
                expect (sprintf "%s packs fable/%s" id file) (entries.Contains(sprintf "fable/%s" file))

    case
        "artifacts/pack holds solely Fuaran.Trust.<Version>.nupkg and Fuaran.Trust.Room.<Version>.nupkg, and every corpus/**/*.json file is registered in corpus/manifest.json"
    <| fun expect ->
        let packed =
            Directory.GetFiles(Path.Combine((root ()).FullName, "artifacts", "pack"), "*.nupkg")
            |> Array.map (fun p -> FileInfo(p).Name)
            |> Array.sort
            |> List.ofArray

        let expectedPackages =
            [
                sprintf "Fuaran.Trust.%s.nupkg" (version ())
                sprintf "Fuaran.Trust.Room.%s.nupkg" (version ())
            ]
            |> List.sort

        equal expect "packed nupkgs" expectedPackages packed

        let corpusDir = Path.Combine((root ()).FullName, "corpus")

        let onDiskSuites =
            Directory.GetFiles(corpusDir, "*.json", SearchOption.AllDirectories)
            |> Array.map (fun full -> Path.GetRelativePath(corpusDir, full).Replace('\\', '/'))
            |> Array.filter (fun name -> name <> "manifest.json")
            |> Array.sort
            |> List.ofArray

        use manifestDoc =
            JsonDocument.Parse(File.ReadAllText(Path.Combine(corpusDir, "manifest.json")))

        let registeredSuites =
            [
                for el in manifestDoc.RootElement.GetProperty("suites").EnumerateArray() -> el.GetString()
            ]
            |> List.sort

        equal expect "every corpus/**/*.json suite is registered in corpus/manifest.json" registeredSuites onDiskSuites

    case "closed unions and public records match the specification surface"
    <| fun expect ->
        let unionNames t =
            FSharpType.GetUnionCases(t) |> Array.map _.Name |> List.ofArray

        let recordFields t =
            FSharpType.GetRecordFields(t) |> Array.map _.Name |> List.ofArray

        equal expect "TrustMode closed cases" [ "Plain"; "TaintPropagating" ] (unionNames typeof<TrustMode>)

        equal
            expect
            "TrustClassification closed cases"
            [ "Surfaceable"; "Internal"; "Restricted" ]
            (unionNames typeof<TrustClassification>)

        equal
            expect
            "DisclosureVerdict closed cases"
            [ "Disclosable"; "NotDisclosable" ]
            (unionNames typeof<DisclosureVerdict>)

        equal
            expect
            "CitationRef closed seven cases"
            [ "Fact"; "Calc"; "Forecast"; "ModelledFact"; "View"; "Knowledge"; "Session" ]
            (unionNames typeof<CitationRef>)

        equal
            expect
            "PassageFraming closed cases"
            [ "UntrustedDocument"; "HostAuthored" ]
            (unionNames typeof<PassageFraming>)

        equal expect "PassageVerdict closed cases" [ "Admitted"; "Refused" ] (unionNames typeof<PassageVerdict>)

        equal expect "LogFieldOutcome closed cases" [ "Disclosed"; "Redacted" ] (unionNames typeof<LogFieldOutcome>)

        equal
            expect
            "TrustNode fields"
            [ "NodeId"; "Classification"; "Operation"; "UpstreamIds"; "IsAdHocScratch" ]
            (recordFields typeof<TrustNode>)

        equal
            expect
            "TableWatermark fields"
            [ "TableId"; "RunId"; "MerkleRoot"; "Classifications" ]
            (recordFields typeof<TableWatermark>)

        equal
            expect
            "RoomError closed cases"
            [
                "InvalidFormat"
                "InvalidKey"
                "AuthoritySignatureInvalid"
                "DigestMismatch"
                "EpochOutOfRange"
                "CryptoFailure"
                "DecryptionFailed"
                "InvalidReleaseGrid"
            ]
            (unionNames typeof<RoomError>)

        equal expect "CellOutcome closed cases" [ "Released"; "Withheld" ] (unionNames typeof<CellOutcome>)

        equal
            expect
            "RoomAad fields"
            [ "RoomCompositionDigest"; "ReleaseGridDigest"; "CohortSchemaDigest"; "Epoch" ]
            (recordFields typeof<RoomAad>)

        equal
            expect
            "RoomEnvelope fields"
            [
                "FormatVersion"
                "Suite"
                "KeyId"
                "Aad"
                "EncapsulatedKeyHex"
                "CiphertextHex"
            ]
            (recordFields typeof<RoomEnvelope>)

        equal
            expect
            "ReleaseGridSpec fields"
            [
                "FormatVersion"
                "GridId"
                "KMin"
                "DominanceN"
                "MaxShareNumerator"
                "ScaleDenominator"
                "CellIds"
                "Rollups"
            ]
            (recordFields typeof<ReleaseGridSpec>)
]
