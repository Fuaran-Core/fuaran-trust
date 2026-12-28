// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

namespace Fuaran.Trust

open System
open Fuaran.Core
open Fuaran.AI

/// Constructors for `DisclosedItem` bound to a `ResolvedScope`.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module DisclosedItem =

    /// Construct a `DisclosedItem` stamped with `scope.Value`.
    let create
        (scope: ResolvedScope)
        (itemId: string)
        (kind: string)
        (summary: string)
        (payload: JDoc option)
        (verdict: DisclosureVerdict)
        (citations: CitationRef list)
        (withheld: WithheldCount list)
        : DisclosedItem =
        {
            ItemId = if isNull itemId then "" else itemId
            Kind = if String.IsNullOrWhiteSpace kind then "item" else kind
            Summary = if isNull summary then "" else summary
            Payload = payload
            Verdict = verdict
            Scope = scope.Value
            Citations = citations
            Withheld = withheld
        }

/// Total, scope-bound `ModelInput` constructors and deterministic `Fuaran.AI.CallRequest` projection.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module ModelInput =

    /// Construct an empty `ModelInput` bound to `scope`.
    let empty (scope: ResolvedScope) : ModelInput = {
        TargetScope = scope
        AdmittedItems = []
        AdmittedPassages = []
        AdmittedToolResults = []
        AccumulatedTaint = TaintLabel.bottom
        BaseSystemBlocks = []
        ConversationMessages = []
        DeclaredTools = []
        CallOpts = CallOptions.empty
    }

    /// Monotonically join `taint` onto `input.Taint` (`TaintLabel.join`).
    let joinTaint (taint: TaintLabel) (input: ModelInput) : ModelInput = {
        input with
            AccumulatedTaint = TaintLabel.join input.AccumulatedTaint taint
    }

    /// Replace the base `Fuaran.AI.ContentBlock` system blocks on `input`.
    let withSystemBlocks (blocks: ContentBlock list) (input: ModelInput) : ModelInput = {
        input with
            BaseSystemBlocks = blocks
    }

    /// Append one `Fuaran.AI.ContentBlock` system block to `input`.
    let addSystemBlock (block: ContentBlock) (input: ModelInput) : ModelInput = {
        input with
            BaseSystemBlocks = input.BaseSystemBlocks @ [ block ]
    }

    /// Replace the conversation turn `Fuaran.AI.Message` list on `input`.
    let withMessages (messages: Message list) (input: ModelInput) : ModelInput = {
        input with
            ConversationMessages = messages
    }

    /// Append one `Fuaran.AI.Message` turn to `input`.
    let addMessage (message: Message) (input: ModelInput) : ModelInput = {
        input with
            ConversationMessages = input.ConversationMessages @ [ message ]
    }

    /// Replace the declared `Fuaran.AI.ToolDefinition` list on `input`.
    let withTools (tools: ToolDefinition list) (input: ModelInput) : ModelInput = { input with DeclaredTools = tools }

    /// Replace the `Fuaran.AI.CallOptions` on `input`.
    let withOptions (options: CallOptions) (input: ModelInput) : ModelInput = { input with CallOpts = options }

    /// Guarded item insertion: accepts solely affirmative `DisclosureVerdict.Disclosable` items with valid identifiers,
    /// valid citations, and `item.Scope = input.Scope.Value`.
    let tryAddItem (item: DisclosedItem) (input: ModelInput) : Result<ModelInput, string> =
        if not (TrustTextHelpers.isValidToken item.ItemId) then
            Error "DisclosedItem refused: itemId must be a non-empty valid UTF-8 string"
        elif
            TrustTextHelpers.hasIllFormedUtf16 item.Summary
            || TrustTextHelpers.hasIllFormedUtf16 item.Kind
        then
            Error(
                "DisclosedItem '"
                + item.ItemId
                + "' refused: summary or kind contains ill-formed UTF-16"
            )
        elif item.Scope <> input.TargetScope.Value then
            Error(
                "DisclosedItem '"
                + item.ItemId
                + "' refused: resolved for scope '"
                + item.Scope
                + "', expected '"
                + input.TargetScope.Value
                + "'"
            )
        elif item.Citations |> List.exists (CitationRef.validate >> Result.isError) then
            Error("DisclosedItem '" + item.ItemId + "' refused: contains an invalid CitationRef")
        else
            match item.Verdict with
            | DisclosureVerdict.NotDisclosable policyRef ->
                Error("DisclosedItem '" + item.ItemId + "' refused under policy '" + policyRef + "'")
            | DisclosureVerdict.Disclosable ->
                Ok {
                    input with
                        AdmittedItems = input.AdmittedItems @ [ item ]
                }

    /// Guarded passage insertion: accepts solely verified `PassageVerdict.Admitted` witnesses matching `input.Scope.Value`.
    let tryAddPassage (verdict: PassageVerdict) (input: ModelInput) : Result<ModelInput, string> =
        match verdict with
        | PassageVerdict.Refused(passageId, reason) -> Error("Passage '" + passageId + "' refused: " + reason)
        | PassageVerdict.Admitted passage ->
            if not (TrustTextHelpers.isValidToken passage.PassageId) then
                Error "Passage refused: passageId must be a non-empty valid UTF-8 string"
            elif passage.Scope <> input.TargetScope.Value then
                Error(
                    "Passage '"
                    + passage.PassageId
                    + "' refused: admitted for scope '"
                    + passage.Scope
                    + "', expected '"
                    + input.TargetScope.Value
                    + "'"
                )
            else
                Ok {
                    input with
                        AdmittedPassages = input.AdmittedPassages @ [ passage ]
                }

    let private itemToBlock (scopeId: string) (item: DisclosedItem) : ContentBlock =
        let provenance: BlockProvenance = {
            Kind = item.Kind
            Request = DObj [ "itemId", DStr item.ItemId; "scope", DStr scopeId ]
            FactIds = [ item.ItemId ]
            Withheld = item.Withheld
            Citations = item.Citations |> List.map CitationRef.render
            Attributes = [ "scope", scopeId ]
        }

        ContentBlock.GovernedBlock(item.Summary, item.Payload, provenance)

    let private passageToBlock (passage: AdmittedPassage) : ContentBlock =
        let header =
            match passage.Source with
            | Some src -> sprintf "[passage:%s source:%s]\n%s" passage.PassageId src passage.FramedText
            | None -> sprintf "[passage:%s]\n%s" passage.PassageId passage.FramedText

        ContentBlock.Text header

    /// Extract a deterministic UTF-8 text representation from `ToolResultContent` for framing and SHA-256 digesting.
    let extractToolResultText (content: ToolResultContent) : string =
        match content with
        | ToolResultContent.Text s -> if isNull s then "" else s
        | ToolResultContent.Json doc
        | ToolResultContent.Unknown doc ->
            match JDoc.tryWrite doc with
            | Ok text -> text
            | Error _ -> "{}"

    /// Compute the lowercase 64-hex SHA-256 digest of a UTF-8 valid string (`Fuaran.Core.Hash.trySha256Hex`).
    let tryContentSha256 (text: string) : Result<string, string> =
        if isNull text then
            Error "content string is null"
        else
            match Hash.trySha256Hex text with
            | Ok hex -> Ok hex
            | Error ill -> Error("content contains ill-formed UTF-16 at index " + string ill.Index)

    /// Neutralise any embedded `⟦` / `⟧` delimiter escapes in `rawText`, wrap in `PassageFraming.UntrustedDocument`,
    /// and return `(framedText, rawContentSha256, framedContentSha256)`.
    let frameUntrustedToolPayload (rawText: string) : Result<string * string * string, string> =
        if isNull rawText then
            Error "tool payload text is null"
        else
            let framed = PassageFraming.apply PassageFraming.UntrustedDocument rawText

            match tryContentSha256 rawText, tryContentSha256 framed with
            | Ok rawSha, Ok framedSha -> Ok(framed, rawSha, framedSha)
            | Error e, _ -> Error e
            | _, Error e -> Error e

    /// Evaluate an inbound tool-execution reply through `PassageAdmission.evaluate` under `PassageFraming.UntrustedDocument`,
    /// neutralising delimiter-escape attacks and binding its `TaintLabel` and SHA-256 digests into a `ToolResultVerdict`.
    let evaluateToolResult
        (doc: TrustPolicyDocument)
        (egress: EgressContext)
        (citations: CitationContext)
        (scope: ResolvedScope)
        (toolUseId: string)
        (toolName: string option)
        (rawOutput: string)
        (isError: bool)
        (source: string option)
        (classification: TrustClassification)
        (verifiedCitations: CitationRef list)
        (explicitTaint: TaintLabel)
        (isAdHocUntrusted: bool)
        : ToolResultVerdict =
        let uid = if isNull toolUseId then "" else toolUseId

        if not (TrustTextHelpers.isValidToken uid) then
            ToolResultVerdict.Refused("", "toolUseId must be a non-empty valid UTF-8 string")
        elif toolName |> Option.exists (fun n -> not (TrustTextHelpers.isValidToken n)) then
            ToolResultVerdict.Refused(uid, "invalid-tool-name")
        else
            let candidate: PassageCandidate = {
                PassageId = "tool:" + uid
                Scope = scope.Value
                Text = rawOutput
                Source = source
                Framing = PassageFraming.UntrustedDocument
                Classification = classification
                Citations = verifiedCitations
            }

            match PassageAdmission.evaluate doc egress citations scope candidate with
            | PassageVerdict.Refused(_, reason) -> ToolResultVerdict.Refused(uid, reason)
            | PassageVerdict.Admitted admitted ->
                match tryContentSha256 admitted.Text, tryContentSha256 admitted.FramedText with
                | Error err, _
                | _, Error err -> ToolResultVerdict.Refused(uid, err)
                | Ok rawSha, Ok framedSha ->
                    let ownPolicyTaint =
                        match classification with
                        | TrustClassification.Restricted policyRef ->
                            match doc.Policies.TryFind policyRef with
                            | Some rule when rule.Mode = TrustMode.TaintPropagating -> TaintLabel.ofPolicyRef policyRef
                            | _ -> TaintLabel.bottom
                        | TrustClassification.Surfaceable
                        | TrustClassification.Internal -> TaintLabel.bottom

                    let adHocTaint =
                        if isAdHocUntrusted then
                            TaintLabel.adHoc
                        else
                            TaintLabel.bottom

                    let joinedTaint = TaintLabel.joinAll [ ownPolicyTaint; adHocTaint; explicitTaint ]

                    let resultRecord: AdmittedToolResult = {
                        UseId = uid
                        Name = toolName
                        RawOutput = admitted.Text
                        FramedOutput = admitted.FramedText
                        OutputSha256 = rawSha
                        FramedSha256 = framedSha
                        ErrorFlag = isError
                        FramingMode = admitted.Framing
                        ResolvedScopeId = admitted.Scope
                        SourceRef = admitted.Source
                        Label = joinedTaint
                        VerifiedCitations = admitted.Citations
                    }

                    let block =
                        ContentBlock.ToolResult(uid, toolName, ToolResultContent.Text admitted.FramedText, isError)

                    ToolResultVerdict.Admitted(resultRecord, block)

    /// Guarded `ToolResult` insertion: accepts solely verified `ToolResultVerdict.Admitted` witnesses matching `input.Scope.Value`,
    /// monotonically joining `result.Taint` into `input.Taint` and returning `(updatedInput, framedToolResultBlock)`.
    let tryAddToolResult (verdict: ToolResultVerdict) (input: ModelInput) : Result<ModelInput * ContentBlock, string> =
        match verdict with
        | ToolResultVerdict.Refused(toolUseId, reason) -> Error("ToolResult '" + toolUseId + "' refused: " + reason)
        | ToolResultVerdict.Admitted(result, framedBlock) ->
            if not (TrustTextHelpers.isValidToken result.ToolUseId) then
                Error "ToolResult refused: toolUseId must be a non-empty valid UTF-8 string"
            elif result.Scope <> input.TargetScope.Value then
                Error(
                    "ToolResult '"
                    + result.ToolUseId
                    + "' refused: admitted for scope '"
                    + result.Scope
                    + "', expected '"
                    + input.TargetScope.Value
                    + "'"
                )
            else
                let updated = {
                    input with
                        AdmittedToolResults = input.AdmittedToolResults @ [ result ]
                        AccumulatedTaint = TaintLabel.join input.AccumulatedTaint result.Taint
                }

                Ok(updated, framedBlock)

    /// Record both raw `ContentSha256` and `FramedContentSha256` of `result` in a digest-to-taint provenance map (`TaintLabel.join` on existing keys).
    let recordToolOutputDigests
        (result: AdmittedToolResult)
        (recordedDigests: Map<string, TaintLabel>)
        : Map<string, TaintLabel> =
        let upsert (sha: string) (taint: TaintLabel) (m: Map<string, TaintLabel>) =
            match m.TryFind sha with
            | Some prev -> m.Add(sha, TaintLabel.join prev taint)
            | None -> m.Add(sha, taint)

        recordedDigests
        |> upsert result.ContentSha256 result.Taint
        |> upsert result.FramedContentSha256 result.Taint

    let private extractFramedSegments (text: string) : string list =
        if isNull text then
            []
        else
            let results = ResizeArray<string>()
            let openLen = PassageFraming.OpenMarker.Length
            let closeLen = PassageFraming.CloseMarker.Length
            let mutable cursor = 0

            while cursor < text.Length do
                let startIdx =
                    text.IndexOf(PassageFraming.OpenMarker, cursor, StringComparison.Ordinal)

                if startIdx < 0 then
                    cursor <- text.Length
                else
                    let afterOpen = startIdx + openLen

                    let endIdx =
                        text.IndexOf(PassageFraming.CloseMarker, afterOpen, StringComparison.Ordinal)

                    if endIdx < 0 then
                        cursor <- text.Length
                    else
                        let fullSegment = text.Substring(startIdx, (endIdx + closeLen) - startIdx)
                        results.Add fullSegment
                        let rawInner = text.Substring(afterOpen, endIdx - afterOpen)

                        let trimmedInner =
                            let s1 =
                                if rawInner.StartsWith("\r\n", StringComparison.Ordinal) then
                                    rawInner.Substring 2
                                elif rawInner.StartsWith("\n", StringComparison.Ordinal) then
                                    rawInner.Substring 1
                                else
                                    rawInner

                            if s1.EndsWith("\r\n", StringComparison.Ordinal) then
                                s1.Substring(0, s1.Length - 2)
                            elif s1.EndsWith("\n", StringComparison.Ordinal) then
                                s1.Substring(0, s1.Length - 1)
                            else
                                s1

                        results.Add trimmedInner
                        cursor <- endIdx + closeLen

            List.ofSeq results

    /// Compute joined `TaintLabel` provenance and sorted matched content SHA-256 digests across all `System` and `Messages`
    /// blocks (`ToolResult`, `Text`, and `GovernedBlock`) of a decoded `Fuaran.AI.CallRequest`.
    let computePromptTaint
        (recordedDigests: Map<string, TaintLabel>)
        (untrustedMarkerFallback: TaintLabel option)
        (request: CallRequest)
        : TaintLabel * string list =
        let mutable joined = TaintLabel.bottom
        let mutable matched = Set.empty<string>

        let inspectCandidateString (s: string) =
            if not (isNull s) then
                match tryContentSha256 s with
                | Ok sha ->
                    match recordedDigests.TryFind sha with
                    | Some label ->
                        joined <- TaintLabel.join joined label
                        matched <- matched.Add sha
                    | None -> ()
                | Error _ -> ()

                let framedSegments = extractFramedSegments s

                for seg in framedSegments do
                    match tryContentSha256 seg with
                    | Ok segSha ->
                        match recordedDigests.TryFind segSha with
                        | Some label ->
                            joined <- TaintLabel.join joined label
                            matched <- matched.Add segSha
                        | None -> ()
                    | Error _ -> ()

                if s.Contains PassageFraming.OpenMarker && s <> PassageFraming.Instruction then
                    match untrustedMarkerFallback with
                    | Some fb -> joined <- TaintLabel.join joined fb
                    | None -> ()

        let inspectBlock (block: ContentBlock) =
            match block with
            | ContentBlock.ToolResult(_, _, content, _) -> inspectCandidateString (extractToolResultText content)
            | ContentBlock.Text text -> inspectCandidateString text
            | ContentBlock.GovernedBlock(summary, _, _) -> inspectCandidateString summary
            | ContentBlock.Image _
            | ContentBlock.ToolUse _
            | ContentBlock.Thinking _
            | ContentBlock.RedactedThinking _
            | ContentBlock.Unknown _ -> ()

        for sb in request.System do
            inspectBlock sb

        for msg in request.Messages do
            for mb in msg.Content do
                inspectBlock mb

        joined, (matched |> Set.toList |> TrustTextHelpers.sortOrdinal)

    let private blockCarriesUntrustedMarker (block: ContentBlock) : bool =
        match block with
        | ContentBlock.Text t -> t.Contains PassageFraming.OpenMarker && t <> PassageFraming.Instruction
        | ContentBlock.ToolResult(_, _, content, _) ->
            (extractToolResultText content).Contains PassageFraming.OpenMarker
        | _ -> false

    /// Project `input` into `(systemBlocks, messages)` over `Fuaran.AI` ordered blocks.
    /// Automatically prepends `PassageFraming.Instruction` when any admitted passage, admitted tool result,
    /// or conversation block uses `UntrustedDocument` framing.
    let toMessages (input: ModelInput) : ContentBlock list * Message list =
        let hasUntrusted =
            (input.AdmittedPassages
             |> List.exists (fun p -> p.Framing = PassageFraming.UntrustedDocument))
            || (input.AdmittedToolResults
                |> List.exists (fun r -> r.Framing = PassageFraming.UntrustedDocument))
            || (input.ConversationMessages
                |> List.exists (fun m -> m.Content |> List.exists blockCarriesUntrustedMarker))

        let alreadyHasInstruction =
            match input.BaseSystemBlocks with
            | ContentBlock.Text first :: _ when first = PassageFraming.Instruction -> true
            | _ -> false

        let framingPrefix =
            if hasUntrusted && not alreadyHasInstruction then
                [ ContentBlock.Text PassageFraming.Instruction ]
            else
                []

        let itemBlocks =
            input.AdmittedItems |> List.map (itemToBlock input.TargetScope.Value)

        let passageBlocks = input.AdmittedPassages |> List.map passageToBlock

        let systemBlocks =
            framingPrefix @ input.BaseSystemBlocks @ itemBlocks @ passageBlocks

        systemBlocks, input.ConversationMessages

    /// Project `input` directly into a provider-neutral `Fuaran.AI.CallRequest`.
    let toCallRequest (input: ModelInput) : CallRequest =
        let systemBlocks, messages = toMessages input

        {
            System = systemBlocks
            Messages = messages
            Tools = input.DeclaredTools
            Options = input.CallOpts
        }

/// Host key validation (`>= 16` bytes) for keyed-commitment session-log redaction.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module CommitmentKey =

    /// Minimum key size in bytes (`128` bits) preventing empty or low-entropy salts from degenerating into dictionary-searchable hashes.
    [<Literal>]
    let MinKeyBytes = 16

    /// Validate and copy `keyBytes` into a `CommitmentKey` (`Length >= 16`).
    let tryCreate (keyBytes: byte[]) : Result<CommitmentKey, string> =
        if isNull keyBytes then
            Error "commitment key bytes are null"
        elif keyBytes.Length < MinKeyBytes then
            Error(
                "commitment key must be at least "
                + string MinKeyBytes
                + " bytes (got "
                + string keyBytes.Length
                + ")"
            )
        else
            Ok(CommitmentKey(Array.copy keyBytes))

    /// Validate and construct a `CommitmentKey` from a UTF-8 secret salt string whose UTF-8 encoding is at least `16` bytes.
    let tryOfUtf8Salt (salt: string) : Result<CommitmentKey, string> =
        if isNull salt then
            Error "commitment salt is null"
        else
            match Hash.tryUtf8Bytes salt with
            | Error ill -> Error("commitment salt contains ill-formed UTF-16 at index " + string ill.Index)
            | Ok bytes -> tryCreate bytes

/// Keyed-commitment (`HMAC-SHA256` per RFC 2104) session-log redaction over `Fuaran.Core.Hash.sha256Bytes` (Fable-clean).
[<RequireQualifiedAccess>]
module SessionLogRedaction =

    /// Canonical commitment token scheme prefix.
    [<Literal>]
    let Scheme = "fuaran-trust-hmac-sha256-v1"

    [<Literal>]
    let internal Prefix = "fuaran-trust-hmac-sha256-v1:"

    /// Domain separator prepended to length-framed `(fieldId, rawValue)` inside the HMAC preimage.
    [<Literal>]
    let DomainSeparator = "fuaran-trust-commitment-v1\u0000"

    let private hexChars = "0123456789abcdef"

    let private toLowerHex (bytes: byte[]) : string =
        let n = bytes.Length
        let chars = Array.zeroCreate<char> (n * 2)

        for i = 0 to n - 1 do
            let b = int bytes.[i]
            chars.[i * 2] <- hexChars.[b >>> 4]
            chars.[i * 2 + 1] <- hexChars.[b &&& 0x0F]

        String chars

    let private concatBytes (parts: byte[] list) : byte[] =
        let mutable total = 0

        for p in parts do
            total <- total + p.Length

        let out = Array.zeroCreate<byte> total
        let mutable offset = 0

        for p in parts do
            let n = p.Length

            for i = 0 to n - 1 do
                out.[offset + i] <- p.[i]

            offset <- offset + n

        out

    let private uint32Be (value: int) : byte[] =
        let u = uint32 value

        [|
            byte ((u >>> 24) &&& 0xFFu)
            byte ((u >>> 16) &&& 0xFFu)
            byte ((u >>> 8) &&& 0xFFu)
            byte (u &&& 0xFFu)
        |]

    /// Pure Fable-clean RFC 2104 `HMAC-SHA256` over arbitrary key and message bytes (`64`-byte block size).
    let hmacSha256Bytes (key: byte[]) (message: byte[]) : byte[] =
        let blockSize = 64
        let normalizedKey = if key.Length > blockSize then Hash.sha256Bytes key else key
        let paddedKey = Array.zeroCreate<byte> blockSize

        for i = 0 to normalizedKey.Length - 1 do
            paddedKey.[i] <- normalizedKey.[i]

        let ipad = Array.zeroCreate<byte> blockSize
        let opad = Array.zeroCreate<byte> blockSize

        for i = 0 to blockSize - 1 do
            let kb = paddedKey.[i]
            ipad.[i] <- kb ^^^ 0x36uy
            opad.[i] <- kb ^^^ 0x5Cuy

        let innerDigest = Hash.sha256Bytes (concatBytes [ ipad; message ])
        Hash.sha256Bytes (concatBytes [ opad; innerDigest ])

    /// Pure Fable-clean RFC 2104 `HMAC-SHA256` lowercase hex digest.
    let hmacSha256Hex (key: byte[]) (message: byte[]) : string =
        toLowerHex (hmacSha256Bytes key message)

    /// Compute the domain-separated `fuaran-trust-hmac-sha256-v1:` keyed commitment for `(fieldId, rawValue)`.
    let commit (key: CommitmentKey) (fieldId: string) (rawValue: string) : Result<string, string> =
        if not (TrustTextHelpers.isValidToken fieldId) then
            Error "fieldId must be a non-empty valid UTF-8 string"
        elif isNull rawValue then
            Error "rawValue is null"
        else
            match Hash.tryUtf8Bytes DomainSeparator, Hash.tryUtf8Bytes fieldId, Hash.tryUtf8Bytes rawValue with
            | Ok sepBytes, Ok fieldBytes, Ok valBytes ->
                let preimage =
                    concatBytes [
                        sepBytes
                        uint32Be fieldBytes.Length
                        fieldBytes
                        uint32Be valBytes.Length
                        valBytes
                    ]

                Ok(Prefix + hmacSha256Hex key.Bytes preimage)
            | _, Error ill, _ -> Error("fieldId contains ill-formed UTF-16 at index " + string ill.Index)
            | _, _, Error ill -> Error("rawValue contains ill-formed UTF-16 at index " + string ill.Index)
            | Error ill, _, _ -> Error("domain separator error at index " + string ill.Index)

    /// Evaluate disclosure for a session-log field: returns `Disclosed rawValue` when permitted or `Redacted` with an
    /// RFC 2104 `HMAC-SHA256` keyed commitment (never an unkeyed hash) when withheld.
    let redactField
        (doc: TrustPolicyDocument)
        (egress: EgressContext)
        (key: CommitmentKey)
        (fieldId: string)
        (classification: TrustClassification)
        (rawValue: string)
        : Result<LogFieldOutcome, string> =
        if not (TrustTextHelpers.isValidToken fieldId) then
            Error "fieldId must be a non-empty valid UTF-8 string"
        elif isNull rawValue || TrustTextHelpers.hasIllFormedUtf16 rawValue then
            Error "rawValue must be a valid non-null UTF-8 string"
        else
            match DisclosureEgress.evaluate doc egress classification with
            | DisclosureVerdict.Disclosable -> Ok(LogFieldOutcome.Disclosed rawValue)
            | DisclosureVerdict.NotDisclosable policyRef ->
                commit key fieldId rawValue
                |> Result.map (fun token ->
                    LogFieldOutcome.Redacted {
                        PolicyRef = policyRef
                        Commitment = token
                    })

    /// Evaluate and redact an ordered list of `(fieldId, classification, rawValue)` session-log fields.
    let redactFields
        (doc: TrustPolicyDocument)
        (egress: EgressContext)
        (key: CommitmentKey)
        (fields: (string * TrustClassification * string) list)
        : Result<(string * LogFieldOutcome) list, string> =
        let rec loop acc rem =
            match rem with
            | [] -> Ok(List.rev acc)
            | (fid, cls, raw) :: rest ->
                match redactField doc egress key fid cls raw with
                | Ok outcome -> loop ((fid, outcome) :: acc) rest
                | Error e -> Error e

        loop [] fields
