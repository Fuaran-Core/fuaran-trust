// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

namespace Fuaran.Trust.Room

open System
open Fuaran.Core

/// Canonical JSON wire codecs (`Rendering.CrossHost`), fail-closed closed-object validators, and domain-separated
/// content hashes for `RoomAad`, `RoomKeyBinding`, `RoomEnvelope`, and `ReleaseGridSpec`.
[<RequireQualifiedAccess>]
module RoomCodec =

    /// Fixed RFC 9180 cipher-suite identifier (`mode = 0x00`, `kem_id = 0x0010`, `kdf_id = 0x0001`, `aead_id = 0x0002`).
    [<Literal>]
    let SuiteId = "HPKE-P256-HKDF-SHA256-AES256GCM"

    /// Domain-separation prefix for AEAD associated-data bytes (`"fuaran-trust-room-aad-v1\u0000"`).
    [<Literal>]
    let AadDomainSeparator = "fuaran-trust-room-aad-v1\u0000"

    /// Domain-separation prefix for authority-signed room-key binding preimages (`"fuaran-trust-room-key-v1\u0000"`).
    [<Literal>]
    let KeyBindingDomainSeparator = "fuaran-trust-room-key-v1\u0000"

    /// Domain-separation prefix for HPKE `info` context bytes (`"fuaran-trust-room-hpke-v1:" + keyId`).
    [<Literal>]
    let HpkeInfoPrefix = "fuaran-trust-room-hpke-v1:"

    let private invalid (msg: string) : Result<'T, RoomError> = Error(RoomError.InvalidFormat msg)

    let private invalidGrid (msg: string) : Result<'T, RoomError> = Error(RoomError.InvalidReleaseGrid msg)

    let private validateToken (path: string) (s: string) : Result<string, RoomError> =
        if isNull s || s.Length = 0 then
            invalid (path + ": must be a non-empty string")
        elif RoomHelpers.hasIllFormedUtf16 s then
            invalid (path + ": contains ill-formed UTF-16")
        else
            Ok s

    let private encodeInt64 (path: string) (value: int64) : Result<JVal, RoomError> =
        if value < RoomHelpers.MinSafeJsonInteger || value > RoomHelpers.MaxSafeJsonInteger then
            invalid (path + ": integer exceeds safe JSON integer bounds")
        elif value >= int64 Int32.MinValue && value <= int64 Int32.MaxValue then
            Ok(JInt(int value))
        else
            Ok(JFloat(float value))

    let private decodeInt64 (path: string) (v: JVal) : Result<int64, RoomError> =
        match v with
        | JInt n -> Ok(int64 n)
        | JFloat f ->
            if
                not (Double.IsNaN f)
                && not (Double.IsInfinity f)
                && f >= float RoomHelpers.MinSafeJsonInteger
                && f <= float RoomHelpers.MaxSafeJsonInteger
                && Math.Floor f = f
            then
                Ok(int64 f)
            else
                invalid (path + ": expected exact safe integer")
        | other -> invalid (path + ": expected integer, got " + JVal.kindName other)

    let private decodeInt32 (path: string) (v: JVal) : Result<int, RoomError> =
        decodeInt64 path v
        |> Result.bind (fun n ->
            if n >= int64 Int32.MinValue && n <= int64 Int32.MaxValue then
                Ok(int n)
            else
                invalid (path + ": integer out of 32-bit range"))

    let private expectObject (path: string) (v: JVal) : Result<Map<string, JVal>, RoomError> =
        match v with
        | JObj entries ->
            let rec loop (acc: Map<string, JVal>) rem =
                match rem with
                | [] -> Ok acc
                | (k, fv) :: rest ->
                    if RoomHelpers.hasIllFormedUtf16 k then
                        invalid (path + ": object key contains ill-formed UTF-16")
                    elif acc.ContainsKey k then
                        invalid (path + ": duplicate object key '" + k + "'")
                    else
                        loop (acc.Add(k, fv)) rest

            loop Map.empty entries
        | other -> invalid (path + ": expected object, got " + JVal.kindName other)

    let private expectClosedObject
        (path: string)
        (allowedKeys: Set<string>)
        (v: JVal)
        : Result<Map<string, JVal>, RoomError> =
        expectObject path v
        |> Result.bind (fun m ->
            match
                m
                |> Map.toSeq
                |> Seq.map fst
                |> Seq.tryFind (fun k -> not (allowedKeys.Contains k))
            with
            | Some unknown -> invalid (path + ": unknown property '" + unknown + "'")
            | None -> Ok m)

    let private requireField (path: string) (field: string) (m: Map<string, JVal>) : Result<JVal, RoomError> =
        match m.TryFind field with
        | Some v -> Ok v
        | None -> invalid (path + ": missing required property '" + field + "'")

    let private requireString (path: string) (field: string) (m: Map<string, JVal>) : Result<string, RoomError> =
        requireField path field m
        |> Result.bind (fun v ->
            match v with
            | JStr s -> validateToken (path + "." + field) s
            | other -> invalid (path + "." + field + ": expected string, got " + JVal.kindName other))

    let private requireRoomHash (path: string) (field: string) (m: Map<string, JVal>) : Result<RoomHash, RoomError> =
        requireString path field m
        |> Result.bind (fun s ->
            RoomHash.tryParse s
            |> Result.mapError (fun e -> RoomError.InvalidFormat(path + "." + field + ": " + e)))

    let private requireArray (path: string) (field: string) (m: Map<string, JVal>) : Result<JVal list, RoomError> =
        requireField path field m
        |> Result.bind (fun v ->
            match v with
            | JArr xs -> Ok xs
            | other -> invalid (path + "." + field + ": expected array, got " + JVal.kindName other))

    let private decodeUniqueStrings (path: string) (items: JVal list) : Result<string list, RoomError> =
        let rec loop idx (seen: Set<string>) acc rem =
            match rem with
            | [] -> Ok(List.rev acc)
            | JStr s :: rest ->
                let elemPath = path + "[" + string idx + "]"

                match validateToken elemPath s with
                | Error e -> Error e
                | Ok valid ->
                    if seen.Contains valid then
                        invalid (elemPath + ": duplicate entry '" + valid + "'")
                    else
                        loop (idx + 1) (seen.Add valid) (valid :: acc) rest
            | other :: _ -> invalid (path + "[" + string idx + "]: expected string, got " + JVal.kindName other)

        loop 0 Set.empty [] items

    let private renderCrossHost (jval: JVal) : Result<string, RoomError> =
        Canonical.tryWrite Rendering.CrossHost jval
        |> Result.mapError RoomError.InvalidFormat

    let private parseStrictJson (label: string) (jsonText: string) : Result<JVal, RoomError> =
        if isNull jsonText then
            invalid (label + " JSON text is null")
        else
            match Canonical.read jsonText with
            | Ok v -> Ok v
            | Error err -> invalid (label + " JSON parse failure: " + DecodeError.describe err)

    // ─────────────────────────────────────────────────────────────────────
    // 1. RoomAad canonical wire codec and AEAD AAD byte derivation
    // ─────────────────────────────────────────────────────────────────────

    /// Validate a `RoomAad` value (`0 <= Epoch <= 9007199254740991`).
    let validateAad (aad: RoomAad) : Result<RoomAad, RoomError> =
        if aad.Epoch < 0L || aad.Epoch > RoomHelpers.MaxSafeJsonInteger then
            invalid "$.aad.epoch: epoch must be between 0 and 9007199254740991"
        else
            RoomHash.tryParse aad.RoomCompositionDigest.Value
            |> Result.mapError (fun e -> RoomError.InvalidFormat("$.aad.roomCompositionDigest: " + e))
            |> Result.bind (fun _ ->
                RoomHash.tryParse aad.ReleaseGridDigest.Value
                |> Result.mapError (fun e -> RoomError.InvalidFormat("$.aad.releaseGridDigest: " + e)))
            |> Result.bind (fun _ ->
                RoomHash.tryParse aad.CohortSchemaDigest.Value
                |> Result.mapError (fun e -> RoomError.InvalidFormat("$.aad.cohortSchemaDigest: " + e)))
            |> Result.map (fun _ -> aad)

    /// Encode a valid `RoomAad` into a closed canonical `JVal` object.
    let encodeAad (aad: RoomAad) : Result<JVal, RoomError> =
        validateAad aad
        |> Result.bind (fun valid ->
            encodeInt64 "$.aad.epoch" valid.Epoch
            |> Result.map (fun epochVal ->
                JObj [
                    "cohortSchemaDigest", JStr valid.CohortSchemaDigest.Value
                    "epoch", epochVal
                    "releaseGridDigest", JStr valid.ReleaseGridDigest.Value
                    "roomCompositionDigest", JStr valid.RoomCompositionDigest.Value
                ]))

    /// Decode a `RoomAad` from a closed `JVal` object.
    let decodeAad (path: string) (v: JVal) : Result<RoomAad, RoomError> =
        let allowed =
            Set.ofList [ "cohortSchemaDigest"; "epoch"; "releaseGridDigest"; "roomCompositionDigest" ]

        expectClosedObject path allowed v
        |> Result.bind (fun m ->
            requireRoomHash path "roomCompositionDigest" m
            |> Result.bind (fun compDigest ->
                requireRoomHash path "releaseGridDigest" m
                |> Result.bind (fun gridDigest ->
                    requireRoomHash path "cohortSchemaDigest" m
                    |> Result.bind (fun cohortDigest ->
                        requireField path "epoch" m
                        |> Result.bind (decodeInt64 (path + ".epoch"))
                        |> Result.bind (fun epoch ->
                            validateAad {
                                RoomCompositionDigest = compDigest
                                ReleaseGridDigest = gridDigest
                                CohortSchemaDigest = cohortDigest
                                Epoch = epoch
                            })))))

    /// Render a valid `RoomAad` to canonical UTF-8 JSON text under `Rendering.CrossHost`.
    let renderCanonicalAad (aad: RoomAad) : Result<string, RoomError> =
        encodeAad aad |> Result.bind renderCrossHost

    /// Produce the domain-separated UTF-8 bytes (`"fuaran-trust-room-aad-v1\u0000" || CanonicalJSON(aad)`) passed as HPKE AEAD `aad`.
    let aadWireBytes (aad: RoomAad) : Result<byte[], RoomError> =
        renderCanonicalAad aad
        |> Result.bind (fun canonical ->
            RoomHelpers.utf8BytesStrict "aad" (AadDomainSeparator + canonical)
            |> Result.mapError RoomError.InvalidFormat)

    /// Produce the domain-separated HPKE `info` bytes (`"fuaran-trust-room-hpke-v1:" + keyId`).
    let hpkeInfoBytes (keyId: string) : Result<byte[], RoomError> =
        validateToken "$.keyId" keyId
        |> Result.bind (fun validId ->
            RoomHelpers.utf8BytesStrict "hpkeInfo" (HpkeInfoPrefix + validId)
            |> Result.mapError RoomError.InvalidFormat)

    // ─────────────────────────────────────────────────────────────────────
    // 2. RoomKeyBinding canonical wire codec and signing preimage
    // ─────────────────────────────────────────────────────────────────────

    /// Validate structural invariants of a `RoomKeyBinding` (excluding cryptographic signature verification).
    let validateKeyBindingStructure (binding: RoomKeyBinding) : Result<RoomKeyBinding, RoomError> =
        if binding.FormatVersion <> 1 then
            invalid (
                "$.formatVersion: unsupported formatVersion "
                + string binding.FormatVersion
                + " (expected 1)"
            )
        else
            validateToken "$.keyId" binding.KeyId
            |> Result.bind (fun _ ->
                if
                    not (RoomHelpers.isLowerHexOfLength 130 binding.PublicKeyHex)
                    || not (binding.PublicKeyHex.StartsWith "04")
                then
                    Error(
                        RoomError.InvalidKey
                            "$.publicKeyHex: expected 130 lowercase hex characters starting with '04' (65-byte uncompressed P-256 point)"
                    )
                elif binding.MinEpoch < 0L || binding.MinEpoch > RoomHelpers.MaxSafeJsonInteger then
                    invalid "$.minEpoch: must be between 0 and 9007199254740991"
                elif
                    binding.MaxEpoch < binding.MinEpoch
                    || binding.MaxEpoch > RoomHelpers.MaxSafeJsonInteger
                then
                    invalid "$.maxEpoch: must be >= minEpoch and <= 9007199254740991"
                elif not (RoomHelpers.isLowerHexOfLength 128 binding.AuthoritySignatureHex) then
                    Error(
                        RoomError.AuthoritySignatureInvalid
                            "$.authoritySignatureHex: expected 128 lowercase hex characters (64-byte IEEE P1363 ECDSA-P256-SHA256 signature)"
                    )
                else
                    Ok binding)

    /// Encode the unsigned claims portion of a `RoomKeyBinding` signed by the room authority.
    let encodeKeyBindingClaims
        (keyId: string)
        (publicKeyHex: string)
        (roomCompositionDigest: RoomHash)
        (releaseGridDigest: RoomHash)
        (cohortSchemaDigest: RoomHash)
        (minEpoch: int64)
        (maxEpoch: int64)
        : Result<JVal, RoomError> =
        validateToken "$.keyId" keyId
        |> Result.bind (fun _ ->
            if
                not (RoomHelpers.isLowerHexOfLength 130 publicKeyHex)
                || not (publicKeyHex.StartsWith "04")
            then
                Error(RoomError.InvalidKey "$.publicKeyHex: expected 65-byte uncompressed P-256 public key hex")
            elif
                minEpoch < 0L
                || maxEpoch < minEpoch
                || maxEpoch > RoomHelpers.MaxSafeJsonInteger
            then
                invalid "$.epochWindow: invalid [minEpoch, maxEpoch] bounds"
            else
                encodeInt64 "$.minEpoch" minEpoch
                |> Result.bind (fun minVal ->
                    encodeInt64 "$.maxEpoch" maxEpoch
                    |> Result.map (fun maxVal ->
                        JObj [
                            "cohortSchemaDigest", JStr cohortSchemaDigest.Value
                            "formatVersion", JInt 1
                            "keyId", JStr keyId
                            "maxEpoch", maxVal
                            "minEpoch", minVal
                            "publicKeyHex", JStr publicKeyHex
                            "releaseGridDigest", JStr releaseGridDigest.Value
                            "roomCompositionDigest", JStr roomCompositionDigest.Value
                        ])))

    /// Produce the domain-separated UTF-8 signing preimage (`"fuaran-trust-room-key-v1\u0000" || CanonicalJSON(claims)`).
    let keyBindingSigningBytes
        (keyId: string)
        (publicKeyHex: string)
        (roomCompositionDigest: RoomHash)
        (releaseGridDigest: RoomHash)
        (cohortSchemaDigest: RoomHash)
        (minEpoch: int64)
        (maxEpoch: int64)
        : Result<byte[], RoomError> =
        encodeKeyBindingClaims
            keyId
            publicKeyHex
            roomCompositionDigest
            releaseGridDigest
            cohortSchemaDigest
            minEpoch
            maxEpoch
        |> Result.bind renderCrossHost
        |> Result.bind (fun canonical ->
            RoomHelpers.utf8BytesStrict "keyBindingSigningPreimage" (KeyBindingDomainSeparator + canonical)
            |> Result.mapError RoomError.InvalidFormat)

    /// Encode a structurally valid `RoomKeyBinding` into canonical `JVal`.
    let encodeKeyBinding (binding: RoomKeyBinding) : Result<JVal, RoomError> =
        validateKeyBindingStructure binding
        |> Result.bind (fun valid ->
            encodeInt64 "$.minEpoch" valid.MinEpoch
            |> Result.bind (fun minVal ->
                encodeInt64 "$.maxEpoch" valid.MaxEpoch
                |> Result.map (fun maxVal ->
                    JObj [
                        "authoritySignatureHex", JStr valid.AuthoritySignatureHex
                        "cohortSchemaDigest", JStr valid.CohortSchemaDigest.Value
                        "formatVersion", JInt valid.FormatVersion
                        "keyId", JStr valid.KeyId
                        "maxEpoch", maxVal
                        "minEpoch", minVal
                        "publicKeyHex", JStr valid.PublicKeyHex
                        "releaseGridDigest", JStr valid.ReleaseGridDigest.Value
                        "roomCompositionDigest", JStr valid.RoomCompositionDigest.Value
                    ])))

    /// Render a `RoomKeyBinding` to canonical UTF-8 JSON text under `Rendering.CrossHost`.
    let renderCanonicalKeyBinding (binding: RoomKeyBinding) : Result<string, RoomError> =
        encodeKeyBinding binding |> Result.bind renderCrossHost

    /// Decode a `RoomKeyBinding` from a closed `JVal` object.
    let decodeKeyBinding (v: JVal) : Result<RoomKeyBinding, RoomError> =
        let allowed =
            Set.ofList [
                "authoritySignatureHex"
                "cohortSchemaDigest"
                "formatVersion"
                "keyId"
                "maxEpoch"
                "minEpoch"
                "publicKeyHex"
                "releaseGridDigest"
                "roomCompositionDigest"
            ]

        expectClosedObject "$" allowed v
        |> Result.bind (fun m ->
            requireField "$" "formatVersion" m
            |> Result.bind (decodeInt32 "$.formatVersion")
            |> Result.bind (fun fmt ->
                requireString "$" "keyId" m
                |> Result.bind (fun keyId ->
                    requireString "$" "publicKeyHex" m
                    |> Result.bind (fun pkHex ->
                        requireRoomHash "$" "roomCompositionDigest" m
                        |> Result.bind (fun compDigest ->
                            requireRoomHash "$" "releaseGridDigest" m
                            |> Result.bind (fun gridDigest ->
                                requireRoomHash "$" "cohortSchemaDigest" m
                                |> Result.bind (fun cohortDigest ->
                                    requireField "$" "minEpoch" m
                                    |> Result.bind (decodeInt64 "$.minEpoch")
                                    |> Result.bind (fun minE ->
                                        requireField "$" "maxEpoch" m
                                        |> Result.bind (decodeInt64 "$.maxEpoch")
                                        |> Result.bind (fun maxE ->
                                            requireString "$" "authoritySignatureHex" m
                                            |> Result.bind (fun sigHex ->
                                                validateKeyBindingStructure {
                                                    FormatVersion = fmt
                                                    KeyId = keyId
                                                    PublicKeyHex = pkHex
                                                    RoomCompositionDigest = compDigest
                                                    ReleaseGridDigest = gridDigest
                                                    CohortSchemaDigest = cohortDigest
                                                    MinEpoch = minE
                                                    MaxEpoch = maxE
                                                    AuthoritySignatureHex = sigHex
                                                }))))))))))

    /// Parse UTF-8 JSON text strictly into a structurally validated `RoomKeyBinding`.
    let parseKeyBinding (jsonText: string) : Result<RoomKeyBinding, RoomError> =
        parseStrictJson "RoomKeyBinding" jsonText |> Result.bind decodeKeyBinding

    // ─────────────────────────────────────────────────────────────────────
    // 3. RoomEnvelope canonical wire codec
    // ─────────────────────────────────────────────────────────────────────

    /// Validate structural invariants of a `RoomEnvelope`.
    let validateEnvelope (env: RoomEnvelope) : Result<RoomEnvelope, RoomError> =
        if env.FormatVersion <> 1 then
            invalid (
                "$.formatVersion: unsupported formatVersion "
                + string env.FormatVersion
                + " (expected 1)"
            )
        elif env.Suite <> SuiteId then
            invalid (
                "$.suite: unsupported HPKE suite '"
                + env.Suite
                + "' (expected '"
                + SuiteId
                + "')"
            )
        else
            validateToken "$.keyId" env.KeyId
            |> Result.bind (fun _ -> validateAad env.Aad)
            |> Result.bind (fun _ ->
                if
                    not (RoomHelpers.isLowerHexOfLength 130 env.EncapsulatedKeyHex)
                    || not (env.EncapsulatedKeyHex.StartsWith "04")
                then
                    Error(
                        RoomError.InvalidKey
                            "$.encapsulatedKeyHex: expected 130 lowercase hex characters starting with '04' (65-byte uncompressed P-256 enc)"
                    )
                elif
                    isNull env.CiphertextHex
                    || env.CiphertextHex.Length < 32
                    || env.CiphertextHex.Length % 2 <> 0
                    || not (env.CiphertextHex |> Seq.forall RoomHelpers.isLowerHexChar)
                then
                    invalid "$.ciphertextHex: expected lowercase hex encoding of at least 16 bytes (AES-256-GCM tag)"
                else
                    Ok env)

    /// Encode a valid `RoomEnvelope` into canonical `JVal`.
    let encodeEnvelope (env: RoomEnvelope) : Result<JVal, RoomError> =
        validateEnvelope env
        |> Result.bind (fun valid ->
            encodeAad valid.Aad
            |> Result.map (fun aadVal ->
                JObj [
                    "aad", aadVal
                    "ciphertextHex", JStr valid.CiphertextHex
                    "encapsulatedKeyHex", JStr valid.EncapsulatedKeyHex
                    "formatVersion", JInt valid.FormatVersion
                    "keyId", JStr valid.KeyId
                    "suite", JStr valid.Suite
                ]))

    /// Render a valid `RoomEnvelope` to canonical UTF-8 JSON text under `Rendering.CrossHost`.
    let renderCanonicalEnvelope (env: RoomEnvelope) : Result<string, RoomError> =
        encodeEnvelope env |> Result.bind renderCrossHost

    /// Decode a `RoomEnvelope` from a closed `JVal` object.
    let decodeEnvelope (v: JVal) : Result<RoomEnvelope, RoomError> =
        let allowed =
            Set.ofList [
                "aad"
                "ciphertextHex"
                "encapsulatedKeyHex"
                "formatVersion"
                "keyId"
                "suite"
            ]

        expectClosedObject "$" allowed v
        |> Result.bind (fun m ->
            requireField "$" "formatVersion" m
            |> Result.bind (decodeInt32 "$.formatVersion")
            |> Result.bind (fun fmt ->
                requireString "$" "suite" m
                |> Result.bind (fun suite ->
                    requireString "$" "keyId" m
                    |> Result.bind (fun keyId ->
                        requireField "$" "aad" m
                        |> Result.bind (decodeAad "$.aad")
                        |> Result.bind (fun aad ->
                            requireString "$" "encapsulatedKeyHex" m
                            |> Result.bind (fun encHex ->
                                requireString "$" "ciphertextHex" m
                                |> Result.bind (fun ctHex ->
                                    validateEnvelope {
                                        FormatVersion = fmt
                                        Suite = suite
                                        KeyId = keyId
                                        Aad = aad
                                        EncapsulatedKeyHex = encHex
                                        CiphertextHex = ctHex
                                    })))))))

    /// Parse UTF-8 JSON text strictly into a validated `RoomEnvelope`.
    let parseEnvelope (jsonText: string) : Result<RoomEnvelope, RoomError> =
        parseStrictJson "RoomEnvelope" jsonText |> Result.bind decodeEnvelope

    // ─────────────────────────────────────────────────────────────────────
    // 4. ReleaseGridSpec canonical wire codec and content address
    // ─────────────────────────────────────────────────────────────────────

    let private compareRollup (a: MarginRollup) (b: MarginRollup) : int =
        let pCmp = RoomHelpers.compareOrdinal a.ParentCellId b.ParentCellId

        if pCmp <> 0 then
            pCmp
        else
            let rec cmpLists xs ys =
                match xs, ys with
                | [], [] -> 0
                | [], _ -> -1
                | _, [] -> 1
                | x :: rx, y :: ry ->
                    let c = RoomHelpers.compareOrdinal x y
                    if c <> 0 then c else cmpLists rx ry

            cmpLists a.ChildCellIds b.ChildCellIds

    /// Validate and normalise a `ReleaseGridSpec`, failing closed on invalid thresholds, duplicate cells, or malformed rollups.
    let normalizeGridSpec (spec: ReleaseGridSpec) : Result<ReleaseGridSpec, RoomError> =
        if spec.FormatVersion <> 1 then
            invalidGrid (
                "$.formatVersion: unsupported formatVersion "
                + string spec.FormatVersion
                + " (expected 1)"
            )
        elif isNull spec.GridId || not (RoomHelpers.isValidToken spec.GridId) then
            invalidGrid "$.gridId: must be a non-empty valid UTF-8 string"
        elif spec.KMin < 1 then
            invalidGrid "$.kMin: minimum respondent count kMin must be >= 1"
        elif spec.DominanceN < 1 then
            invalidGrid "$.dominanceN: dominance contributor count dominanceN must be >= 1"
        elif
            spec.ScaleDenominator < 1L
            || spec.ScaleDenominator > RoomHelpers.MaxSafeJsonInteger
        then
            invalidGrid "$.scaleDenominator: must be between 1 and 9007199254740991"
        elif spec.MaxShareNumerator < 1L || spec.MaxShareNumerator > spec.ScaleDenominator then
            invalidGrid "$.maxShareNumerator: must satisfy 1 <= maxShareNumerator <= scaleDenominator"
        elif isNull (box spec.CellIds) || spec.CellIds.IsEmpty then
            invalidGrid "$.cellIds: at least one cell must be declared"
        elif isNull (box spec.Rollups) then
            invalidGrid "$.rollups: rollups list is null"
        else
            let rec checkCells idx (seen: Set<string>) acc rem =
                match rem with
                | [] -> Ok(List.rev acc, seen)
                | cid :: rest ->
                    if not (RoomHelpers.isValidToken cid) then
                        invalidGrid ("$.cellIds[" + string idx + "]: must be a non-empty valid UTF-8 string")
                    elif seen.Contains cid then
                        invalidGrid ("$.cellIds[" + string idx + "]: duplicate cellId '" + cid + "'")
                    else
                        checkCells (idx + 1) (seen.Add cid) (cid :: acc) rest

            checkCells 0 Set.empty [] spec.CellIds
            |> Result.bind (fun (validCells, cellSet) ->
                let rec checkRollups idx acc rem =
                    match rem with
                    | [] -> Ok(acc |> List.sortWith compareRollup |> List.distinct)
                    | (r: MarginRollup) :: rest ->
                        let rPath = "$.rollups[" + string idx + "]"

                        if not (RoomHelpers.isValidToken r.ParentCellId) then
                            invalidGrid (rPath + ".parentCellId: must be a non-empty valid UTF-8 string")
                        elif not (cellSet.Contains r.ParentCellId) then
                            invalidGrid (rPath + ".parentCellId: undeclared cell '" + r.ParentCellId + "'")
                        elif isNull (box r.ChildCellIds) || r.ChildCellIds.IsEmpty then
                            invalidGrid (rPath + ".childCellIds: must declare at least one child cell")
                        else
                            let rec checkChildren cIdx (cSeen: Set<string>) cAcc cRem =
                                match cRem with
                                | [] -> Ok(RoomHelpers.sortOrdinal cAcc)
                                | child :: cRest ->
                                    if not (RoomHelpers.isValidToken child) then
                                        invalidGrid (
                                            rPath
                                            + ".childCellIds["
                                            + string cIdx
                                            + "]: must be a non-empty valid UTF-8 string"
                                        )
                                    elif not (cellSet.Contains child) then
                                        invalidGrid (
                                            rPath
                                            + ".childCellIds["
                                            + string cIdx
                                            + "]: undeclared cell '"
                                            + child
                                            + "'"
                                        )
                                    elif child = r.ParentCellId then
                                        invalidGrid (
                                            rPath
                                            + ".childCellIds: parent cell '"
                                            + child
                                            + "' cannot appear as its own child"
                                        )
                                    elif cSeen.Contains child then
                                        invalidGrid (
                                            rPath
                                            + ".childCellIds["
                                            + string cIdx
                                            + "]: duplicate child cell '"
                                            + child
                                            + "'"
                                        )
                                    else
                                        checkChildren (cIdx + 1) (cSeen.Add child) (child :: cAcc) cRest

                            match checkChildren 0 Set.empty [] r.ChildCellIds with
                            | Error e -> Error e
                            | Ok sortedChildren ->
                                let normRollup = {
                                    ParentCellId = r.ParentCellId
                                    ChildCellIds = sortedChildren
                                }

                                checkRollups (idx + 1) (normRollup :: acc) rest

                checkRollups 0 [] spec.Rollups
                |> Result.map (fun normRollups -> {
                    FormatVersion = 1
                    GridId = spec.GridId
                    KMin = spec.KMin
                    DominanceN = spec.DominanceN
                    MaxShareNumerator = spec.MaxShareNumerator
                    ScaleDenominator = spec.ScaleDenominator
                    CellIds = validCells
                    Rollups = normRollups
                }))

    /// Encode a valid `ReleaseGridSpec` into canonical `JVal`.
    let encodeGridSpec (spec: ReleaseGridSpec) : Result<JVal, RoomError> =
        normalizeGridSpec spec
        |> Result.bind (fun norm ->
            encodeInt64 "$.maxShareNumerator" norm.MaxShareNumerator
            |> Result.bind (fun numVal ->
                encodeInt64 "$.scaleDenominator" norm.ScaleDenominator
                |> Result.map (fun denVal ->
                    let rollupVals =
                        norm.Rollups
                        |> List.map (fun r ->
                            JObj [
                                "childCellIds", JArr(r.ChildCellIds |> List.map JStr)
                                "parentCellId", JStr r.ParentCellId
                            ])

                    JObj [
                        "cellIds", JArr(norm.CellIds |> List.map JStr)
                        "dominanceN", JInt norm.DominanceN
                        "formatVersion", JInt norm.FormatVersion
                        "gridId", JStr norm.GridId
                        "kMin", JInt norm.KMin
                        "maxShareNumerator", numVal
                        "rollups", JArr rollupVals
                        "scaleDenominator", denVal
                    ])))

    /// Render a valid `ReleaseGridSpec` to canonical UTF-8 JSON text under `Rendering.CrossHost`.
    let renderCanonicalGridSpec (spec: ReleaseGridSpec) : Result<string, RoomError> =
        encodeGridSpec spec |> Result.bind renderCrossHost

    /// Compute the `fuaran-trust-room-sha256-v1:` content address (`releaseGridDigest`) of a valid `ReleaseGridSpec`.
    let gridContentHash (spec: ReleaseGridSpec) : Result<RoomHash, RoomError> =
        renderCanonicalGridSpec spec
        |> Result.bind (fun canonical -> RoomHash.computeCanonical canonical |> Result.mapError RoomError.InvalidFormat)

    let private decodeRollup (path: string) (v: JVal) : Result<MarginRollup, RoomError> =
        let allowed = Set.ofList [ "childCellIds"; "parentCellId" ]

        expectClosedObject path allowed v
        |> Result.bind (fun m ->
            requireString path "parentCellId" m
            |> Result.bind (fun parent ->
                requireArray path "childCellIds" m
                |> Result.bind (decodeUniqueStrings (path + ".childCellIds"))
                |> Result.map (fun children -> {
                    ParentCellId = parent
                    ChildCellIds = children
                })))

    /// Decode and validate a `ReleaseGridSpec` from a closed `JVal` object.
    let decodeGridSpec (v: JVal) : Result<ReleaseGridSpec, RoomError> =
        let allowed =
            Set.ofList [
                "cellIds"
                "dominanceN"
                "formatVersion"
                "gridId"
                "kMin"
                "maxShareNumerator"
                "rollups"
                "scaleDenominator"
            ]

        expectClosedObject "$" allowed v
        |> Result.bind (fun m ->
            requireField "$" "formatVersion" m
            |> Result.bind (decodeInt32 "$.formatVersion")
            |> Result.bind (fun fmt ->
                requireString "$" "gridId" m
                |> Result.bind (fun gridId ->
                    requireField "$" "kMin" m
                    |> Result.bind (decodeInt32 "$.kMin")
                    |> Result.bind (fun kMin ->
                        requireField "$" "dominanceN" m
                        |> Result.bind (decodeInt32 "$.dominanceN")
                        |> Result.bind (fun domN ->
                            requireField "$" "maxShareNumerator" m
                            |> Result.bind (decodeInt64 "$.maxShareNumerator")
                            |> Result.bind (fun maxNum ->
                                requireField "$" "scaleDenominator" m
                                |> Result.bind (decodeInt64 "$.scaleDenominator")
                                |> Result.bind (fun scaleDen ->
                                    requireArray "$" "cellIds" m
                                    |> Result.bind (decodeUniqueStrings "$.cellIds")
                                    |> Result.bind (fun cellIds ->
                                        requireArray "$" "rollups" m
                                        |> Result.bind (fun rawRollups ->
                                            let rec loop idx acc rem =
                                                match rem with
                                                | [] -> Ok(List.rev acc)
                                                | item :: rest ->
                                                    match
                                                        decodeRollup ("$.rollups[" + string idx + "]") item
                                                    with
                                                    | Ok r -> loop (idx + 1) (r :: acc) rest
                                                    | Error e -> Error e

                                            loop 0 [] rawRollups)
                                        |> Result.bind (fun rollups ->
                                            normalizeGridSpec {
                                                FormatVersion = fmt
                                                GridId = gridId
                                                KMin = kMin
                                                DominanceN = domN
                                                MaxShareNumerator = maxNum
                                                ScaleDenominator = scaleDen
                                                CellIds = cellIds
                                                Rollups = rollups
                                            })))))))))

    /// Parse UTF-8 JSON text strictly into a validated `ReleaseGridSpec`.
    let parseGridSpec (jsonText: string) : Result<ReleaseGridSpec, RoomError> =
        parseStrictJson "ReleaseGridSpec" jsonText |> Result.bind decodeGridSpec

    /// Encode a `ReleaseGridEvaluation` to a canonical `JVal` AST with uniform `"withheld"` outcome tags.
    let encodeEvaluation (evaluation: ReleaseGridEvaluation) : Result<JVal, RoomError> =
        let rec encodeCells acc rem =
            match rem with
            | [] -> Ok(List.rev acc)
            | (cell: EvaluatedCell) :: rest ->
                match cell.Outcome with
                | CellOutcome.Withheld ->
                    let obj = JObj [ "cellId", JStr cell.CellId; "status", JStr "withheld" ]

                    encodeCells (obj :: acc) rest
                | CellOutcome.Released summary ->
                    match encodeInt64 ("$.cells." + cell.CellId + ".totalMagnitude") summary.TotalMagnitude with
                    | Error e -> Error e
                    | Ok magVal ->
                        let obj =
                            JObj [
                                "cellId", JStr cell.CellId
                                "distinctCount", JInt summary.DistinctCount
                                "status", JStr "released"
                                "totalMagnitude", magVal
                            ]

                        encodeCells (obj :: acc) rest

        encodeCells [] evaluation.Cells
        |> Result.map (fun cellVals ->
            JObj [
                "cells", JArr cellVals
                "gridDigest", JStr evaluation.GridDigest.Value
                "releasedCellCount", JInt evaluation.ReleasedCellCount
                "withheldCellCount", JInt evaluation.WithheldCellCount
            ])

    /// Render a `ReleaseGridEvaluation` to canonical UTF-8 JSON text under `Rendering.CrossHost`.
    let renderCanonicalEvaluation (evaluation: ReleaseGridEvaluation) : Result<string, RoomError> =
        encodeEvaluation evaluation |> Result.bind renderCrossHost
