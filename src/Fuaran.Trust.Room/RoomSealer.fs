// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

namespace Fuaran.Trust.Room

open Fuaran.Core

/// Fail-closed browser-to-room HPKE submission sealer and room opener enforcing `ECDSA-P256-SHA256` authority
/// key-binding verification and deterministic canonical JSON AAD binding (`roomCompositionDigest`, `releaseGridDigest`,
/// `cohortSchemaDigest`, `epoch`).
[<RequireQualifiedAccess>]
module RoomSealer =

    /// Sign a `RoomKeyBinding` under `authorityPrivateKey` (`ECDSA-P256-SHA256`, IEEE P1363 64-byte signature).
    let signKeyBinding
        (authorityPrivateKey: byte[])
        (keyId: string)
        (roomPublicKey: byte[])
        (roomCompositionDigest: RoomHash)
        (releaseGridDigest: RoomHash)
        (cohortSchemaDigest: RoomHash)
        (minEpoch: int64)
        (maxEpoch: int64)
        : Result<RoomKeyBinding, RoomError> =
        Hpke.validatePublicKey roomPublicKey
        |> Result.bind (fun validRoomPk ->
            let pkHex = RoomHelpers.toLowerHex validRoomPk

            RoomCodec.keyBindingSigningBytes
                keyId
                pkHex
                roomCompositionDigest
                releaseGridDigest
                cohortSchemaDigest
                minEpoch
                maxEpoch
            |> Result.bind (fun signingBytes ->
                Hpke.ecdsaP256Sign authorityPrivateKey signingBytes
                |> Result.bind (fun sigBytes ->
                    RoomCodec.validateKeyBindingStructure {
                        FormatVersion = 1
                        KeyId = keyId
                        PublicKeyHex = pkHex
                        RoomCompositionDigest = roomCompositionDigest
                        ReleaseGridDigest = releaseGridDigest
                        CohortSchemaDigest = cohortSchemaDigest
                        MinEpoch = minEpoch
                        MaxEpoch = maxEpoch
                        AuthoritySignatureHex = RoomHelpers.toLowerHex sigBytes
                    })))

    /// Verify a `RoomKeyBinding`'s structure, P-256 curve point, and `ECDSA-P256-SHA256` signature against `authorityPublicKey`.
    let verifyKeyBinding (authorityPublicKey: byte[]) (binding: RoomKeyBinding) : Result<byte[], RoomError> =
        RoomCodec.validateKeyBindingStructure binding
        |> Result.bind (fun valid ->
            match
                RoomHelpers.tryFromLowerHex valid.PublicKeyHex, RoomHelpers.tryFromLowerHex valid.AuthoritySignatureHex
            with
            | Error e, _ -> Error(RoomError.InvalidKey e)
            | _, Error e -> Error(RoomError.AuthoritySignatureInvalid e)
            | Ok roomPkBytes, Ok sigBytes ->
                Hpke.validatePublicKey roomPkBytes
                |> Result.bind (fun checkedRoomPk ->
                    RoomCodec.keyBindingSigningBytes
                        valid.KeyId
                        valid.PublicKeyHex
                        valid.RoomCompositionDigest
                        valid.ReleaseGridDigest
                        valid.CohortSchemaDigest
                        valid.MinEpoch
                        valid.MaxEpoch
                    |> Result.bind (fun signingBytes ->
                        Hpke.ecdsaP256Verify authorityPublicKey signingBytes sigBytes
                        |> Result.bind (fun verified ->
                            if verified then
                                Ok checkedRoomPk
                            else
                                Error(
                                    RoomError.AuthoritySignatureInvalid
                                        "room key binding ECDSA-P256-SHA256 signature rejected by pinned authority key"
                                )))))

    /// Verify a `RoomKeyBinding` asynchronously (using browser `SubtleCrypto` on Fable hosts).
    let verifyKeyBindingAsync
        (authorityPublicKey: byte[])
        (binding: RoomKeyBinding)
        : Async<Result<byte[], RoomError>> =
        async {
            match RoomCodec.validateKeyBindingStructure binding with
            | Error e -> return Error e
            | Ok valid ->
                match
                    RoomHelpers.tryFromLowerHex valid.PublicKeyHex,
                    RoomHelpers.tryFromLowerHex valid.AuthoritySignatureHex
                with
                | Error e, _ -> return Error(RoomError.InvalidKey e)
                | _, Error e -> return Error(RoomError.AuthoritySignatureInvalid e)
                | Ok roomPkBytes, Ok sigBytes ->
                    match Hpke.validatePublicKey roomPkBytes with
                    | Error e -> return Error e
                    | Ok checkedRoomPk ->
                        match
                            RoomCodec.keyBindingSigningBytes
                                valid.KeyId
                                valid.PublicKeyHex
                                valid.RoomCompositionDigest
                                valid.ReleaseGridDigest
                                valid.CohortSchemaDigest
                                valid.MinEpoch
                                valid.MaxEpoch
                        with
                        | Error e -> return Error e
                        | Ok signingBytes ->
                            let! verRes = Hpke.ecdsaP256VerifyAsync authorityPublicKey signingBytes sigBytes

                            match verRes with
                            | Error e -> return Error e
                            | Ok true -> return Ok checkedRoomPk
                            | Ok false ->
                                return
                                    Error(
                                        RoomError.AuthoritySignatureInvalid
                                            "room key binding ECDSA-P256-SHA256 signature rejected by pinned authority key"
                                    )
        }

    /// Enforce exact alignment between `binding` and `aad` across all three co-signed digests and the permitted epoch window.
    let verifyAadAgainstBinding (binding: RoomKeyBinding) (aad: RoomAad) : Result<unit, RoomError> =
        RoomCodec.validateAad aad
        |> Result.bind (fun _ ->
            if binding.RoomCompositionDigest <> aad.RoomCompositionDigest then
                Error(
                    RoomError.DigestMismatch(
                        "roomCompositionDigest",
                        binding.RoomCompositionDigest.Value,
                        aad.RoomCompositionDigest.Value
                    )
                )
            elif binding.ReleaseGridDigest <> aad.ReleaseGridDigest then
                Error(
                    RoomError.DigestMismatch(
                        "releaseGridDigest",
                        binding.ReleaseGridDigest.Value,
                        aad.ReleaseGridDigest.Value
                    )
                )
            elif binding.CohortSchemaDigest <> aad.CohortSchemaDigest then
                Error(
                    RoomError.DigestMismatch(
                        "cohortSchemaDigest",
                        binding.CohortSchemaDigest.Value,
                        aad.CohortSchemaDigest.Value
                    )
                )
            elif aad.Epoch < binding.MinEpoch || aad.Epoch > binding.MaxEpoch then
                Error(RoomError.EpochOutOfRange(aad.Epoch, binding.MinEpoch, binding.MaxEpoch))
            else
                Ok())

    /// Deterministic sealing with an explicit ephemeral keypair (for reproducible RFC 9180 / corpus test vectors).
    let sealDeterministic
        (ephemeral: HpkeKeyPair)
        (authorityPublicKey: byte[])
        (binding: RoomKeyBinding)
        (aad: RoomAad)
        (plaintext: byte[])
        : Result<RoomEnvelope, RoomError> =
        if isNull plaintext then
            Error(RoomError.InvalidFormat "submission plaintext bytes are null")
        else
            verifyKeyBinding authorityPublicKey binding
            |> Result.bind (fun roomPk ->
                verifyAadAgainstBinding binding aad
                |> Result.bind (fun () ->
                    RoomCodec.hpkeInfoBytes binding.KeyId
                    |> Result.bind (fun infoBytes ->
                        RoomCodec.aadWireBytes aad
                        |> Result.bind (fun aadBytes ->
                            Hpke.sealBaseDeterministic ephemeral roomPk infoBytes aadBytes plaintext
                            |> Result.bind (fun (enc, ct) ->
                                RoomCodec.validateEnvelope {
                                    FormatVersion = 1
                                    Suite = RoomCodec.SuiteId
                                    KeyId = binding.KeyId
                                    Aad = aad
                                    EncapsulatedKeyHex = RoomHelpers.toLowerHex enc
                                    CiphertextHex = RoomHelpers.toLowerHex ct
                                })))))

    /// Seal `plaintext` for `binding` after verifying the authority signature and all co-signed AAD digests.
    let seal
        (authorityPublicKey: byte[])
        (binding: RoomKeyBinding)
        (aad: RoomAad)
        (plaintext: byte[])
        : Result<RoomEnvelope, RoomError> =
        if isNull plaintext then
            Error(RoomError.InvalidFormat "submission plaintext bytes are null")
        else
            verifyKeyBinding authorityPublicKey binding
            |> Result.bind (fun roomPk ->
                verifyAadAgainstBinding binding aad
                |> Result.bind (fun () ->
                    RoomCodec.hpkeInfoBytes binding.KeyId
                    |> Result.bind (fun infoBytes ->
                        RoomCodec.aadWireBytes aad
                        |> Result.bind (fun aadBytes ->
                            Hpke.sealBase roomPk infoBytes aadBytes plaintext
                            |> Result.bind (fun (enc, ct) ->
                                RoomCodec.validateEnvelope {
                                    FormatVersion = 1
                                    Suite = RoomCodec.SuiteId
                                    KeyId = binding.KeyId
                                    Aad = aad
                                    EncapsulatedKeyHex = RoomHelpers.toLowerHex enc
                                    CiphertextHex = RoomHelpers.toLowerHex ct
                                })))))

    /// Seal UTF-8 submission text after verifying the authority signature and all co-signed AAD digests.
    let sealUtf8
        (authorityPublicKey: byte[])
        (binding: RoomKeyBinding)
        (aad: RoomAad)
        (utf8Payload: string)
        : Result<RoomEnvelope, RoomError> =
        RoomHelpers.utf8BytesStrict "utf8Payload" utf8Payload
        |> Result.mapError RoomError.InvalidFormat
        |> Result.bind (seal authorityPublicKey binding aad)

    /// Verify that `gridSpec` hashes directly to `aad.ReleaseGridDigest` before sealing `plaintext` for `binding`.
    let sealForGrid
        (authorityPublicKey: byte[])
        (binding: RoomKeyBinding)
        (gridSpec: ReleaseGridSpec)
        (aad: RoomAad)
        (plaintext: byte[])
        : Result<RoomEnvelope, RoomError> =
        RoomCodec.gridContentHash gridSpec
        |> Result.bind (fun computedDigest ->
            if computedDigest <> aad.ReleaseGridDigest then
                Error(RoomError.DigestMismatch("releaseGridDigest", computedDigest.Value, aad.ReleaseGridDigest.Value))
            else
                seal authorityPublicKey binding aad plaintext)

    /// Seal `plaintext` asynchronously (using browser `globalThis.crypto.subtle` WebCrypto on Fable hosts).
    let sealAsync
        (authorityPublicKey: byte[])
        (binding: RoomKeyBinding)
        (aad: RoomAad)
        (plaintext: byte[])
        : Async<Result<RoomEnvelope, RoomError>> =
        async {
            if isNull plaintext then
                return Error(RoomError.InvalidFormat "submission plaintext bytes are null")
            else
                let! keyRes = verifyKeyBindingAsync authorityPublicKey binding

                match keyRes with
                | Error e -> return Error e
                | Ok roomPk ->
                    match verifyAadAgainstBinding binding aad with
                    | Error e -> return Error e
                    | Ok() ->
                        match RoomCodec.hpkeInfoBytes binding.KeyId, RoomCodec.aadWireBytes aad with
                        | Error e, _
                        | _, Error e -> return Error e
                        | Ok infoBytes, Ok aadBytes ->
                            let! sealRes = Hpke.sealBaseAsync roomPk infoBytes aadBytes plaintext

                            match sealRes with
                            | Error e -> return Error e
                            | Ok(enc, ct) ->
                                return
                                    RoomCodec.validateEnvelope {
                                        FormatVersion = 1
                                        Suite = RoomCodec.SuiteId
                                        KeyId = binding.KeyId
                                        Aad = aad
                                        EncapsulatedKeyHex = RoomHelpers.toLowerHex enc
                                        CiphertextHex = RoomHelpers.toLowerHex ct
                                    }
        }

    let private checkEnvelopeClaims
        (binding: RoomKeyBinding)
        (expectedAad: RoomAad)
        (envelope: RoomEnvelope)
        : Result<byte[] * byte[] * byte[] * byte[], RoomError> =
        RoomCodec.validateEnvelope envelope
        |> Result.bind (fun validEnv ->
            if validEnv.KeyId <> binding.KeyId then
                Error(
                    RoomError.InvalidKey(
                        "envelope keyId '"
                        + validEnv.KeyId
                        + "' does not match room binding keyId '"
                        + binding.KeyId
                        + "'"
                    )
                )
            elif validEnv.Aad.RoomCompositionDigest <> expectedAad.RoomCompositionDigest then
                Error(
                    RoomError.DigestMismatch(
                        "roomCompositionDigest",
                        expectedAad.RoomCompositionDigest.Value,
                        validEnv.Aad.RoomCompositionDigest.Value
                    )
                )
            elif validEnv.Aad.ReleaseGridDigest <> expectedAad.ReleaseGridDigest then
                Error(
                    RoomError.DigestMismatch(
                        "releaseGridDigest",
                        expectedAad.ReleaseGridDigest.Value,
                        validEnv.Aad.ReleaseGridDigest.Value
                    )
                )
            elif validEnv.Aad.CohortSchemaDigest <> expectedAad.CohortSchemaDigest then
                Error(
                    RoomError.DigestMismatch(
                        "cohortSchemaDigest",
                        expectedAad.CohortSchemaDigest.Value,
                        validEnv.Aad.CohortSchemaDigest.Value
                    )
                )
            elif validEnv.Aad.Epoch <> expectedAad.Epoch then
                Error(RoomError.EpochOutOfRange(validEnv.Aad.Epoch, expectedAad.Epoch, expectedAad.Epoch))
            else
                verifyAadAgainstBinding binding expectedAad
                |> Result.bind (fun () ->
                    match
                        RoomHelpers.tryFromLowerHex validEnv.EncapsulatedKeyHex,
                        RoomHelpers.tryFromLowerHex validEnv.CiphertextHex
                    with
                    | Error e, _ -> Error(RoomError.InvalidKey e)
                    | _, Error e -> Error(RoomError.InvalidFormat e)
                    | Ok encBytes, Ok ctBytes ->
                        RoomCodec.hpkeInfoBytes binding.KeyId
                        |> Result.bind (fun infoBytes ->
                            RoomCodec.aadWireBytes expectedAad
                            |> Result.map (fun aadBytes -> encBytes, ctBytes, infoBytes, aadBytes))))

    /// Open a `RoomEnvelope` after verifying `binding`, matching `roomPrivateKey` to `binding.PublicKeyHex`, and enforcing `expectedAad`.
    let openEnvelope
        (authorityPublicKey: byte[])
        (binding: RoomKeyBinding)
        (roomPrivateKey: byte[])
        (expectedAad: RoomAad)
        (envelope: RoomEnvelope)
        : Result<byte[], RoomError> =
        verifyKeyBinding authorityPublicKey binding
        |> Result.bind (fun boundPk ->
            Hpke.publicKeyFromPrivate roomPrivateKey
            |> Result.bind (fun derivedPk ->
                if not (RoomHelpers.constantTimeEquals boundPk derivedPk) then
                    Error(RoomError.InvalidKey "roomPrivateKey does not correspond to binding.PublicKeyHex")
                else
                    checkEnvelopeClaims binding expectedAad envelope
                    |> Result.bind (fun (encBytes, ctBytes, infoBytes, aadBytes) ->
                        Hpke.openBase encBytes roomPrivateKey infoBytes aadBytes ctBytes)))

    /// Open a `RoomEnvelope` and decode the decrypted payload strictly as UTF-8 text.
    let openEnvelopeUtf8
        (authorityPublicKey: byte[])
        (binding: RoomKeyBinding)
        (roomPrivateKey: byte[])
        (expectedAad: RoomAad)
        (envelope: RoomEnvelope)
        : Result<string, RoomError> =
        openEnvelope authorityPublicKey binding roomPrivateKey expectedAad envelope
        |> Result.bind (fun bytes ->
            match RoomHelpers.tryDecodeUtf8Strict bytes with
            | Ok text -> Ok text
            | Error e -> Error(RoomError.InvalidFormat("decrypted room payload is not valid UTF-8: " + e)))

    /// Open a `RoomEnvelope` asynchronously (using browser `globalThis.crypto.subtle` WebCrypto on Fable hosts).
    let openEnvelopeAsync
        (authorityPublicKey: byte[])
        (binding: RoomKeyBinding)
        (roomPrivateKey: byte[])
        (expectedAad: RoomAad)
        (envelope: RoomEnvelope)
        : Async<Result<byte[], RoomError>> =
        async {
            let! keyRes = verifyKeyBindingAsync authorityPublicKey binding

            match keyRes with
            | Error e -> return Error e
            | Ok boundPk ->
                match checkEnvelopeClaims binding expectedAad envelope with
                | Error e -> return Error e
                | Ok(encBytes, ctBytes, infoBytes, aadBytes) ->
                    return! Hpke.openBaseWithPublicKeyAsync encBytes roomPrivateKey boundPk infoBytes aadBytes ctBytes
        }
