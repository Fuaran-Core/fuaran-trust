// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

namespace Fuaran.Trust.Room

open System
open Fuaran.Core

#if FABLE_COMPILER
open Fable.Core
#else
open System.Security.Cryptography
#endif

/// Cross-host RFC 9180 HPKE Base mode (`mode = 0x00`, `DHKEM(P-256, HKDF-SHA256)` `0x0010`, `HKDF-SHA256` `0x0001`,
/// `AES-256-GCM` `0x0002`) and `ECDSA-P256-SHA256` (IEEE P1363 64-byte `r || s`) authority signature primitives over
/// `.NET 10` `System.Security.Cryptography`, `Fable / Node` `node:crypto`, and browser `SubtleCrypto`.
[<RequireQualifiedAccess>]
module Hpke =

    /// RFC 9180 HPKE Base mode identifier (`0x00`).
    [<Literal>]
    let ModeBase = 0x00uy

    /// RFC 9180 `DHKEM(P-256, HKDF-SHA256)` identifier (`0x0010`).
    [<Literal>]
    let KemIdP256HkdfSha256 = 0x0010us

    /// RFC 9180 `HKDF-SHA256` identifier (`0x0001`).
    [<Literal>]
    let KdfIdHkdfSha256 = 0x0001us

    /// RFC 9180 `AES-256-GCM` identifier (`0x0002`).
    [<Literal>]
    let AeadIdAes256Gcm = 0x0002us

    /// `Nh = 32` bytes (`SHA-256` digest size).
    [<Literal>]
    let Nh = 32

    /// `Nsecret = 32` bytes (`DHKEM(P-256, HKDF-SHA256)` shared secret length).
    [<Literal>]
    let Nsecret = 32

    /// `Nenc = 65` bytes (uncompressed SEC1 P-256 point `0x04 || X || Y`).
    [<Literal>]
    let Nenc = 65

    /// `Nsk = 32` bytes (big-endian P-256 private scalar).
    [<Literal>]
    let Nsk = 32

    /// `Nk = 32` bytes (`AES-256-GCM` key length).
    [<Literal>]
    let Nk = 32

    /// `Nn = 12` bytes (`AES-256-GCM` nonce length).
    [<Literal>]
    let Nn = 12

    /// `Nt = 16` bytes (`AES-256-GCM` authentication tag length).
    [<Literal>]
    let Nt = 16

    // "HPKE-v1" in ASCII
    let private hpkeVersionLabel = [| 0x48uy; 0x50uy; 0x4Buy; 0x45uy; 0x2Duy; 0x76uy; 0x31uy |]

    // "KEM" || I2OSP(0x0010, 2)
    let private kemSuiteId = [| 0x4Buy; 0x45uy; 0x4Duy; 0x00uy; 0x10uy |]

    // "HPKE" || I2OSP(0x0010, 2) || I2OSP(0x0001, 2) || I2OSP(0x0002, 2)
    let private hpkeSuiteId = [|
        0x48uy
        0x50uy
        0x4Buy
        0x45uy
        0x00uy
        0x10uy
        0x00uy
        0x01uy
        0x00uy
        0x02uy
    |]

    let private asciiBytes (s: string) : byte[] =
        Array.init s.Length (fun i -> byte (int s.[i] &&& 0x7F))

    let private i2osp2 (value: int) : byte[] = [| byte ((value >>> 8) &&& 0xFF); byte (value &&& 0xFF) |]

    // ─────────────────────────────────────────────────────────────────────
    // NIST P-256 curve parameters and fail-closed point/scalar validation
    // ─────────────────────────────────────────────────────────────────────

    let private bigIntOfUnsignedBe (bytes: byte[]) : bigint =
        let mutable acc = 0I

        for i = 0 to bytes.Length - 1 do
            acc <- acc * 256I + bigint (int bytes.[i])

        acc

    let private parseConstHex (hex: string) : bigint =
        match RoomHelpers.tryFromLowerHex hex with
        | Ok bytes -> bigIntOfUnsignedBe bytes
        | Error e -> failwith e

    let private p256FieldPrime =
        parseConstHex "ffffffff00000001000000000000000000000000ffffffffffffffffffffffff"

    let private p256CoeffA = p256FieldPrime - 3I

    let private p256CoeffB =
        parseConstHex "5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b"

    let private p256Order =
        parseConstHex "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551"

    /// Validate that `publicKey` is a 65-byte uncompressed SEC1 point (`0x04 || X || Y`) lying strictly on NIST P-256.
    let validatePublicKey (publicKey: byte[]) : Result<byte[], RoomError> =
        if isNull publicKey || publicKey.Length <> Nenc then
            Error(RoomError.InvalidKey "P-256 public key must be 65 bytes (uncompressed SEC1 0x04 || X || Y)")
        elif publicKey.[0] <> 0x04uy then
            Error(RoomError.InvalidKey "P-256 public key must carry uncompressed SEC1 prefix 0x04")
        else
            let x = bigIntOfUnsignedBe (Array.sub publicKey 1 32)
            let y = bigIntOfUnsignedBe (Array.sub publicKey 33 32)

            if x < 0I || x >= p256FieldPrime || y < 0I || y >= p256FieldPrime then
                Error(RoomError.InvalidKey "P-256 public key coordinate exceeds field prime p")
            else
                let lhs = (y * y) % p256FieldPrime
                let x2 = (x * x) % p256FieldPrime
                let x3 = (x2 * x) % p256FieldPrime
                let ax = (p256CoeffA * x) % p256FieldPrime
                let rhs = (x3 + ax + p256CoeffB) % p256FieldPrime

                if lhs <> rhs then
                    Error(RoomError.InvalidKey "P-256 public key point does not lie on secp256r1")
                else
                    Ok publicKey

    /// Validate that `privateKey` is a 32-byte big-endian scalar strictly inside `[1, n - 1]`.
    let validatePrivateKey (privateKey: byte[]) : Result<byte[], RoomError> =
        if isNull privateKey || privateKey.Length <> Nsk then
            Error(RoomError.InvalidKey "P-256 private key must be 32 bytes")
        else
            let d = bigIntOfUnsignedBe privateKey

            if d < 1I || d >= p256Order then
                Error(RoomError.InvalidKey "P-256 private key scalar must lie in [1, n - 1]")
            else
                Ok privateKey

    let private isAllZero (bytes: byte[]) : bool =
        let mutable allZero = true

        for i = 0 to bytes.Length - 1 do
            if bytes.[i] <> 0uy then
                allZero <- false

        allZero

    // ─────────────────────────────────────────────────────────────────────
    // Host-bound cryptographic primitives (.NET 10 vs Fable Node + WebCrypto)
    // ─────────────────────────────────────────────────────────────────────

#if FABLE_COMPILER
    [<Emit("""(() => {
        const c = globalThis.process && globalThis.process.getBuiltinModule ? globalThis.process.getBuiltinModule('node:crypto') : undefined;
        if (!c) return undefined;
        return Uint8Array.from(c.createHmac('sha256', Buffer.from($0)).update(Buffer.from($1)).digest());
    })()""")>]
    let private jsNodeHmacSha256 (_key: byte[]) (_msg: byte[]) : byte[] option = jsNative

    let private pureHmacSha256 (key: byte[]) (message: byte[]) : byte[] =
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

        let inner = Hash.sha256Bytes (RoomHelpers.concatBytes [ ipad; message ])
        Hash.sha256Bytes (RoomHelpers.concatBytes [ opad; inner ])

    let hmacSha256 (key: byte[]) (message: byte[]) : byte[] =
        match jsNodeHmacSha256 key message with
        | Some digest -> digest
        | None -> pureHmacSha256 key message

    [<Emit("""(() => {
        try {
            const c = globalThis.process && globalThis.process.getBuiltinModule ? globalThis.process.getBuiltinModule('node:crypto') : undefined;
            if (!c) return undefined;
            const ecdh = c.createECDH('prime256v1');
            ecdh.generateKeys();
            const rawPriv = Uint8Array.from(ecdh.getPrivateKey());
            const priv = new Uint8Array(32);
            priv.set(rawPriv, 32 - rawPriv.length);
            const pub = Uint8Array.from(ecdh.getPublicKey(null, 'uncompressed'));
            return [priv, pub];
        } catch (_) {
            return undefined;
        }
    })()""")>]
    let private jsNodeGenerateP256 () : (byte[] * byte[]) option = jsNative

    [<Emit("""(() => {
        try {
            const c = globalThis.process && globalThis.process.getBuiltinModule ? globalThis.process.getBuiltinModule('node:crypto') : undefined;
            if (!c) return undefined;
            const ecdh = c.createECDH('prime256v1');
            ecdh.setPrivateKey(Buffer.from($0));
            return Uint8Array.from(ecdh.getPublicKey(null, 'uncompressed'));
        } catch (_) {
            return undefined;
        }
    })()""")>]
    let private jsNodePublicFromPrivate (_sk: byte[]) : byte[] option = jsNative

    [<Emit("""(() => {
        try {
            const c = globalThis.process && globalThis.process.getBuiltinModule ? globalThis.process.getBuiltinModule('node:crypto') : undefined;
            if (!c) return undefined;
            const ecdh = c.createECDH('prime256v1');
            ecdh.setPrivateKey(Buffer.from($0));
            const rawZ = Uint8Array.from(ecdh.computeSecret(Buffer.from($1)));
            const z = new Uint8Array(32);
            z.set(rawZ, 32 - rawZ.length);
            return z;
        } catch (_) {
            return undefined;
        }
    })()""")>]
    let private jsNodeDh (_sk: byte[]) (_pk: byte[]) : byte[] option = jsNative

    [<Emit("""(() => {
        try {
            const c = globalThis.process && globalThis.process.getBuiltinModule ? globalThis.process.getBuiltinModule('node:crypto') : undefined;
            if (!c) return undefined;
            const cipher = c.createCipheriv('aes-256-gcm', Buffer.from($0), Buffer.from($1), { authTagLength: 16 });
            cipher.setAAD(Buffer.from($2));
            const enc1 = cipher.update(Buffer.from($3));
            const enc2 = cipher.final();
            const tag = cipher.getAuthTag();
            return Uint8Array.from(Buffer.concat([enc1, enc2, tag]));
        } catch (_) {
            return undefined;
        }
    })()""")>]
    let private jsNodeAes256GcmSeal (_key: byte[]) (_nonce: byte[]) (_aad: byte[]) (_pt: byte[]) : byte[] option =
        jsNative

    [<Emit("""(() => {
        try {
            const c = globalThis.process && globalThis.process.getBuiltinModule ? globalThis.process.getBuiltinModule('node:crypto') : undefined;
            if (!c) return undefined;
            const ctBuf = Buffer.from($3);
            if (ctBuf.length < 16) return undefined;
            const body = ctBuf.subarray(0, ctBuf.length - 16);
            const tag = ctBuf.subarray(ctBuf.length - 16);
            const decipher = c.createDecipheriv('aes-256-gcm', Buffer.from($0), Buffer.from($1), { authTagLength: 16 });
            decipher.setAAD(Buffer.from($2));
            decipher.setAuthTag(tag);
            const dec1 = decipher.update(body);
            const dec2 = decipher.final();
            return Uint8Array.from(Buffer.concat([dec1, dec2]));
        } catch (_) {
            return undefined;
        }
    })()""")>]
    let private jsNodeAes256GcmOpen (_key: byte[]) (_nonce: byte[]) (_aad: byte[]) (_ct: byte[]) : byte[] option =
        jsNative

    [<Emit("""(() => {
        try {
            const c = globalThis.process && globalThis.process.getBuiltinModule ? globalThis.process.getBuiltinModule('node:crypto') : undefined;
            if (!c) return undefined;
            const ecdh = c.createECDH('prime256v1');
            ecdh.setPrivateKey(Buffer.from($0));
            const pub = ecdh.getPublicKey(null, 'uncompressed');
            const toB64Url = (b) => Buffer.from(b).toString('base64url');
            const privKey = c.createPrivateKey({
                key: {
                    kty: 'EC',
                    crv: 'P-256',
                    x: toB64Url(pub.subarray(1, 33)),
                    y: toB64Url(pub.subarray(33, 65)),
                    d: toB64Url($0)
                },
                format: 'jwk'
            });
            const sig = c.sign('sha256', Buffer.from($1), { key: privKey, dsaEncoding: 'ieee-p1363' });
            return Uint8Array.from(sig);
        } catch (_) {
            return undefined;
        }
    })()""")>]
    let private jsNodeEcdsaSign (_sk: byte[]) (_msg: byte[]) : byte[] option = jsNative

    [<Emit("""(() => {
        try {
            const c = globalThis.process && globalThis.process.getBuiltinModule ? globalThis.process.getBuiltinModule('node:crypto') : undefined;
            if (!c) return undefined;
            const pub = Buffer.from($0);
            const toB64Url = (b) => Buffer.from(b).toString('base64url');
            const pubKey = c.createPublicKey({
                key: {
                    kty: 'EC',
                    crv: 'P-256',
                    x: toB64Url(pub.subarray(1, 33)),
                    y: toB64Url(pub.subarray(33, 65))
                },
                format: 'jwk'
            });
            return c.verify('sha256', Buffer.from($1), { key: pubKey, dsaEncoding: 'ieee-p1363' }, Buffer.from($2));
        } catch (_) {
            return false;
        }
    })()""")>]
    let private jsNodeEcdsaVerify (_pk: byte[]) (_msg: byte[]) (_sig: byte[]) : bool = jsNative

    let generateKeyPair () : Result<HpkeKeyPair, RoomError> =
        match jsNodeGenerateP256 () with
        | Some(sk, pk) ->
            validatePrivateKey sk
            |> Result.bind (fun validSk ->
                validatePublicKey pk
                |> Result.map (fun validPk -> {
                    PrivateKey = validSk
                    PublicKey = validPk
                }))
        | None ->
            Error(
                RoomError.CryptoFailure
                    "synchronous P-256 key generation requires node:crypto; use WebCrypto async APIs in pure browser hosts"
            )

    let publicKeyFromPrivate (privateKey: byte[]) : Result<byte[], RoomError> =
        validatePrivateKey privateKey
        |> Result.bind (fun sk ->
            match jsNodePublicFromPrivate sk with
            | Some pk -> validatePublicKey pk
            | None ->
                Error(
                    RoomError.CryptoFailure
                        "synchronous P-256 scalar multiplication requires node:crypto; use WebCrypto async APIs in pure browser hosts"
                ))

    let dh (privateKey: byte[]) (publicKey: byte[]) : Result<byte[], RoomError> =
        validatePrivateKey privateKey
        |> Result.bind (fun sk ->
            validatePublicKey publicKey
            |> Result.bind (fun pk ->
                match jsNodeDh sk pk with
                | None -> Error(RoomError.CryptoFailure "P-256 ECDH key agreement failed")
                | Some z ->
                    if z.Length <> 32 || isAllZero z then
                        Error(RoomError.CryptoFailure "P-256 ECDH produced invalid shared secret")
                    else
                        Ok z))

    let aes256GcmSeal (key: byte[]) (nonce: byte[]) (aad: byte[]) (plaintext: byte[]) : Result<byte[], RoomError> =
        if isNull key || key.Length <> Nk then
            Error(RoomError.InvalidKey "AES-256-GCM key must be 32 bytes")
        elif isNull nonce || nonce.Length <> Nn then
            Error(RoomError.InvalidFormat "AES-256-GCM nonce must be 12 bytes")
        else
            match jsNodeAes256GcmSeal key nonce aad plaintext with
            | Some ct -> Ok ct
            | None -> Error(RoomError.CryptoFailure "AES-256-GCM seal failed")

    let aes256GcmOpen
        (key: byte[])
        (nonce: byte[])
        (aad: byte[])
        (ciphertextWithTag: byte[])
        : Result<byte[], RoomError> =
        if isNull key || key.Length <> Nk then
            Error(RoomError.InvalidKey "AES-256-GCM key must be 32 bytes")
        elif isNull nonce || nonce.Length <> Nn then
            Error(RoomError.InvalidFormat "AES-256-GCM nonce must be 12 bytes")
        elif isNull ciphertextWithTag || ciphertextWithTag.Length < Nt then
            Error(RoomError.DecryptionFailed "AES-256-GCM ciphertext shorter than 16-byte authentication tag")
        else
            match jsNodeAes256GcmOpen key nonce aad ciphertextWithTag with
            | Some pt -> Ok pt
            | None -> Error(RoomError.DecryptionFailed "AES-256-GCM authentication tag verification failed")

    let ecdsaP256Sign (privateKey: byte[]) (message: byte[]) : Result<byte[], RoomError> =
        validatePrivateKey privateKey
        |> Result.bind (fun sk ->
            match jsNodeEcdsaSign sk message with
            | Some sigBytes when sigBytes.Length = 64 -> Ok sigBytes
            | _ -> Error(RoomError.CryptoFailure "ECDSA-P256-SHA256 signing failed"))

    let ecdsaP256Verify (publicKey: byte[]) (message: byte[]) (signature: byte[]) : Result<bool, RoomError> =
        validatePublicKey publicKey
        |> Result.map (fun pk ->
            if isNull signature || signature.Length <> 64 then
                false
            else
                jsNodeEcdsaVerify pk message signature)
#else
    let hmacSha256 (key: byte[]) (message: byte[]) : byte[] = HMACSHA256.HashData(key, message)

    let private exportPublicKeyUncompressed (ec: ECDiffieHellman) : byte[] =
        let p = ec.ExportParameters false
        let out = Array.zeroCreate<byte> Nenc
        out.[0] <- 0x04uy
        Array.blit p.Q.X 0 out 1 32
        Array.blit p.Q.Y 0 out 33 32
        out

    let private ecParamsFromPublic (pk: byte[]) : ECParameters =
        let mutable p = ECParameters()
        p.Curve <- ECCurve.NamedCurves.nistP256
        let mutable q = ECPoint()
        q.X <- Array.sub pk 1 32
        q.Y <- Array.sub pk 33 32
        p.Q <- q
        p

    let private ecParamsFromPrivate (sk: byte[]) : ECParameters =
        let mutable p = ECParameters()
        p.Curve <- ECCurve.NamedCurves.nistP256
        p.D <- Array.copy sk
        p

    let generateKeyPair () : Result<HpkeKeyPair, RoomError> =
        try
            use ec = ECDiffieHellman.Create ECCurve.NamedCurves.nistP256
            let p = ec.ExportParameters true
            let pk = exportPublicKeyUncompressed ec

            validatePrivateKey p.D
            |> Result.bind (fun validSk ->
                validatePublicKey pk
                |> Result.map (fun validPk -> {
                    PrivateKey = validSk
                    PublicKey = validPk
                }))
        with ex ->
            Error(RoomError.CryptoFailure("P-256 key generation failed: " + ex.Message))

    let publicKeyFromPrivate (privateKey: byte[]) : Result<byte[], RoomError> =
        validatePrivateKey privateKey
        |> Result.bind (fun sk ->
            try
                use ec = ECDiffieHellman.Create(ecParamsFromPrivate sk)
                validatePublicKey (exportPublicKeyUncompressed ec)
            with ex ->
                Error(RoomError.CryptoFailure("P-256 public key derivation failed: " + ex.Message)))

    let dh (privateKey: byte[]) (publicKey: byte[]) : Result<byte[], RoomError> =
        validatePrivateKey privateKey
        |> Result.bind (fun sk ->
            validatePublicKey publicKey
            |> Result.bind (fun pk ->
                try
                    use selfEc = ECDiffieHellman.Create(ecParamsFromPrivate sk)
                    use peerEc = ECDiffieHellman.Create(ecParamsFromPublic pk)
                    let z = selfEc.DeriveRawSecretAgreement peerEc.PublicKey

                    if isNull z || z.Length <> 32 || isAllZero z then
                        Error(RoomError.CryptoFailure "P-256 ECDH produced invalid shared secret")
                    else
                        Ok z
                with ex ->
                    Error(RoomError.CryptoFailure("P-256 ECDH failed: " + ex.Message))))

    let aes256GcmSeal (key: byte[]) (nonce: byte[]) (aad: byte[]) (plaintext: byte[]) : Result<byte[], RoomError> =
        if isNull key || key.Length <> Nk then
            Error(RoomError.InvalidKey "AES-256-GCM key must be 32 bytes")
        elif isNull nonce || nonce.Length <> Nn then
            Error(RoomError.InvalidFormat "AES-256-GCM nonce must be 12 bytes")
        else
            try
                use aes = new AesGcm(key, Nt)
                let ct = Array.zeroCreate<byte> plaintext.Length
                let tag = Array.zeroCreate<byte> Nt
                aes.Encrypt(nonce, plaintext, ct, tag, aad)
                Ok(RoomHelpers.concatBytes [ ct; tag ])
            with ex ->
                Error(RoomError.CryptoFailure("AES-256-GCM seal failed: " + ex.Message))

    let aes256GcmOpen
        (key: byte[])
        (nonce: byte[])
        (aad: byte[])
        (ciphertextWithTag: byte[])
        : Result<byte[], RoomError> =
        if isNull key || key.Length <> Nk then
            Error(RoomError.InvalidKey "AES-256-GCM key must be 32 bytes")
        elif isNull nonce || nonce.Length <> Nn then
            Error(RoomError.InvalidFormat "AES-256-GCM nonce must be 12 bytes")
        elif isNull ciphertextWithTag || ciphertextWithTag.Length < Nt then
            Error(RoomError.DecryptionFailed "AES-256-GCM ciphertext shorter than 16-byte authentication tag")
        else
            try
                let bodyLen = ciphertextWithTag.Length - Nt
                let body = Array.sub ciphertextWithTag 0 bodyLen
                let tag = Array.sub ciphertextWithTag bodyLen Nt
                let pt = Array.zeroCreate<byte> bodyLen
                use aes = new AesGcm(key, Nt)
                aes.Decrypt(nonce, body, tag, pt, aad)
                Ok pt
            with
            | :? AuthenticationTagMismatchException
            | :? CryptographicException ->
                Error(RoomError.DecryptionFailed "AES-256-GCM authentication tag verification failed")

    let ecdsaP256Sign (privateKey: byte[]) (message: byte[]) : Result<byte[], RoomError> =
        validatePrivateKey privateKey
        |> Result.bind (fun sk ->
            try
                use dsa = ECDsa.Create(ecParamsFromPrivate sk)

                let sigBytes =
                    dsa.SignData(
                        message,
                        HashAlgorithmName.SHA256,
                        DSASignatureFormat.IeeeP1363FixedFieldConcatenation
                    )

                Ok sigBytes
            with ex ->
                Error(RoomError.CryptoFailure("ECDSA-P256-SHA256 signing failed: " + ex.Message)))

    let ecdsaP256Verify (publicKey: byte[]) (message: byte[]) (signature: byte[]) : Result<bool, RoomError> =
        validatePublicKey publicKey
        |> Result.map (fun pk ->
            if isNull signature || signature.Length <> 64 then
                false
            else
                try
                    use dsa = ECDsa.Create(ecParamsFromPublic pk)

                    dsa.VerifyData(
                        message,
                        signature,
                        HashAlgorithmName.SHA256,
                        DSASignatureFormat.IeeeP1363FixedFieldConcatenation
                    )
                with _ ->
                    false)
#endif

    // ─────────────────────────────────────────────────────────────────────
    // Shared RFC 9180 §4, §5.1, §7.1.3 KDF and Base-mode schedule
    // ─────────────────────────────────────────────────────────────────────

    let private labeledExtractWith (suiteId: byte[]) (salt: byte[]) (label: string) (ikm: byte[]) : byte[] =
        let effectiveSalt =
            if isNull salt || salt.Length = 0 then
                Array.zeroCreate<byte> Nh
            else
                salt

        let labeledIkm =
            RoomHelpers.concatBytes [ hpkeVersionLabel; suiteId; asciiBytes label; ikm ]

        hmacSha256 effectiveSalt labeledIkm

    let private labeledExpandWith
        (suiteId: byte[])
        (prk: byte[])
        (label: string)
        (info: byte[])
        (length: int)
        : Result<byte[], RoomError> =
        if length < 0 || length > 255 * Nh then
            Error(RoomError.InvalidFormat "HKDF LabeledExpand length out of bounds")
        elif length = 0 then
            Ok [||]
        else
            let labeledInfo =
                RoomHelpers.concatBytes [ i2osp2 length; hpkeVersionLabel; suiteId; asciiBytes label; info ]

            let blocks = (length + Nh - 1) / Nh
            let out = Array.zeroCreate<byte> length
            let mutable prev = [||]
            let mutable written = 0

            for i = 1 to blocks do
                let blockInput = RoomHelpers.concatBytes [ prev; labeledInfo; [| byte i |] ]
                let t = hmacSha256 prk blockInput
                let toCopy = min Nh (length - written)
                Array.blit t 0 out written toCopy
                written <- written + toCopy
                prev <- t

            Ok out

    /// RFC 9180 `LabeledExtract` under the outer HPKE suite (`HPKE || 0x0010 || 0x0001 || 0x0002`).
    let labeledExtract (salt: byte[]) (label: string) (ikm: byte[]) : byte[] =
        labeledExtractWith hpkeSuiteId salt label ikm

    /// RFC 9180 `LabeledExpand` under the outer HPKE suite (`HPKE || 0x0010 || 0x0001 || 0x0002`).
    let labeledExpand (prk: byte[]) (label: string) (info: byte[]) (length: int) : Result<byte[], RoomError> =
        labeledExpandWith hpkeSuiteId prk label info length

    /// RFC 9180 §7.1.3 deterministic `DeriveKeyPair(ikm)` for `DHKEM(P-256, HKDF-SHA256)`.
    let deriveKeyPair (ikm: byte[]) : Result<HpkeKeyPair, RoomError> =
        if isNull ikm || ikm.Length < Nsk then
            Error(RoomError.InvalidKey "DHKEM(P-256) DeriveKeyPair requires at least 32 bytes of ikm")
        else
            let dkpPrk = labeledExtractWith kemSuiteId [||] "dkp_prk" ikm

            let rec sample counter =
                if counter > 255 then
                    Error(RoomError.CryptoFailure "DHKEM(P-256) DeriveKeyPair exceeded 256 rejection-sampling trials")
                else
                    match labeledExpandWith kemSuiteId dkpPrk "candidate" [| byte counter |] Nsk with
                    | Error e -> Error e
                    | Ok cand ->
                        let d = bigIntOfUnsignedBe cand

                        if d >= 1I && d < p256Order then
                            publicKeyFromPrivate cand
                            |> Result.map (fun pk -> { PrivateKey = cand; PublicKey = pk })
                        else
                            sample (counter + 1)

            sample 0

    let internal extractAndExpandKem (enc: byte[]) (pkR: byte[]) (dhSecret: byte[]) : Result<byte[], RoomError> =
        let kemContext = RoomHelpers.concatBytes [ enc; pkR ]
        let eaePrk = labeledExtractWith kemSuiteId [||] "eae_prk" dhSecret
        labeledExpandWith kemSuiteId eaePrk "shared_secret" kemContext Nsecret

    /// RFC 9180 §4.1 deterministic `Encap` given an explicit ephemeral keypair `(skE, pkE)`.
    let encapWithEphemeral (ephemeral: HpkeKeyPair) (recipientPublicKey: byte[]) : Result<byte[] * byte[], RoomError> =
        validatePublicKey ephemeral.PublicKey
        |> Result.bind (fun enc ->
            dh ephemeral.PrivateKey recipientPublicKey
            |> Result.bind (fun dhSecret ->
                extractAndExpandKem enc recipientPublicKey dhSecret
                |> Result.map (fun sharedSecret -> sharedSecret, enc)))

    /// RFC 9180 §4.1 randomized `Encap(pkR)` returning `(sharedSecret, enc)`.
    let encap (recipientPublicKey: byte[]) : Result<byte[] * byte[], RoomError> =
        generateKeyPair ()
        |> Result.bind (fun eph -> encapWithEphemeral eph recipientPublicKey)

    /// RFC 9180 §4.1 `Decap(enc, skR)` returning `sharedSecret`.
    let decap (enc: byte[]) (recipientPrivateKey: byte[]) : Result<byte[], RoomError> =
        publicKeyFromPrivate recipientPrivateKey
        |> Result.bind (fun pkR ->
            dh recipientPrivateKey enc
            |> Result.bind (fun dhSecret -> extractAndExpandKem enc pkR dhSecret))

    /// RFC 9180 §5.1 Base-mode `KeySchedule(mode = 0x00, shared_secret, info)` returning `(key, baseNonce, exporterSecret)`.
    let keyScheduleBase (sharedSecret: byte[]) (info: byte[]) : Result<byte[] * byte[] * byte[], RoomError> =
        if isNull sharedSecret || sharedSecret.Length <> Nsecret then
            Error(RoomError.InvalidKey "HPKE shared_secret must be 32 bytes")
        else
            let safeInfo = if isNull info then [||] else info
            let pskIdHash = labeledExtractWith hpkeSuiteId [||] "psk_id_hash" [||]
            let infoHash = labeledExtractWith hpkeSuiteId [||] "info_hash" safeInfo

            let ksContext = RoomHelpers.concatBytes [ [| ModeBase |]; pskIdHash; infoHash ]

            let secret = labeledExtractWith hpkeSuiteId sharedSecret "secret" [||]

            labeledExpandWith hpkeSuiteId secret "key" ksContext Nk
            |> Result.bind (fun key ->
                labeledExpandWith hpkeSuiteId secret "base_nonce" ksContext Nn
                |> Result.bind (fun baseNonce ->
                    labeledExpandWith hpkeSuiteId secret "exp" ksContext Nh
                    |> Result.map (fun exp -> key, baseNonce, exp)))

    /// RFC 9180 §5.2 `ComputeNonce(base_nonce, seq)` for sequence number `seq >= 0`.
    let computeNonce (baseNonce: byte[]) (seqNum: uint64) : Result<byte[], RoomError> =
        if isNull baseNonce || baseNonce.Length <> Nn then
            Error(RoomError.InvalidFormat "HPKE base_nonce must be 12 bytes")
        else
            let nonce = Array.copy baseNonce

            for i = 0 to 7 do
                let shift = (7 - i) * 8
                let seqByte = byte ((seqNum >>> shift) &&& 0xFFUL)
                nonce.[4 + i] <- nonce.[4 + i] ^^^ seqByte

            Ok nonce

    /// Deterministic single-shot RFC 9180 §6.1 `SealBase` using an explicit ephemeral keypair (for RFC / corpus KAT vectors).
    let sealBaseDeterministic
        (ephemeral: HpkeKeyPair)
        (recipientPublicKey: byte[])
        (info: byte[])
        (aad: byte[])
        (plaintext: byte[])
        : Result<byte[] * byte[], RoomError> =
        encapWithEphemeral ephemeral recipientPublicKey
        |> Result.bind (fun (sharedSecret, enc) ->
            keyScheduleBase sharedSecret info
            |> Result.bind (fun (key, baseNonce, _) ->
                computeNonce baseNonce 0UL
                |> Result.bind (fun nonce -> aes256GcmSeal key nonce aad plaintext |> Result.map (fun ct -> enc, ct))))

    /// Randomized single-shot RFC 9180 §6.1 `SealBase(pkR, info, aad, pt)` returning `(enc, ct)`.
    let sealBase
        (recipientPublicKey: byte[])
        (info: byte[])
        (aad: byte[])
        (plaintext: byte[])
        : Result<byte[] * byte[], RoomError> =
        generateKeyPair ()
        |> Result.bind (fun eph -> sealBaseDeterministic eph recipientPublicKey info aad plaintext)

    /// Single-shot RFC 9180 §6.1 `OpenBase(enc, skR, info, aad, ct)` returning decrypted `plaintext`.
    let openBase
        (enc: byte[])
        (recipientPrivateKey: byte[])
        (info: byte[])
        (aad: byte[])
        (ciphertextWithTag: byte[])
        : Result<byte[], RoomError> =
        decap enc recipientPrivateKey
        |> Result.bind (fun sharedSecret ->
            keyScheduleBase sharedSecret info
            |> Result.bind (fun (key, baseNonce, _) ->
                computeNonce baseNonce 0UL
                |> Result.bind (fun nonce -> aes256GcmOpen key nonce aad ciphertextWithTag)))

    // ─────────────────────────────────────────────────────────────────────
    // Browser-ready WebCrypto (`globalThis.crypto.subtle`) async surface
    // ─────────────────────────────────────────────────────────────────────

#if FABLE_COMPILER
    [<Emit("""((pk, msg, sig, onOk, onErr) => {
        (async () => {
            const subtle = globalThis.crypto && globalThis.crypto.subtle;
            if (!subtle) throw new Error('globalThis.crypto.subtle is unavailable');
            const key = await subtle.importKey('raw', pk, { name: 'ECDSA', namedCurve: 'P-256' }, false, ['verify']);
            const ok = await subtle.verify({ name: 'ECDSA', hash: 'SHA-256' }, key, sig, msg);
            onOk(!!ok);
        })().catch(e => onErr(String(e && e.message ? e.message : e)));
    })($0, $1, $2, $3, $4)""")>]
    let private jsWebCryptoVerifyEcdsa
        (_pk: byte[])
        (_msg: byte[])
        (_sig: byte[])
        (_onOk: bool -> unit)
        (_onErr: string -> unit)
        : unit =
        jsNative

    [<Emit("""((pkR, onOk, onErr) => {
        (async () => {
            const subtle = globalThis.crypto && globalThis.crypto.subtle;
            if (!subtle) throw new Error('globalThis.crypto.subtle is unavailable');
            const recipKey = await subtle.importKey('raw', pkR, { name: 'ECDH', namedCurve: 'P-256' }, false, []);
            const eph = await subtle.generateKey({ name: 'ECDH', namedCurve: 'P-256' }, true, ['deriveBits']);
            const enc = new Uint8Array(await subtle.exportKey('raw', eph.publicKey));
            const dh = new Uint8Array(await subtle.deriveBits({ name: 'ECDH', public: recipKey }, eph.privateKey, 256));
            onOk([enc, dh]);
        })().catch(e => onErr(String(e && e.message ? e.message : e)));
    })($0, $1, $2)""")>]
    let private jsWebCryptoEncapDh (_pkR: byte[]) (_onOk: (byte[] * byte[]) -> unit) (_onErr: string -> unit) : unit =
        jsNative

    [<Emit("""((keyBytes, nonce, aad, pt, onOk, onErr) => {
        (async () => {
            const subtle = globalThis.crypto && globalThis.crypto.subtle;
            if (!subtle) throw new Error('globalThis.crypto.subtle is unavailable');
            const key = await subtle.importKey('raw', keyBytes, { name: 'AES-GCM' }, false, ['encrypt']);
            const ct = new Uint8Array(await subtle.encrypt({ name: 'AES-GCM', iv: nonce, additionalData: aad, tagLength: 128 }, key, pt));
            onOk(ct);
        })().catch(e => onErr(String(e && e.message ? e.message : e)));
    })($0, $1, $2, $3, $4, $5)""")>]
    let private jsWebCryptoAesSeal
        (_key: byte[])
        (_nonce: byte[])
        (_aad: byte[])
        (_pt: byte[])
        (_onOk: byte[] -> unit)
        (_onErr: string -> unit)
        : unit =
        jsNative

    [<Emit("""((enc, skR, pkR, onOk, onErr) => {
        (async () => {
            const subtle = globalThis.crypto && globalThis.crypto.subtle;
            if (!subtle) throw new Error('globalThis.crypto.subtle is unavailable');
            const toB64Url = (u8) => {
                let bin = '';
                for (let i = 0; i < u8.length; i++) bin += String.fromCharCode(u8[i]);
                return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
            };
            const jwk = {
                kty: 'EC',
                crv: 'P-256',
                x: toB64Url(pkR.subarray(1, 33)),
                y: toB64Url(pkR.subarray(33, 65)),
                d: toB64Url(skR)
            };
            const privKey = await subtle.importKey('jwk', jwk, { name: 'ECDH', namedCurve: 'P-256' }, false, ['deriveBits']);
            const peerKey = await subtle.importKey('raw', enc, { name: 'ECDH', namedCurve: 'P-256' }, false, []);
            const dh = new Uint8Array(await subtle.deriveBits({ name: 'ECDH', public: peerKey }, privKey, 256));
            onOk(dh);
        })().catch(e => onErr(String(e && e.message ? e.message : e)));
    })($0, $1, $2, $3, $4)""")>]
    let private jsWebCryptoDecapDh
        (_enc: byte[])
        (_skR: byte[])
        (_pkR: byte[])
        (_onOk: byte[] -> unit)
        (_onErr: string -> unit)
        : unit =
        jsNative

    [<Emit("""((keyBytes, nonce, aad, ct, onOk, onErr) => {
        (async () => {
            const subtle = globalThis.crypto && globalThis.crypto.subtle;
            if (!subtle) throw new Error('globalThis.crypto.subtle is unavailable');
            const key = await subtle.importKey('raw', keyBytes, { name: 'AES-GCM' }, false, ['decrypt']);
            const pt = new Uint8Array(await subtle.decrypt({ name: 'AES-GCM', iv: nonce, additionalData: aad, tagLength: 128 }, key, ct));
            onOk(pt);
        })().catch(e => onErr(String(e && e.message ? e.message : e)));
    })($0, $1, $2, $3, $4, $5)""")>]
    let private jsWebCryptoAesOpen
        (_key: byte[])
        (_nonce: byte[])
        (_aad: byte[])
        (_ct: byte[])
        (_onOk: byte[] -> unit)
        (_onErr: string -> unit)
        : unit =
        jsNative

    /// Verify an `ECDSA-P256-SHA256` signature asynchronously via `globalThis.crypto.subtle` on Fable/browser hosts.
    let ecdsaP256VerifyAsync
        (publicKey: byte[])
        (message: byte[])
        (signature: byte[])
        : Async<Result<bool, RoomError>> =
        async {
            match validatePublicKey publicKey with
            | Error e -> return Error e
            | Ok pk ->
                if isNull signature || signature.Length <> 64 then
                    return Ok false
                else
                    return!
                        Async.FromContinuations(fun (cont, _, _) ->
                            jsWebCryptoVerifyEcdsa pk message signature (fun ok -> cont (Ok ok)) (fun _ ->
                                cont (Ok false)))
        }

    /// Seal an RFC 9180 Base-mode payload asynchronously via `globalThis.crypto.subtle` (zero `node:crypto` dependency).
    let sealBaseAsync
        (recipientPublicKey: byte[])
        (info: byte[])
        (aad: byte[])
        (plaintext: byte[])
        : Async<Result<byte[] * byte[], RoomError>> =
        async {
            match validatePublicKey recipientPublicKey with
            | Error e -> return Error e
            | Ok pkR ->
                let! dhRes =
                    Async.FromContinuations(fun (cont, _, _) ->
                        jsWebCryptoEncapDh pkR (fun pair -> cont (Ok pair)) (fun err ->
                            cont (Error(RoomError.CryptoFailure err))))

                match dhRes with
                | Error e -> return Error e
                | Ok(enc, dhSecret) ->
                    if dhSecret.Length <> 32 || isAllZero dhSecret then
                        return Error(RoomError.CryptoFailure "WebCrypto ECDH produced invalid shared secret")
                    else
                        // Use pure F# RFC 2104 HMAC-SHA256 for KDF so browser WebCrypto requires zero node:crypto import
                        let kemContext = RoomHelpers.concatBytes [ enc; pkR ]

                        let eaePrk =
                            pureHmacSha256
                                (Array.zeroCreate<byte> Nh)
                                (RoomHelpers.concatBytes [
                                    hpkeVersionLabel
                                    kemSuiteId
                                    asciiBytes "eae_prk"
                                    dhSecret
                                ])

                        let sharedInfo =
                            RoomHelpers.concatBytes [
                                i2osp2 Nsecret
                                hpkeVersionLabel
                                kemSuiteId
                                asciiBytes "shared_secret"
                                kemContext
                                [| 1uy |]
                            ]

                        let sharedSecret = pureHmacSha256 eaePrk sharedInfo

                        match keyScheduleBase sharedSecret info with
                        | Error e -> return Error e
                        | Ok(key, baseNonce, _) ->
                            match computeNonce baseNonce 0UL with
                            | Error e -> return Error e
                            | Ok nonce ->
                                let! ctRes =
                                    Async.FromContinuations(fun (cont, _, _) ->
                                        jsWebCryptoAesSeal key nonce aad plaintext (fun ct -> cont (Ok ct)) (fun err ->
                                            cont (Error(RoomError.CryptoFailure err))))

                                return ctRes |> Result.map (fun ct -> enc, ct)
        }

    /// Open an RFC 9180 Base-mode payload asynchronously via `globalThis.crypto.subtle` given recipient `(skR, pkR)`.
    let openBaseWithPublicKeyAsync
        (enc: byte[])
        (recipientPrivateKey: byte[])
        (recipientPublicKey: byte[])
        (info: byte[])
        (aad: byte[])
        (ciphertextWithTag: byte[])
        : Async<Result<byte[], RoomError>> =
        async {
            match
                validatePublicKey enc, validatePrivateKey recipientPrivateKey, validatePublicKey recipientPublicKey
            with
            | Error e, _, _
            | _, Error e, _
            | _, _, Error e -> return Error e
            | Ok validEnc, Ok skR, Ok pkR ->
                if isNull ciphertextWithTag || ciphertextWithTag.Length < Nt then
                    return Error(RoomError.DecryptionFailed "AES-256-GCM ciphertext shorter than 16-byte tag")
                else
                    let! dhRes =
                        Async.FromContinuations(fun (cont, _, _) ->
                            jsWebCryptoDecapDh validEnc skR pkR (fun dh -> cont (Ok dh)) (fun err ->
                                cont (Error(RoomError.CryptoFailure err))))

                    match dhRes with
                    | Error e -> return Error e
                    | Ok dhSecret ->
                        if dhSecret.Length <> 32 || isAllZero dhSecret then
                            return Error(RoomError.CryptoFailure "WebCrypto ECDH produced invalid shared secret")
                        else
                            match extractAndExpandKem validEnc pkR dhSecret with
                            | Error e -> return Error e
                            | Ok sharedSecret ->
                                match keyScheduleBase sharedSecret info with
                                | Error e -> return Error e
                                | Ok(key, baseNonce, _) ->
                                    match computeNonce baseNonce 0UL with
                                    | Error e -> return Error e
                                    | Ok nonce ->
                                        return!
                                            Async.FromContinuations(fun (cont, _, _) ->
                                                jsWebCryptoAesOpen
                                                    key
                                                    nonce
                                                    aad
                                                    ciphertextWithTag
                                                    (fun pt -> cont (Ok pt))
                                                    (fun _ ->
                                                        cont (
                                                            Error(
                                                                RoomError.DecryptionFailed
                                                                    "AES-256-GCM authentication tag verification failed"
                                                            )
                                                        )))
        }
#else
    /// Verify an `ECDSA-P256-SHA256` signature asynchronously.
    let ecdsaP256VerifyAsync
        (publicKey: byte[])
        (message: byte[])
        (signature: byte[])
        : Async<Result<bool, RoomError>> =
        async { return ecdsaP256Verify publicKey message signature }

    /// Seal an RFC 9180 Base-mode payload asynchronously.
    let sealBaseAsync
        (recipientPublicKey: byte[])
        (info: byte[])
        (aad: byte[])
        (plaintext: byte[])
        : Async<Result<byte[] * byte[], RoomError>> =
        async { return sealBase recipientPublicKey info aad plaintext }

    /// Open an RFC 9180 Base-mode payload asynchronously given recipient `(skR, pkR)`.
    let openBaseWithPublicKeyAsync
        (enc: byte[])
        (recipientPrivateKey: byte[])
        (recipientPublicKey: byte[])
        (info: byte[])
        (aad: byte[])
        (ciphertextWithTag: byte[])
        : Async<Result<byte[], RoomError>> =
        async {
            match validatePublicKey recipientPublicKey with
            | Error e -> return Error e
            | Ok expectedPk ->
                match publicKeyFromPrivate recipientPrivateKey with
                | Error e -> return Error e
                | Ok actualPk ->
                    if not (RoomHelpers.constantTimeEquals expectedPk actualPk) then
                        return Error(RoomError.InvalidKey "recipientPublicKey does not match recipientPrivateKey")
                    else
                        return openBase enc recipientPrivateKey info aad ciphertextWithTag
        }
#endif
