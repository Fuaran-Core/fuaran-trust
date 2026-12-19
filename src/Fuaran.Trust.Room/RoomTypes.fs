// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

namespace Fuaran.Trust.Room

open System
open Fuaran.Core

/// Package-internal UTF-16 ordinal ordering, strict UTF-8 token checks, and lowercase hexadecimal codecs.
module internal RoomHelpers =

    [<Literal>]
    let MinSafeJsonInteger = -9007199254740991L

    [<Literal>]
    let MaxSafeJsonInteger = 9007199254740991L

    let compareOrdinal (left: string) (right: string) : int =
        let a = if isNull left then "" else left
        let b = if isNull right then "" else right
        let minLen = min a.Length b.Length
        let mutable i = 0
        let mutable diff = 0

        while i < minLen && diff = 0 do
            diff <- compare (int a.[i]) (int b.[i])
            i <- i + 1

        if diff <> 0 then diff else compare a.Length b.Length

    let sortOrdinal (items: string list) : string list = items |> List.sortWith compareOrdinal

    let hasIllFormedUtf16 (text: string) : bool =
        not (isNull text) && (Hash.firstIllFormedUnit text).IsSome

    let isValidToken (text: string) : bool =
        not (isNull text) && text.Length > 0 && not (hasIllFormedUtf16 text)

    let isLowerHexChar (c: char) : bool =
        (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')

    let isLowerHexOfLength (expectedChars: int) (s: string) : bool =
        not (isNull s) && s.Length = expectedChars && s |> Seq.forall isLowerHexChar

    let private hexChars = "0123456789abcdef"

    let toLowerHex (bytes: byte[]) : string =
        if isNull bytes || bytes.Length = 0 then
            ""
        else
            let n = bytes.Length
            let chars = Array.zeroCreate<char> (n * 2)

            for i = 0 to n - 1 do
                let b = int bytes.[i]
                chars.[i * 2] <- hexChars.[b >>> 4]
                chars.[i * 2 + 1] <- hexChars.[b &&& 0x0F]

            String chars

    let private tryNibble (c: char) : int =
        if c >= '0' && c <= '9' then int c - int '0'
        elif c >= 'a' && c <= 'f' then 10 + (int c - int 'a')
        else -1

    let tryFromLowerHex (hex: string) : Result<byte[], string> =
        if isNull hex then
            Error "hex string is null"
        elif hex.Length % 2 <> 0 then
            Error "hex string must have even length"
        else
            let byteLen = hex.Length / 2
            let out = Array.zeroCreate<byte> byteLen
            let mutable i = 0
            let mutable badAt = -1

            while i < byteLen && badAt < 0 do
                let hi = tryNibble hex.[i * 2]
                let lo = tryNibble hex.[i * 2 + 1]

                if hi < 0 || lo < 0 then
                    badAt <- i * 2
                else
                    out.[i] <- byte ((hi <<< 4) ||| lo)
                    i <- i + 1

            if badAt >= 0 then
                Error("invalid lowercase hex character at index " + string badAt)
            else
                Ok out

    let concatBytes (parts: byte[] list) : byte[] =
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

    let constantTimeEquals (a: byte[]) (b: byte[]) : bool =
        if isNull a || isNull b || a.Length <> b.Length then
            false
        else
            let mutable diff = 0

            for i = 0 to a.Length - 1 do
                diff <- diff ||| (int a.[i] ^^^ int b.[i])

            diff = 0

    let utf8BytesStrict (label: string) (text: string) : Result<byte[], string> =
        if isNull text then
            Error(label + " is null")
        else
            match Hash.tryUtf8Bytes text with
            | Ok bytes -> Ok bytes
            | Error ill -> Error(label + " contains ill-formed UTF-16 at index " + string ill.Index)

    /// Pure cross-host strict RFC 3629 UTF-8 byte decoder rejecting overlong sequences, surrogate code points, and truncated tails.
    let tryDecodeUtf8Strict (bytes: byte[]) : Result<string, string> =
        if isNull bytes then
            Error "UTF-8 byte array is null"
        else
            let n = bytes.Length
            let chars = ResizeArray<char> n
            let mutable i = 0
            let mutable err: string option = None

            let inline isCont (b: int) = (b &&& 0xC0) = 0x80

            while i < n && err.IsNone do
                let b0 = int bytes.[i]

                if b0 < 0x80 then
                    chars.Add(char b0)
                    i <- i + 1
                elif b0 >= 0xC2 && b0 <= 0xDF then
                    if i + 1 >= n || not (isCont (int bytes.[i + 1])) then
                        err <- Some("invalid 2-byte UTF-8 sequence at byte " + string i)
                    else
                        let cp = ((b0 &&& 0x1F) <<< 6) ||| (int bytes.[i + 1] &&& 0x3F)
                        chars.Add(char cp)
                        i <- i + 2
                elif b0 >= 0xE0 && b0 <= 0xEF then
                    if
                        i + 2 >= n
                        || not (isCont (int bytes.[i + 1]))
                        || not (isCont (int bytes.[i + 2]))
                    then
                        err <- Some("invalid 3-byte UTF-8 sequence at byte " + string i)
                    else
                        let b1 = int bytes.[i + 1]
                        let b2 = int bytes.[i + 2]

                        if (b0 = 0xE0 && b1 < 0xA0) || (b0 = 0xED && b1 >= 0xA0) then
                            err <- Some("overlong or surrogate 3-byte UTF-8 sequence at byte " + string i)
                        else
                            let cp = ((b0 &&& 0x0F) <<< 12) ||| ((b1 &&& 0x3F) <<< 6) ||| (b2 &&& 0x3F)
                            chars.Add(char cp)
                            i <- i + 3
                elif b0 >= 0xF0 && b0 <= 0xF4 then
                    if
                        i + 3 >= n
                        || not (isCont (int bytes.[i + 1]))
                        || not (isCont (int bytes.[i + 2]))
                        || not (isCont (int bytes.[i + 3]))
                    then
                        err <- Some("invalid 4-byte UTF-8 sequence at byte " + string i)
                    else
                        let b1 = int bytes.[i + 1]
                        let b2 = int bytes.[i + 2]
                        let b3 = int bytes.[i + 3]

                        if (b0 = 0xF0 && b1 < 0x90) || (b0 = 0xF4 && b1 >= 0x90) then
                            err <- Some("out-of-range 4-byte UTF-8 sequence at byte " + string i)
                        else
                            let cp =
                                ((b0 &&& 0x07) <<< 18)
                                ||| ((b1 &&& 0x3F) <<< 12)
                                ||| ((b2 &&& 0x3F) <<< 6)
                                ||| (b3 &&& 0x3F)

                            let u = cp - 0x10000
                            chars.Add(char (0xD800 ||| (u >>> 10)))
                            chars.Add(char (0xDC00 ||| (u &&& 0x3FF)))
                            i <- i + 4
                else
                    err <- Some("invalid UTF-8 lead byte at index " + string i)

            match err with
            | Some msg -> Error msg
            | None -> Ok(String(chars.ToArray()))

/// Content address under the `fuaran-trust-room-sha256-v1` canonical domain-separated scheme.
type RoomHash =
    private
    | RoomHash of string

    /// Full scheme-prefixed content address (`fuaran-trust-room-sha256-v1:` followed by 64 lowercase hex digits).
    member this.Value =
        let (RoomHash v) = this
        v

    /// The 64 lowercase hexadecimal SHA-256 digits after the scheme prefix.
    member this.Hex =
        let (RoomHash v) = this
        v.Substring 28

    override this.ToString() = this.Value

[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module RoomHash =

    /// Canonical scheme identifier for version 1 clean-room content addresses.
    [<Literal>]
    let Scheme = "fuaran-trust-room-sha256-v1"

    [<Literal>]
    let internal Prefix = "fuaran-trust-room-sha256-v1:"

    /// Domain-separation prefix (terminated by NUL) prepended to canonical UTF-8 JSON or payload bytes before SHA-256.
    [<Literal>]
    let DomainSeparator = "fuaran-trust-room-sha256-v1\u0000"

    let internal ofVerifiedHex (hex: string) : RoomHash = RoomHash(Prefix + hex)

    /// Parse and validate a `fuaran-trust-room-sha256-v1:` content address string.
    let tryParse (text: string) : Result<RoomHash, string> =
        if isNull text then
            Error "room hash is null"
        elif not (text.StartsWith Prefix) then
            Error("room hash must start with '" + Prefix + "'")
        else
            let hex = text.Substring Prefix.Length

            if RoomHelpers.isLowerHexOfLength 64 hex then
                Ok(RoomHash text)
            else
                Error "room hash digest must be 64 lowercase hexadecimal characters"

    /// Compute a `RoomHash` over canonical UTF-8 text prefixed by `DomainSeparator`.
    let computeCanonical (canonicalJson: string) : Result<RoomHash, string> =
        if isNull canonicalJson then
            Error "canonical text is null"
        else
            match Hash.trySha256Hex (DomainSeparator + canonicalJson) with
            | Ok hex -> Ok(ofVerifiedHex hex)
            | Error ill -> Error("ill-formed UTF-16 at index " + string ill.Index)

    /// Render a `RoomHash` to its canonical string value.
    let value (hash: RoomHash) : string = hash.Value

/// Closed error union for room-key binding verification, HPKE sealing/opening, wire codecs, and `ReleaseGrid` validation.
[<RequireQualifiedAccess>]
type RoomError =
    | InvalidFormat of string
    | InvalidKey of string
    | AuthoritySignatureInvalid of string
    | DigestMismatch of field: string * expected: string * actual: string
    | EpochOutOfRange of epoch: int64 * minEpoch: int64 * maxEpoch: int64
    | CryptoFailure of string
    | DecryptionFailed of string
    | InvalidReleaseGrid of string

[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module RoomError =

    /// Render a `RoomError` to a deterministic diagnostic description.
    let describe (err: RoomError) : string =
        match err with
        | RoomError.InvalidFormat msg -> "invalid-format: " + msg
        | RoomError.InvalidKey msg -> "invalid-key: " + msg
        | RoomError.AuthoritySignatureInvalid msg -> "authority-signature-invalid: " + msg
        | RoomError.DigestMismatch(field, expected, actual) ->
            "digest-mismatch(" + field + "): expected " + expected + ", got " + actual
        | RoomError.EpochOutOfRange(epoch, minE, maxE) ->
            "epoch-out-of-range: "
            + string epoch
            + " not in ["
            + string minE
            + ", "
            + string maxE
            + "]"
        | RoomError.CryptoFailure msg -> "crypto-failure: " + msg
        | RoomError.DecryptionFailed msg -> "decryption-failed: " + msg
        | RoomError.InvalidReleaseGrid msg -> "invalid-release-grid: " + msg

/// Canonical associated data bound cryptographically into every `RoomEnvelope` AEAD seal.
type RoomAad = {
    RoomCompositionDigest: RoomHash
    ReleaseGridDigest: RoomHash
    CohortSchemaDigest: RoomHash
    Epoch: int64
}

/// Authority-signed commitment binding a room's P-256 HPKE public key to co-signed composition, `ReleaseGrid`, and cohort-schema digests.
type RoomKeyBinding = {
    FormatVersion: int
    KeyId: string
    /// Uncompressed 65-byte SEC1 P-256 public key (`0x04 || X || Y`) encoded as 130 lowercase hex characters.
    PublicKeyHex: string
    RoomCompositionDigest: RoomHash
    ReleaseGridDigest: RoomHash
    CohortSchemaDigest: RoomHash
    MinEpoch: int64
    MaxEpoch: int64
    /// 64-byte IEEE P1363 `r || s` `ECDSA-P256-SHA256` signature encoded as 128 lowercase hex characters.
    AuthoritySignatureHex: string
}

/// Client-to-room RFC 9180 HPKE Base-mode sealed submission envelope (`formatVersion = 1`).
type RoomEnvelope = {
    FormatVersion: int
    Suite: string
    KeyId: string
    Aad: RoomAad
    /// Uncompressed 65-byte ephemeral P-256 public key `enc` encoded as 130 lowercase hex characters.
    EncapsulatedKeyHex: string
    /// `AES-256-GCM` ciphertext followed by its 16-byte authentication tag, encoded as lowercase hex characters.
    CiphertextHex: string
}

/// Raw NIST P-256 keypair (`PrivateKey` = 32-byte big-endian scalar; `PublicKey` = 65-byte uncompressed SEC1 point `0x04 || X || Y`).
type HpkeKeyPair = {
    PrivateKey: byte[]
    PublicKey: byte[]
}

/// Additive margin rollup equation `ParentCellId = sum(ChildCellIds)` declared in a pre-committed `ReleaseGridSpec`.
type MarginRollup = {
    ParentCellId: string
    ChildCellIds: string list
}

/// Pre-committed, content-addressed `ReleaseGrid` specification governing cell release and statistical reconstruction defences.
type ReleaseGridSpec = {
    FormatVersion: int
    GridId: string
    /// Minimum distinct respondent/entity count required for any released cell or pairwise overlapping residual (`>= 1`).
    KMin: int
    /// Number of top contributors inspected for `(n, k)` concentration dominance (`>= 1`).
    DominanceN: int
    /// Exact integer numerator of maximum permitted share `MaxShareNumerator / ScaleDenominator` for the top `DominanceN` contributors.
    MaxShareNumerator: int64
    /// Exact integer denominator (`>= 1`) of maximum permitted share (`1 <= MaxShareNumerator <= ScaleDenominator`).
    ScaleDenominator: int64
    /// Pre-committed distinct cell identifiers in canonical evaluation order.
    CellIds: string list
    /// Pre-committed additive margin rollup equations enforced under complementary suppression.
    Rollups: MarginRollup list
}

/// One respondent's non-negative integer contribution to a `ReleaseGrid` cell.
type RespondentContribution = {
    RespondentId: string
    Magnitude: int64
}

/// Observed respondent contributions assigned to one pre-committed cell of a `ReleaseGridSpec`.
type CellDataset = {
    CellId: string
    Contributions: RespondentContribution list
}

/// Released summary statistics of an unsuppressed `ReleaseGrid` cell.
type ReleasedCellSummary = {
    DistinctCount: int
    TotalMagnitude: int64
}

/// Uniform cell release outcome: `Withheld` carries zero cause-distinguishing metadata to prevent threshold/dominance flip leakage.
[<RequireQualifiedAccess>]
type CellOutcome =
    | Released of ReleasedCellSummary
    | Withheld

/// Outcome of one cell in a `ReleaseGridEvaluation`.
type EvaluatedCell = { CellId: string; Outcome: CellOutcome }

/// Complete, deterministic evaluation of a `ReleaseGridSpec` over a respondent dataset.
type ReleaseGridEvaluation = {
    GridDigest: RoomHash
    Cells: EvaluatedCell list
    ReleasedCellCount: int
    WithheldCellCount: int
}
