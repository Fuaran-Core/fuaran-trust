# Fuaran.Trust.Room Protocol & `ReleaseGrid` Specification (`fuaran-trust-room-sha256-v1`, Draft `0.2.0`)

## 1. Scope and Auditability Principles

`Fuaran.Trust.Room` defines an open, domain-neutral, Fact-free client-to-room cryptographic submission envelope and a formally verified statistical clean-room release evaluator:

1. **Open respondent and counterparty auditability**: Every byte of the client-side RFC 9180 HPKE sealing schedule, the room public-key commitment verification, the canonical associated-data (`RoomAad`) derivation, and the `ReleaseGrid` statistical suppression rules is pure, Fact-free, deterministic F# (`Fuaran.Trust.Room`), cross-verified on `.NET 10` and JavaScript (`Fable / Node` and browser `SubtleCrypto`).
2. **Fail-closed room-key commitment before encryption**: A client sealer refuses to encrypt any submission unless the room's P-256 public key carries a valid `ECDSA-P256-SHA256` signature from the caller's pinned room authority public key committing to the exact `(roomCompositionDigest, releaseGridDigest, cohortSchemaDigest)` triple and enclosing `epoch` inside `[minEpoch, maxEpoch]`.
3. **Exact integer arithmetic and uniform withhold markers**: `ReleaseGrid` evaluates $(n, k)$-concentration dominance in exact arbitrary-precision integer arithmetic (`topNSum * scaleDenominator > totalSum * maxShareNumerator`), runs pairwise overlapping tracker-differencing and margin-rollup complementary suppression to a deterministic monotone fixpoint, and emits a single uniform `"withheld"` status with zero cause-distinguishing side channel (`proofs/ReleaseGridNoninterference.fst`).

---

## 2. Content Addressing (`fuaran-trust-room-sha256-v1`) and Canonical JSON

- All JSON wire objects in `Fuaran.Trust.Room` are **closed**: unknown properties, duplicate keys, wrong JSON types, ill-formed UTF-16 surrogates, or integers outside `[-(2^53 - 1), 2^53 - 1]` fail closed.
- Canonical JSON serialisation uses `Fuaran.Core.Rendering.CrossHost` (UTF-16 code-unit lexicographical key order, zero insignificant whitespace).
- For any canonically serialisable specification value $X$ (such as a `ReleaseGridSpec`, room composition manifest, or cohort schema):
  $$\text{RoomHash}(X) = \texttt{"fuaran-trust-room-sha256-v1:"} \,\|\, \operatorname{hex}_{\text{lower}}\!\bigl(\operatorname{SHA-256}(\texttt{"fuaran-trust-room-sha256-v1\textbackslash 0"} \,\|\, \operatorname{UTF8}(\operatorname{CanonicalJSON}(X)))\bigr)$$

---

## 3. RFC 9180 HPKE Cipher-Suite Profile (`HPKE-P256-HKDF-SHA256-AES256GCM`)

### 3.1 Fixed Suite Parameters

`RoomEnvelope` (`formatVersion = 1`, `suite = "HPKE-P256-HKDF-SHA256-AES256GCM"`) pins RFC 9180 Base mode:

| Component | RFC 9180 Name | Identifier | Lengths |
| --- | --- | --- | --- |
| Mode | `mode_base` | `0x00` | — |
| KEM | `DHKEM(P-256, HKDF-SHA256)` | `0x0010` | `Nsecret = 32`, `Nenc = 65`, `Npk = 65`, `Nsk = 32` |
| KDF | `HKDF-SHA256` | `0x0001` | `Nh = 32` |
| AEAD | `AES-256-GCM` | `0x0002` | `Nk = 32`, `Nn = 12`, `Nt = 16` |

Suite identifiers follow RFC 9180 §4.1 and §5.1:

- $\texttt{kem\_suite\_id} = \texttt{"KEM"} \,\|\, \operatorname{I2OSP}(\texttt{0x0010}, 2)$ (`5` bytes)
- $\texttt{hpke\_suite\_id} = \texttt{"HPKE"} \,\|\, \operatorname{I2OSP}(\texttt{0x0010}, 2) \,\|\, \operatorname{I2OSP}(\texttt{0x0001}, 2) \,\|\, \operatorname{I2OSP}(\texttt{0x0002}, 2)$ (`10` bytes)

### 3.2 NIST P-256 Point and Scalar Validation

- **Public keys (`pkR`, `enc`, `authorityPublicKey`)**: MUST be `65`-byte uncompressed SEC1 points `0x04 || X || Y` (`130` lowercase hex characters on the JSON wire) with $0 \le X, Y < p$ satisfying $Y^2 \equiv X^3 - 3X + b \pmod p$ on `secp256r1` (cofactor $h = 1$). Compressed points, points off the curve, and the point at infinity fail closed (`RoomError.InvalidKey`).
- **Private keys (`skR`, `skE`, `authorityPrivateKey`)**: MUST be `32`-byte big-endian integers $d$ satisfying $1 \le d < n$ where $n$ is the `secp256r1` prime order. Deterministic key derivation from `>= 32`-byte seed material `ikm` implements RFC 9180 §7.1.3 rejection sampling (`DeriveKeyPair`).
- **Raw ECDH agreement**: `DH(skX, pkY)` produces the `32`-byte big-endian affine $X$-coordinate $Z$ of $sk_X \cdot pk_Y$ (`.NET 10` `ECDiffieHellman.DeriveRawSecretAgreement`, Node `ECDH.computeSecret`, WebCrypto `SubtleCrypto.deriveBits(..., 256)`), rejecting an all-zero shared secret.

---

## 4. Authority Room-Key Commitment, Canonical AAD, and `RoomEnvelope`

### 4.1 `RoomAad` and AEAD Associated Data Bytes

A `RoomAad` record binds every sealed payload to four mandatory fields:

- `roomCompositionDigest : RoomHash` (`fuaran-trust-room-sha256-v1:<64-hex>`)
- `releaseGridDigest : RoomHash` (`fuaran-trust-room-sha256-v1:<64-hex>`)
- `cohortSchemaDigest : RoomHash` (`fuaran-trust-room-sha256-v1:<64-hex>`)
- `epoch : int64` (`0 <= epoch <= 9007199254740991`)

The AEAD `aad` byte sequence supplied to RFC 9180 `SealBase` and `OpenBase` is:
$$\texttt{aad\_bytes} = \texttt{"fuaran-trust-room-aad-v1\textbackslash 0"} \,\|\, \operatorname{UTF8}(\operatorname{CanonicalJSON}(\text{aad}))$$
and the HPKE `info` parameter is:
$$\texttt{info\_bytes} = \operatorname{UTF8}(\texttt{"fuaran-trust-room-hpke-v1:"} \,\|\, \texttt{keyId})$$

### 4.2 `RoomKeyBinding` Verification Contract

A `RoomKeyBinding` (`formatVersion = 1`) carries `(keyId, publicKeyHex, roomCompositionDigest, releaseGridDigest, cohortSchemaDigest, minEpoch, maxEpoch, authoritySignatureHex)`. Its unsigned claims object omits `authoritySignatureHex` and is signed under the authority's P-256 key via `ECDSA-P256-SHA256` in `64`-byte IEEE P1363 fixed-field concatenation (`r || s`, `128` lowercase hex characters) over:
$$\texttt{key\_binding\_preimage} = \texttt{"fuaran-trust-room-key-v1\textbackslash 0"} \,\|\, \operatorname{UTF8}(\operatorname{CanonicalJSON}(\text{claims}))$$

Before generating or encapsulating any key material, `RoomSealer.seal` (and `RoomSealer.sealAsync`) MUST verify in order:

1. `authorityPublicKey` and `binding.PublicKeyHex` are valid `65`-byte uncompressed P-256 points;
2. `binding.AuthoritySignatureHex` verifies under `authorityPublicKey` over `key_binding_preimage` (failing closed with `RoomError.AuthoritySignatureInvalid`);
3. `binding.RoomCompositionDigest = aad.RoomCompositionDigest`, `binding.ReleaseGridDigest = aad.ReleaseGridDigest`, and `binding.CohortSchemaDigest = aad.CohortSchemaDigest` (failing closed with `RoomError.DigestMismatch`);
4. `binding.MinEpoch <= aad.Epoch <= binding.MaxEpoch` (failing closed with `RoomError.EpochOutOfRange`).

---

## 5. `ReleaseGrid` Statistical Reconstruction Defences

### 5.1 Pre-Committed `ReleaseGridSpec`

A `ReleaseGridSpec` (`formatVersion = 1`) declares:

- `gridId : string` — non-empty UTF-8 identifier;
- `kMin : int` — minimum distinct respondent count (`kMin >= 1`);
- `dominanceN : int` — top-$n$ contributor count (`dominanceN >= 1`);
- `maxShareNumerator : int64`, `scaleDenominator : int64` — exact rational dominance ceiling $p_{\max} = \text{maxShareNumerator} / \text{scaleDenominator}$ (`1 <= maxShareNumerator <= scaleDenominator <= 9007199254740991`);
- `cellIds : string list` — non-empty list of unique cell identifiers;
- `rollups : MarginRollup list` — additive margin equations `parentCellId = sum(childCellIds)` where `parentCellId` and all `childCellIds` belong to `cellIds`, `childCellIds` is non-empty and duplicate-free, and `parentCellId` is not a member of `childCellIds`.

### 5.2 Per-Entity Aggregation and Primary Suppression

1. **Distinct respondent grouping**: Within each declared cell $c$, raw contributions `(respondentId, magnitude)` (`magnitude >= 0`) are grouped by `respondentId`, summing repeated rows from the same respondent into a single aggregated respondent magnitude $m_{c, r} \ge 0$. A single respondent submitting multiple rows therefore contributes at most `1` to `distinctCount(c) = |S_c|` and has full combined weight in dominance testing.
2. **$k$-threshold floor**: Cell $c$ is primarily suppressed whenever $|S_c| < k_{\min}$ (including empty cells $0 \le |S_c| < k_{\min}$ when $k_{\min} \ge 1$, preventing $0$-vs-$1$ membership leakage).
3. **Exact-integer $(n, k)$-concentration dominance**: Let $\text{topNSum}(c, n)$ be the sum of the $\min(n, |S_c|)$ largest respondent magnitudes in cell $c$, and $\text{totalSum}(c)$ be the sum of all respondent magnitudes in cell $c$. Whenever $|S_c| > 0$ and:
   $$\text{topNSum}(c, \text{dominanceN}) \times \text{scaleDenominator} > \text{totalSum}(c) \times \text{maxShareNumerator}$$
   in exact arbitrary-precision integer arithmetic, cell $c$ is primarily suppressed.

### 5.3 Monotone Fixpoint Secondary Suppression (Tracker Differencing & Margin Rollups)

Starting from the primary suppression set $\Sigma_0 \subseteq \text{cellIds}$, each monotone iteration $\Sigma_{t+1} = F(\Sigma_t)$ adds:

1. **Pairwise overlapping tracker-differencing**: For every pair of distinct currently unsuppressed cells $a \ne b \notin \Sigma_t$ with non-empty respondent overlap ($S_a \cap S_b \ne \emptyset$), if any Venn region isolates fewer than $k_{\min}$ respondents or collapses two distinct queries to zero symmetric residual:
   $$|S_a \cap S_b| < k_{\min} \;\lor\; |S_a \triangle S_b| < k_{\min} \;\lor\; (0 < |S_a \setminus S_b| < k_{\min}) \;\lor\; (0 < |S_b \setminus S_a| < k_{\min})$$
   both $a$ and $b$ are added to $\Sigma_{t+1}$.
2. **Margin-rollup complementary suppression**: For every declared `MarginRollup` $(p, C)$ with canonically sorted children $C$:
   - If $|C| = 1$ (`C = [c]`): if $c \in \Sigma_t$ and $p \notin \Sigma_t$, add $p$; if $p \in \Sigma_t$ and $c \notin \Sigma_t$, add $c$.
   - If $|C| \ge 2$:
     - **Single-child hole**: if $p \notin \Sigma_t$ and $|C \cap \Sigma_t| = 1$, select the unsuppressed sibling $c^* \in C \setminus \Sigma_t$ minimizing `(|S_c|, ordinal(c))` and add $c^*$ to $\Sigma_{t+1}$.
     - **All-children parent reconstruction**: if $p \in \Sigma_t$ and $|C \cap \Sigma_t| = 0$, select the child $c^* \in C$ minimizing `(|S_c|, ordinal(c))` and add $c^*$ to $\Sigma_{t+1}$.

Iteration halts at the first stationary set $\Sigma^* = F(\Sigma^*)$ (guaranteed within $|\text{cellIds}|$ rounds). Every cell $c \in \Sigma^*$ projects to `CellOutcome.Withheld` (`{"cellId": c, "status": "withheld"}`), and every cell $c \notin \Sigma^*$ projects to `CellOutcome.Released { DistinctCount = |S_c|; TotalMagnitude = totalSum(c) }`.

### 5.4 Formal Noninterference (`proofs/ReleaseGridNoninterference.fst`)

Machine-checked in F\* (Custard-extracted, zero `admit`/`assume`) across four theorems:

- `primary_k_floor_and_dominance_sound`: malformed specifications/datasets refuse (`GRefused`), and every released cell satisfies $|S_c| \ge k_{\min}$ and exact-integer non-dominance.
- `tracker_and_margin_fixpoint_sound`: $\Sigma^*$ is stationary within $|\text{cellIds}|$ steps, leaving zero released overlapping tracker conflicts and zero single-hole margin rollups.
- `primary_suppressed_dataset_noninterference` & `tracker_residual_dataset_noninterference`: because $F$ and output projection are blind to the respondent sets, counts, and magnitudes of cells inside $\Sigma_t$ (`fixpoint_blind_to_suppressed`), any two datasets differing on individuals or magnitudes inside $k$-suppressed, $(n, k)$-dominated, or tracker-differenced residual cells (`|S_1 △ S_2| < kMin`) produce identical released summaries and identical `Withheld` markers.
- `omitted_tracker_check_leaks_witness`: constructive witness proving that omitting pairwise tracker differencing leaks an individual's exact magnitude across two individually $k$-compliant, non-dominated overlapping queries, whereas `evaluate_release_grid` yields zero reconstruction leakage.
