// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

namespace Fuaran.Trust

open System
open Fuaran.Core
open Fuaran.Policy

/// Canonical formatting, parsing, and wire helpers for the seven-kind `CitationRef` union.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module CitationRef =

    [<Literal>]
    let FactPrefix = "fact"

    [<Literal>]
    let CalcPrefix = "calc"

    [<Literal>]
    let ForecastPrefix = "fcst"

    [<Literal>]
    let ModelledFactPrefix = "mfact"

    [<Literal>]
    let ViewPrefix = "view"

    [<Literal>]
    let KnowledgePrefix = "knowledge"

    [<Literal>]
    let SessionPrefix = "session"

    /// Return the closed kind prefix of `citation`.
    let kind (citation: CitationRef) : string =
        match citation with
        | CitationRef.Fact _ -> FactPrefix
        | CitationRef.Calc _ -> CalcPrefix
        | CitationRef.Forecast _ -> ForecastPrefix
        | CitationRef.ModelledFact _ -> ModelledFactPrefix
        | CitationRef.View _ -> ViewPrefix
        | CitationRef.Knowledge _ -> KnowledgePrefix
        | CitationRef.Session _ -> SessionPrefix

    /// Render `citation` to its canonical string spelling (`<kind>:<id>` or `session:<sessionId>:<commitment>`).
    let render (citation: CitationRef) : string =
        match citation with
        | CitationRef.Fact id -> FactPrefix + ":" + id
        | CitationRef.Calc id -> CalcPrefix + ":" + id
        | CitationRef.Forecast id -> ForecastPrefix + ":" + id
        | CitationRef.ModelledFact id -> ModelledFactPrefix + ":" + id
        | CitationRef.View id -> ViewPrefix + ":" + id
        | CitationRef.Knowledge id -> KnowledgePrefix + ":" + id
        | CitationRef.Session(sessionId, commitment) -> SessionPrefix + ":" + sessionId + ":" + commitment

    /// Validate that `citation` carries non-empty, well-formed UTF-8 identifiers and no `:` inside `Session.sessionId`.
    let validate (citation: CitationRef) : Result<CitationRef, string> =
        match citation with
        | CitationRef.Fact id
        | CitationRef.Calc id
        | CitationRef.Forecast id
        | CitationRef.ModelledFact id
        | CitationRef.View id
        | CitationRef.Knowledge id ->
            if not (TrustTextHelpers.isValidToken id) then
                Error(
                    "citation '"
                    + kind citation
                    + "' identifier must be a non-empty valid UTF-8 string"
                )
            else
                Ok citation
        | CitationRef.Session(sessionId, commitment) ->
            if not (TrustTextHelpers.isValidToken sessionId) then
                Error "session citation sessionId must be a non-empty valid UTF-8 string"
            elif sessionId.IndexOf(':') >= 0 then
                Error "session citation sessionId must not contain ':'"
            elif not (TrustTextHelpers.isValidToken commitment) then
                Error "session citation commitment must be a non-empty valid UTF-8 string"
            else
                Ok citation

    /// Parse a canonical `<kind>:<id>` or `session:<sessionId>:<commitment>` string into a `CitationRef`, failing closed on unknown kinds or empty segments.
    let tryParse (text: string) : Result<CitationRef, string> =
        if not (TrustTextHelpers.isValidToken text) then
            Error "citation reference must be a non-empty valid UTF-8 string"
        else
            let firstColon = text.IndexOf(':')

            if firstColon <= 0 then
                Error("citation reference '" + text + "' is missing a '<kind>:' prefix")
            else
                let prefix = text.Substring(0, firstColon)
                let rest = text.Substring(firstColon + 1)

                if rest.Length = 0 then
                    Error("citation reference '" + text + "' has an empty identifier")
                else
                    match prefix with
                    | "fact" -> Ok(CitationRef.Fact rest)
                    | "calc" -> Ok(CitationRef.Calc rest)
                    | "fcst" -> Ok(CitationRef.Forecast rest)
                    | "mfact" -> Ok(CitationRef.ModelledFact rest)
                    | "view" -> Ok(CitationRef.View rest)
                    | "knowledge" -> Ok(CitationRef.Knowledge rest)
                    | "session" ->
                        let secondColon = rest.IndexOf(':')

                        if secondColon <= 0 || secondColon >= rest.Length - 1 then
                            Error(
                                "session citation '"
                                + text
                                + "' must have form 'session:<sessionId>:<commitment>'"
                            )
                        else
                            let sessionId = rest.Substring(0, secondColon)
                            let commitment = rest.Substring(secondColon + 1)
                            validate (CitationRef.Session(sessionId, commitment))
                    | unknown -> Error("unknown citation kind '" + unknown + "'")

/// Canonical JSON wire codec, fail-closed validator, and `fuaran-trust-sha256-v1` content-addressing for `TrustPolicyDocument`.
[<RequireQualifiedAccess>]
module TrustCodec =

    /// Minimum exact IEEE-754 / RFC 8259 safe integer (`-(2^53 - 1)`).
    [<Literal>]
    let MinSafeJsonInteger = -9007199254740991L

    /// Maximum exact IEEE-754 / RFC 8259 safe integer (`2^53 - 1`).
    [<Literal>]
    let MaxSafeJsonInteger = 9007199254740991L

    let private validateToken (path: string) (s: string) : Result<string, string> =
        if isNull s || s.Length = 0 then
            Error(path + ": must be a non-empty string")
        elif TrustTextHelpers.hasIllFormedUtf16 s then
            Error(path + ": contains ill-formed UTF-16")
        else
            Ok s

    let private validateUniqueTokens (path: string) (items: string list) : Result<string list, string> =
        if isNull (box items) then
            Error(path + ": list is null")
        else
            let rec loop idx (seen: Set<string>) acc remaining =
                match remaining with
                | [] -> Ok(List.rev acc)
                | x :: rest ->
                    let elemPath = path + "[" + string idx + "]"

                    match validateToken elemPath x with
                    | Error e -> Error e
                    | Ok valid ->
                        if seen.Contains valid then
                            Error(elemPath + ": duplicate entry '" + valid + "'")
                        else
                            loop (idx + 1) (seen.Add valid) (valid :: acc) rest

            loop 0 Set.empty [] items

    let private validateTokenSet (path: string) (items: Set<string>) : Result<Set<string>, string> =
        let rec loop idx remaining =
            match remaining with
            | [] -> Ok items
            | x :: rest ->
                match validateToken (path + "[" + string idx + "]") x with
                | Ok _ -> loop (idx + 1) rest
                | Error e -> Error e

        loop 0 (Set.toList items)

    /// Validate and normalise a `TrustPolicyDocument`, failing closed on any unknown cross-reference, duplicate vocabulary entry, or out-of-range budget.
    let normalizeDocument (doc: TrustPolicyDocument) : Result<TrustPolicyDocument, string> =
        if doc.FormatVersion <> 1 then
            Error(
                "$.formatVersion: unsupported formatVersion "
                + string doc.FormatVersion
                + " (expected 1)"
            )
        else
            validateToken "$.documentId" doc.DocumentId
            |> Result.bind (fun docId ->
                validateUniqueTokens "$.viewerLevels" doc.ViewerLevels
                |> Result.bind (fun viewerLevels ->
                    validateUniqueTokens "$.surfaces" doc.Surfaces
                    |> Result.bind (fun rawSurfaces ->
                        if rawSurfaces.IsEmpty then
                            Error "$.surfaces: at least one egress surface must be declared"
                        else
                            Ok(TrustTextHelpers.sortOrdinal rawSurfaces))
                    |> Result.bind (fun surfaces ->
                        validateUniqueTokens "$.purposes" doc.Purposes
                        |> Result.map TrustTextHelpers.sortOrdinal
                        |> Result.bind (fun purposes ->
                            let viewerSet = Set.ofList viewerLevels
                            let surfaceSet = Set.ofList surfaces
                            let purposeSet = Set.ofList purposes

                            validateTokenSet "$.adHocPermittedSurfaces" doc.AdHocPermittedSurfaces
                            |> Result.bind (fun adHocSurfaces ->
                                match adHocSurfaces |> Seq.tryFind (fun s -> not (surfaceSet.Contains s)) with
                                | Some undeclared ->
                                    Error(
                                        "$.adHocPermittedSurfaces: surface '"
                                        + undeclared
                                        + "' is not declared in $.surfaces"
                                    )
                                | None -> Ok adHocSurfaces)
                            |> Result.bind (fun adHocSurfaces ->
                                let rec validateBudgets rem =
                                    match rem with
                                    | [] -> Ok(adHocSurfaces, doc.Budgets)
                                    | (key, limit) :: rest ->
                                        match validateToken ("$.budgets." + key) key with
                                        | Error e -> Error e
                                        | Ok _ ->
                                            if limit < 0L || limit > MaxSafeJsonInteger then
                                                Error(
                                                    "$.budgets."
                                                    + key
                                                    + ": budget limit must be between 0 and 9007199254740991"
                                                )
                                            else
                                                validateBudgets rest

                                validateBudgets (Map.toList doc.Budgets))
                            |> Result.bind (fun (adHocSurfaces, budgets) ->
                                let rec validatePolicies (acc: Map<string, TrustPolicyRule>) rem =
                                    match rem with
                                    | [] -> Ok acc
                                    | (key, rule: TrustPolicyRule) :: rest ->
                                        let pPath = "$.policies." + key

                                        match validateToken pPath key with
                                        | Error e -> Error e
                                        | Ok _ when key = "Internal" ->
                                            Error(pPath + ": 'Internal' is a reserved built-in classification")
                                        | Ok _ when rule.PolicyRef <> key ->
                                            Error(
                                                pPath
                                                + ".policyRef: '"
                                                + rule.PolicyRef
                                                + "' does not match map key '"
                                                + key
                                                + "'"
                                            )
                                        | Ok _ ->
                                            validateTokenSet (pPath + ".permittedSurfaces") rule.PermittedSurfaces
                                            |> Result.bind (fun pSurfaces ->
                                                match
                                                    pSurfaces
                                                    |> Seq.tryFind (fun s -> not (surfaceSet.Contains s))
                                                with
                                                | Some undeclared ->
                                                    Error(
                                                        pPath
                                                        + ".permittedSurfaces: surface '"
                                                        + undeclared
                                                        + "' is not declared in $.surfaces"
                                                    )
                                                | None -> Ok pSurfaces)
                                            |> Result.bind (fun _ ->
                                                match rule.PermittedPurposes with
                                                | None -> Ok()
                                                | Some pSet ->
                                                    validateTokenSet (pPath + ".permittedPurposes") pSet
                                                    |> Result.bind (fun _ ->
                                                        match
                                                            pSet
                                                            |> Seq.tryFind (fun p -> not (purposeSet.Contains p))
                                                        with
                                                        | Some undeclared ->
                                                            Error(
                                                                pPath
                                                                + ".permittedPurposes: purpose '"
                                                                + undeclared
                                                                + "' is not declared in $.purposes"
                                                            )
                                                        | None -> Ok()))
                                            |> Result.bind (fun _ ->
                                                match rule.MinimumViewerLevel with
                                                | None -> Ok()
                                                | Some lvl ->
                                                    validateToken (pPath + ".minimumViewerLevel") lvl
                                                    |> Result.bind (fun _ ->
                                                        if viewerSet.Contains lvl then
                                                            Ok()
                                                        else
                                                            Error(
                                                                pPath
                                                                + ".minimumViewerLevel: viewer level '"
                                                                + lvl
                                                                + "' is not declared in $.viewerLevels"
                                                            )))
                                            |> Result.bind (fun _ ->
                                                match rule.ContributorScope with
                                                | None -> Ok()
                                                | Some scope ->
                                                    validateToken (pPath + ".contributorScope") scope
                                                    |> Result.map ignore)
                                            |> Result.bind (fun _ -> validatePolicies (acc.Add(key, rule)) rest)

                                validatePolicies Map.empty (Map.toList doc.Policies)
                                |> Result.bind (fun policies ->
                                    let rec validateRoutines (acc: Map<string, DeclassificationRoutine>) rem =
                                        match rem with
                                        | [] -> Ok acc
                                        | (key, routine: DeclassificationRoutine) :: rest ->
                                            let rPath = "$.declassificationRoutines." + key

                                            match validateToken rPath key with
                                            | Error e -> Error e
                                            | Ok _ when routine.OperationId <> key ->
                                                Error(
                                                    rPath
                                                    + ".operationId: '"
                                                    + routine.OperationId
                                                    + "' does not match map key '"
                                                    + key
                                                    + "'"
                                                )
                                            | Ok _ ->
                                                validateTokenSet (rPath + ".versions") routine.Versions
                                                |> Result.bind (fun _ ->
                                                    validateTokenSet
                                                        (rPath + ".acceptedScopes")
                                                        routine.AcceptedScopes)
                                                |> Result.bind (fun _ ->
                                                    validateToken (rPath + ".rationale") routine.Rationale)
                                                |> Result.bind (fun _ ->
                                                    match routine.BudgetKey with
                                                    | None -> Ok()
                                                    | Some bKey ->
                                                        validateToken (rPath + ".budgetKey") bKey
                                                        |> Result.bind (fun _ ->
                                                            if budgets.ContainsKey bKey then
                                                                Ok()
                                                            else
                                                                Error(
                                                                    rPath
                                                                    + ".budgetKey: budget key '"
                                                                    + bKey
                                                                    + "' is not declared in $.budgets"
                                                                )))
                                                |> Result.bind (fun _ ->
                                                    validateRoutines (acc.Add(key, routine)) rest)

                                    validateRoutines Map.empty (Map.toList doc.DeclassificationRoutines)
                                    |> Result.map (fun routines -> {
                                        FormatVersion = 1
                                        DocumentId = docId
                                        EffectPolicy = doc.EffectPolicy
                                        ViewerLevels = viewerLevels
                                        Surfaces = surfaces
                                        Purposes = purposes
                                        AdHocPermittedSurfaces = adHocSurfaces
                                        Policies = policies
                                        DeclassificationRoutines = routines
                                        Budgets = budgets
                                    })))))))

    /// Check that `doc` satisfies all structural and cross-reference invariants.
    let validateDocument (doc: TrustPolicyDocument) : Result<unit, string> =
        normalizeDocument doc |> Result.map ignore

    let internal encodeInt64 (path: string) (value: int64) : Result<JVal, string> =
        if value < MinSafeJsonInteger || value > MaxSafeJsonInteger then
            Error(path + ": integer exceeds safe JSON integer bounds")
        elif value >= int64 Int32.MinValue && value <= int64 Int32.MaxValue then
            Ok(JInt(int value))
        else
            Ok(JFloat(float value))

    let internal decodeInt64 (path: string) (v: JVal) : Result<int64, string> =
        match v with
        | JInt n -> Ok(int64 n)
        | JFloat f ->
            if
                not (Double.IsNaN f)
                && not (Double.IsInfinity f)
                && f >= -9007199254740991.0
                && f <= 9007199254740991.0
                && Math.Floor f = f
            then
                Ok(int64 f)
            else
                Error(path + ": expected exact safe integer")
        | other -> Error(path + ": expected integer, got " + JVal.kindName other)

    let internal decodeInt32 (path: string) (v: JVal) : Result<int, string> =
        decodeInt64 path v
        |> Result.bind (fun n ->
            if n >= int64 Int32.MinValue && n <= int64 Int32.MaxValue then
                Ok(int n)
            else
                Error(path + ": integer out of 32-bit range"))

    let private encodeSet (items: Set<string>) : JVal =
        JArr(items |> Set.toList |> TrustTextHelpers.sortOrdinal |> List.map JStr)

    let private encodeTrustMode (mode: TrustMode) : string =
        match mode with
        | TrustMode.Plain -> "plain"
        | TrustMode.TaintPropagating -> "taintPropagating"

    let private decodeTrustMode (path: string) (v: JVal) : Result<TrustMode, string> =
        match v with
        | JStr "plain" -> Ok TrustMode.Plain
        | JStr "taintPropagating" -> Ok TrustMode.TaintPropagating
        | JStr unknown -> Error(path + ": unknown trust mode '" + unknown + "'")
        | other -> Error(path + ": expected string, got " + JVal.kindName other)

    let private encodePolicyRule (rule: TrustPolicyRule) : JVal =
        let fields = [
            match rule.ContributorScope with
            | Some scope -> yield "contributorScope", JStr scope
            | None -> ()
            match rule.MinimumViewerLevel with
            | Some lvl -> yield "minimumViewerLevel", JStr lvl
            | None -> ()
            yield "mode", JStr(encodeTrustMode rule.Mode)
            match rule.PermittedPurposes with
            | Some pSet -> yield "permittedPurposes", encodeSet pSet
            | None -> ()
            yield "permittedSurfaces", encodeSet rule.PermittedSurfaces
            yield "policyRef", JStr rule.PolicyRef
        ]

        JObj fields

    let private encodeRoutine (routine: DeclassificationRoutine) : JVal =
        let fields = [
            yield "acceptedScopes", encodeSet routine.AcceptedScopes
            match routine.BudgetKey with
            | Some bKey -> yield "budgetKey", JStr bKey
            | None -> ()
            yield "operationId", JStr routine.OperationId
            yield "rationale", JStr routine.Rationale
            yield "versions", encodeSet routine.Versions
        ]

        JObj fields

    /// Encode a valid `TrustPolicyDocument` into its normalised canonical `JVal` AST.
    let encodeDocument (doc: TrustPolicyDocument) : Result<JVal, string> =
        normalizeDocument doc
        |> Result.bind (fun norm ->
            let rec encodeBudgetEntries acc rem =
                match rem with
                | [] -> Ok(List.rev acc)
                | (k, limit) :: rest ->
                    match encodeInt64 ("$.budgets." + k) limit with
                    | Ok jv -> encodeBudgetEntries ((k, jv) :: acc) rest
                    | Error e -> Error e

            let sortedBudgets =
                norm.Budgets
                |> Map.toList
                |> List.sortWith (fun (a, _) (b, _) -> TrustTextHelpers.compareOrdinal a b)

            let sortedPolicies =
                norm.Policies
                |> Map.toList
                |> List.sortWith (fun (a, _) (b, _) -> TrustTextHelpers.compareOrdinal a b)
                |> List.map (fun (k, r) -> k, encodePolicyRule r)

            let sortedRoutines =
                norm.DeclassificationRoutines
                |> Map.toList
                |> List.sortWith (fun (a, _) (b, _) -> TrustTextHelpers.compareOrdinal a b)
                |> List.map (fun (k, r) -> k, encodeRoutine r)

            encodeBudgetEntries [] sortedBudgets
            |> Result.map (fun budgetFields ->
                let fields = [
                    yield "adHocPermittedSurfaces", encodeSet norm.AdHocPermittedSurfaces
                    yield "budgets", JObj budgetFields
                    yield "declassificationRoutines", JObj sortedRoutines
                    yield "documentId", JStr norm.DocumentId
                    match norm.EffectPolicy with
                    | Some ep -> yield "effectPolicy", JStr ep.Value
                    | None -> ()
                    yield "formatVersion", JInt norm.FormatVersion
                    yield "policies", JObj sortedPolicies
                    yield "purposes", JArr(norm.Purposes |> List.map JStr)
                    yield "surfaces", JArr(norm.Surfaces |> List.map JStr)
                    yield "viewerLevels", JArr(norm.ViewerLevels |> List.map JStr)
                ]

                JObj fields))

    /// Render a valid `TrustPolicyDocument` to canonical UTF-8 JSON text under `Rendering.CrossHost`.
    let renderCanonical (doc: TrustPolicyDocument) : Result<string, string> =
        encodeDocument doc |> Result.bind (Canonical.tryWrite Rendering.CrossHost)

    /// Compute the `fuaran-trust-sha256-v1:` content address of a valid `TrustPolicyDocument`.
    let contentHash (doc: TrustPolicyDocument) : Result<TrustHash, string> =
        renderCanonical doc
        |> Result.bind (fun canonical ->
            match Hash.trySha256Hex (TrustHash.DomainSeparator + canonical) with
            | Ok hex -> Ok(TrustHash.ofVerifiedHex hex)
            | Error ill -> Error("ill-formed UTF-16 at index " + string ill.Index))

    let internal expectObject (path: string) (v: JVal) : Result<Map<string, JVal>, string> =
        match v with
        | JObj entries ->
            let rec loop (acc: Map<string, JVal>) rem =
                match rem with
                | [] -> Ok acc
                | (k, fv) :: rest ->
                    if TrustTextHelpers.hasIllFormedUtf16 k then
                        Error(path + ": object key contains ill-formed UTF-16")
                    elif acc.ContainsKey k then
                        Error(path + ": duplicate object key '" + k + "'")
                    else
                        loop (acc.Add(k, fv)) rest

            loop Map.empty entries
        | other -> Error(path + ": expected object, got " + JVal.kindName other)

    let internal expectClosedObject
        (path: string)
        (allowedKeys: Set<string>)
        (v: JVal)
        : Result<Map<string, JVal>, string> =
        expectObject path v
        |> Result.bind (fun m ->
            match
                m
                |> Map.toSeq
                |> Seq.map fst
                |> Seq.tryFind (fun k -> not (allowedKeys.Contains k))
            with
            | Some unknown -> Error(path + ": unknown property '" + unknown + "'")
            | None -> Ok m)

    let internal requireField (path: string) (field: string) (m: Map<string, JVal>) : Result<JVal, string> =
        match m.TryFind field with
        | Some v -> Ok v
        | None -> Error(path + ": missing required property '" + field + "'")

    let internal requireNonEmptyString (path: string) (field: string) (m: Map<string, JVal>) : Result<string, string> =
        requireField path field m
        |> Result.bind (fun v ->
            match v with
            | JStr s -> validateToken (path + "." + field) s
            | other -> Error(path + "." + field + ": expected string, got " + JVal.kindName other))

    let internal optionalNonEmptyString
        (path: string)
        (field: string)
        (m: Map<string, JVal>)
        : Result<string option, string> =
        match m.TryFind field with
        | None -> Ok None
        | Some(JStr s) -> validateToken (path + "." + field) s |> Result.map Some
        | Some other -> Error(path + "." + field + ": expected string, got " + JVal.kindName other)

    let internal requireArray (path: string) (field: string) (m: Map<string, JVal>) : Result<JVal list, string> =
        requireField path field m
        |> Result.bind (fun v ->
            match v with
            | JArr items -> Ok items
            | other -> Error(path + "." + field + ": expected array, got " + JVal.kindName other))

    let internal decodeUniqueStringArray (path: string) (items: JVal list) : Result<string list, string> =
        let rec loop idx (seen: Set<string>) acc rem =
            match rem with
            | [] -> Ok(List.rev acc)
            | JStr s :: rest ->
                let elemPath = path + "[" + string idx + "]"

                match validateToken elemPath s with
                | Error e -> Error e
                | Ok valid ->
                    if seen.Contains valid then
                        Error(elemPath + ": duplicate entry '" + valid + "'")
                    else
                        loop (idx + 1) (seen.Add valid) (valid :: acc) rest
            | other :: _ -> Error(path + "[" + string idx + "]: expected string, got " + JVal.kindName other)

        loop 0 Set.empty [] items

    let private decodePolicyRule (path: string) (expectedKey: string) (v: JVal) : Result<TrustPolicyRule, string> =
        let allowed =
            Set.ofList [
                "contributorScope"
                "minimumViewerLevel"
                "mode"
                "permittedPurposes"
                "permittedSurfaces"
                "policyRef"
            ]

        expectClosedObject path allowed v
        |> Result.bind (fun m ->
            requireNonEmptyString path "policyRef" m
            |> Result.bind (fun pRef ->
                if pRef <> expectedKey then
                    Error(path + ".policyRef: '" + pRef + "' does not match map key '" + expectedKey + "'")
                else
                    requireField path "mode" m
                    |> Result.bind (decodeTrustMode (path + ".mode"))
                    |> Result.bind (fun mode ->
                        requireArray path "permittedSurfaces" m
                        |> Result.bind (decodeUniqueStringArray (path + ".permittedSurfaces"))
                        |> Result.bind (fun pSurfaces ->
                            (match m.TryFind "permittedPurposes" with
                             | None -> Ok None
                             | Some(JArr items) ->
                                 decodeUniqueStringArray (path + ".permittedPurposes") items
                                 |> Result.map (Set.ofList >> Some)
                             | Some other ->
                                 Error(path + ".permittedPurposes: expected array, got " + JVal.kindName other))
                            |> Result.bind (fun pPurposes ->
                                optionalNonEmptyString path "minimumViewerLevel" m
                                |> Result.bind (fun minLvl ->
                                    optionalNonEmptyString path "contributorScope" m
                                    |> Result.map (fun cScope -> {
                                        PolicyRef = pRef
                                        Mode = mode
                                        PermittedSurfaces = Set.ofList pSurfaces
                                        PermittedPurposes = pPurposes
                                        MinimumViewerLevel = minLvl
                                        ContributorScope = cScope
                                    })))))))

    let private decodeRoutine (path: string) (expectedKey: string) (v: JVal) : Result<DeclassificationRoutine, string> =
        let allowed =
            Set.ofList [ "acceptedScopes"; "budgetKey"; "operationId"; "rationale"; "versions" ]

        expectClosedObject path allowed v
        |> Result.bind (fun m ->
            requireNonEmptyString path "operationId" m
            |> Result.bind (fun opId ->
                if opId <> expectedKey then
                    Error(
                        path
                        + ".operationId: '"
                        + opId
                        + "' does not match map key '"
                        + expectedKey
                        + "'"
                    )
                else
                    requireArray path "versions" m
                    |> Result.bind (decodeUniqueStringArray (path + ".versions"))
                    |> Result.bind (fun versions ->
                        requireArray path "acceptedScopes" m
                        |> Result.bind (decodeUniqueStringArray (path + ".acceptedScopes"))
                        |> Result.bind (fun scopes ->
                            requireNonEmptyString path "rationale" m
                            |> Result.bind (fun rationale ->
                                optionalNonEmptyString path "budgetKey" m
                                |> Result.map (fun bKey -> {
                                    OperationId = opId
                                    Versions = Set.ofList versions
                                    AcceptedScopes = Set.ofList scopes
                                    Rationale = rationale
                                    BudgetKey = bKey
                                }))))))

    /// Decode and validate a `TrustPolicyDocument` from a `JVal` AST, failing closed on any unknown field, wrong type, or invalid cross-reference.
    let decodeDocument (v: JVal) : Result<TrustPolicyDocument, string> =
        let allowed =
            Set.ofList [
                "adHocPermittedSurfaces"
                "budgets"
                "declassificationRoutines"
                "documentId"
                "effectPolicy"
                "formatVersion"
                "policies"
                "purposes"
                "surfaces"
                "viewerLevels"
            ]

        expectClosedObject "$" allowed v
        |> Result.bind (fun m ->
            requireField "$" "formatVersion" m
            |> Result.bind (decodeInt32 "$.formatVersion")
            |> Result.bind (fun formatVer ->
                requireNonEmptyString "$" "documentId" m
                |> Result.bind (fun docId ->
                    (match optionalNonEmptyString "$" "effectPolicy" m with
                     | Error e -> Error e
                     | Ok None -> Ok None
                     | Ok(Some epStr) ->
                         PolicyHash.tryParse epStr
                         |> Result.map Some
                         |> Result.mapError (fun e -> "$.effectPolicy: " + e))
                    |> Result.bind (fun effectPolicy ->
                        requireArray "$" "viewerLevels" m
                        |> Result.bind (decodeUniqueStringArray "$.viewerLevels")
                        |> Result.bind (fun viewerLevels ->
                            requireArray "$" "surfaces" m
                            |> Result.bind (decodeUniqueStringArray "$.surfaces")
                            |> Result.bind (fun surfaces ->
                                requireArray "$" "purposes" m
                                |> Result.bind (decodeUniqueStringArray "$.purposes")
                                |> Result.bind (fun purposes ->
                                    (match m.TryFind "adHocPermittedSurfaces" with
                                     | None -> Ok Set.empty
                                     | Some(JArr items) ->
                                         decodeUniqueStringArray "$.adHocPermittedSurfaces" items
                                         |> Result.map Set.ofList
                                     | Some other ->
                                         Error(
                                             "$.adHocPermittedSurfaces: expected array, got "
                                             + JVal.kindName other
                                         ))
                                    |> Result.bind (fun adHocSurfaces ->
                                        requireField "$" "budgets" m
                                        |> Result.bind (expectObject "$.budgets")
                                        |> Result.bind (fun budgetObj ->
                                            let rec loop (acc: Map<string, int64>) rem =
                                                match rem with
                                                | [] -> Ok acc
                                                | (k, bv) :: rest ->
                                                    match validateToken ("$.budgets." + k) k with
                                                    | Error e -> Error e
                                                    | Ok _ ->
                                                        match decodeInt64 ("$.budgets." + k) bv with
                                                        | Ok limit -> loop (acc.Add(k, limit)) rest
                                                        | Error e -> Error e

                                            loop Map.empty (Map.toList budgetObj))
                                        |> Result.bind (fun budgets ->
                                            requireField "$" "policies" m
                                            |> Result.bind (expectObject "$.policies")
                                            |> Result.bind (fun policiesObj ->
                                                let rec loop (acc: Map<string, TrustPolicyRule>) rem =
                                                    match rem with
                                                    | [] -> Ok acc
                                                    | (k, rv) :: rest ->
                                                        match decodePolicyRule ("$.policies." + k) k rv with
                                                        | Ok rule -> loop (acc.Add(k, rule)) rest
                                                        | Error e -> Error e

                                                loop Map.empty (Map.toList policiesObj))
                                            |> Result.bind (fun policies ->
                                                requireField "$" "declassificationRoutines" m
                                                |> Result.bind (expectObject "$.declassificationRoutines")
                                                |> Result.bind (fun routinesObj ->
                                                    let rec loop
                                                        (acc: Map<string, DeclassificationRoutine>)
                                                        rem
                                                        =
                                                        match rem with
                                                        | [] -> Ok acc
                                                        | (k, rv) :: rest ->
                                                            match
                                                                decodeRoutine
                                                                    ("$.declassificationRoutines." + k)
                                                                    k
                                                                    rv
                                                            with
                                                            | Ok routine -> loop (acc.Add(k, routine)) rest
                                                            | Error e -> Error e

                                                    loop Map.empty (Map.toList routinesObj))
                                                |> Result.bind (fun routines ->
                                                    normalizeDocument {
                                                        FormatVersion = formatVer
                                                        DocumentId = docId
                                                        EffectPolicy = effectPolicy
                                                        ViewerLevels = viewerLevels
                                                        Surfaces = surfaces
                                                        Purposes = purposes
                                                        AdHocPermittedSurfaces = adHocSurfaces
                                                        Policies = policies
                                                        DeclassificationRoutines = routines
                                                        Budgets = budgets
                                                    })))))))))))

    /// Parse UTF-8 JSON text strictly and decode a validated `TrustPolicyDocument`.
    let parseDocument (jsonText: string) : Result<TrustPolicyDocument, string> =
        if isNull jsonText then
            Error "policy document JSON text is null"
        else
            match Canonical.read jsonText with
            | Error err -> Error("JSON parse failure: " + DecodeError.describe err)
            | Ok jval -> decodeDocument jval

    /// Encode a `TrustClassification` to its closed canonical `JVal` wire form.
    let encodeClassification (classification: TrustClassification) : JVal =
        match classification with
        | TrustClassification.Surfaceable -> Canonical.typed "surfaceable" []
        | TrustClassification.Internal -> Canonical.typed "internal" []
        | TrustClassification.Restricted policyRef -> Canonical.typed "restricted" [ "policyRef", JStr policyRef ]

    /// Decode a `TrustClassification` from its closed `JVal` wire form.
    let decodeClassification (path: string) (v: JVal) : Result<TrustClassification, string> =
        expectObject path v
        |> Result.bind (fun m ->
            requireNonEmptyString path "$type" m
            |> Result.bind (fun tag ->
                match tag with
                | "surfaceable" ->
                    expectClosedObject path (Set.ofList [ "$type" ]) v
                    |> Result.map (fun _ -> TrustClassification.Surfaceable)
                | "internal" ->
                    expectClosedObject path (Set.ofList [ "$type" ]) v
                    |> Result.map (fun _ -> TrustClassification.Internal)
                | "restricted" ->
                    expectClosedObject path (Set.ofList [ "$type"; "policyRef" ]) v
                    |> Result.bind (requireNonEmptyString path "policyRef")
                    |> Result.map TrustClassification.Restricted
                | unknown -> Error(path + ".$type: unknown classification tag '" + unknown + "'")))

    /// Encode a `DisclosureVerdict` to its closed canonical `JVal` wire form.
    let encodeVerdict (verdict: DisclosureVerdict) : JVal =
        match verdict with
        | DisclosureVerdict.Disclosable -> Canonical.typed "disclosable" []
        | DisclosureVerdict.NotDisclosable policyRef -> Canonical.typed "notDisclosable" [ "policyRef", JStr policyRef ]

    /// Decode a `DisclosureVerdict` from its closed `JVal` wire form.
    let decodeVerdict (path: string) (v: JVal) : Result<DisclosureVerdict, string> =
        expectObject path v
        |> Result.bind (fun m ->
            requireNonEmptyString path "$type" m
            |> Result.bind (fun tag ->
                match tag with
                | "disclosable" ->
                    expectClosedObject path (Set.ofList [ "$type" ]) v
                    |> Result.map (fun _ -> DisclosureVerdict.Disclosable)
                | "notDisclosable" ->
                    expectClosedObject path (Set.ofList [ "$type"; "policyRef" ]) v
                    |> Result.bind (requireNonEmptyString path "policyRef")
                    |> Result.map DisclosureVerdict.NotDisclosable
                | unknown -> Error(path + ".$type: unknown verdict tag '" + unknown + "'")))

    /// Encode a `TaintLabel` to its closed canonical `JVal` wire form.
    let encodeTaintLabel (label: TaintLabel) : JVal =
        JObj [
            "adHocDerived", JBool label.AdHocDerived
            "policyRefs", encodeSet label.PolicyRefs
        ]

    /// Decode a `TaintLabel` from its closed canonical `JVal` wire form.
    let decodeTaintLabel (path: string) (v: JVal) : Result<TaintLabel, string> =
        expectClosedObject path (Set.ofList [ "adHocDerived"; "policyRefs" ]) v
        |> Result.bind (fun m ->
            requireField path "adHocDerived" m
            |> Result.bind (function
                | JBool b -> Ok b
                | other -> Error(path + ".adHocDerived: expected boolean, got " + JVal.kindName other))
            |> Result.bind (fun adHoc ->
                requireArray path "policyRefs" m
                |> Result.bind (decodeUniqueStringArray (path + ".policyRefs"))
                |> Result.map (fun refs -> {
                    Refs = Set.ofList refs
                    AdHoc = adHoc
                })))

    /// Encode an `OnTaintedAuthority` value to its canonical wire token (`"deny"` or `"requireApproval"`).
    let encodeOnTaintedAuthority (action: OnTaintedAuthority) : string =
        match action with
        | OnTaintedAuthority.Deny -> "deny"
        | OnTaintedAuthority.RequireApproval -> "requireApproval"

    /// Decode an `OnTaintedAuthority` value from its canonical wire token.
    let decodeOnTaintedAuthority (path: string) (v: JVal) : Result<OnTaintedAuthority, string> =
        match v with
        | JStr "deny" -> Ok OnTaintedAuthority.Deny
        | JStr "requireApproval" -> Ok OnTaintedAuthority.RequireApproval
        | JStr unknown ->
            Error(
                path
                + ": unknown onTaintedAuthority '"
                + unknown
                + "' (expected 'deny' or 'requireApproval')"
            )
        | other -> Error(path + ": expected string, got " + JVal.kindName other)

    /// Encode an `ActionTaintCeiling` to its closed canonical `JVal` wire form.
    let encodeActionTaintCeiling (ceiling: ActionTaintCeiling) : JVal =
        JObj [
            "maxPermittedTaint", encodeTaintLabel ceiling.MaxPermittedTaint
            "onTaintedAuthority", JStr(encodeOnTaintedAuthority ceiling.OnTaintedAuthority)
        ]

    /// Decode an `ActionTaintCeiling` from its closed canonical `JVal` wire form.
    let decodeActionTaintCeiling (path: string) (v: JVal) : Result<ActionTaintCeiling, string> =
        expectClosedObject path (Set.ofList [ "maxPermittedTaint"; "onTaintedAuthority" ]) v
        |> Result.bind (fun m ->
            requireField path "maxPermittedTaint" m
            |> Result.bind (decodeTaintLabel (path + ".maxPermittedTaint"))
            |> Result.bind (fun maxTaint ->
                requireField path "onTaintedAuthority" m
                |> Result.bind (decodeOnTaintedAuthority (path + ".onTaintedAuthority"))
                |> Result.map (fun onTainted -> {
                    MaxPermittedTaint = maxTaint
                    OnTaintedAuthority = onTainted
                })))

    /// Validate and normalise an `EffectTaintPolicyTable` (`formatVersion = 1`).
    let normalizeEffectTaintTable (table: EffectTaintPolicyTable) : Result<EffectTaintPolicyTable, string> =
        if table.FormatVersion <> 1 then
            Error(
                "$.formatVersion: unsupported EffectTaintPolicyTable formatVersion "
                + string table.FormatVersion
                + " (expected 1)"
            )
        else
            let validateCeilingRefs (path: string) (ceiling: ActionTaintCeiling) : Result<ActionTaintCeiling, string> =
                validateTokenSet (path + ".maxPermittedTaint.policyRefs") ceiling.MaxPermittedTaint.PolicyRefs
                |> Result.map (fun _ -> ceiling)

            let validateCeilingMap
                (basePath: string)
                (entries: Map<string, ActionTaintCeiling>)
                : Result<Map<string, ActionTaintCeiling>, string> =
                let rec loop (acc: Map<string, ActionTaintCeiling>) rem =
                    match rem with
                    | [] -> Ok acc
                    | (k, c) :: rest ->
                        let cPath = basePath + "." + k

                        match validateToken cPath k with
                        | Error e -> Error e
                        | Ok validKey ->
                            match validateCeilingRefs cPath c with
                            | Error e -> Error e
                            | Ok validCeiling -> loop (acc.Add(validKey, validCeiling)) rest

                loop Map.empty (Map.toList entries)

            (match table.DefaultCeiling with
             | None -> Ok None
             | Some dc -> validateCeilingRefs "$.defaultCeiling" dc |> Result.map Some)
            |> Result.bind (fun normDefault ->
                validateCeilingMap "$.actionCeilings" table.ActionCeilings
                |> Result.bind (fun normActions ->
                    validateCeilingMap "$.classCeilings" table.ClassCeilings
                    |> Result.map (fun normClasses -> {
                        FormatVersion = 1
                        EffectPolicy = table.EffectPolicy
                        DefaultCeiling = normDefault
                        ActionCeilings = normActions
                        ClassCeilings = normClasses
                    })))

    /// Encode a valid `EffectTaintPolicyTable` into its canonical `JVal` AST.
    let encodeEffectTaintTable (table: EffectTaintPolicyTable) : Result<JVal, string> =
        normalizeEffectTaintTable table
        |> Result.map (fun norm ->
            let sortedActions =
                norm.ActionCeilings
                |> Map.toList
                |> List.sortWith (fun (a, _) (b, _) -> TrustTextHelpers.compareOrdinal a b)
                |> List.map (fun (k, c) -> k, encodeActionTaintCeiling c)

            let sortedClasses =
                norm.ClassCeilings
                |> Map.toList
                |> List.sortWith (fun (a, _) (b, _) -> TrustTextHelpers.compareOrdinal a b)
                |> List.map (fun (k, c) -> k, encodeActionTaintCeiling c)

            let fields = [
                yield "actionCeilings", JObj sortedActions
                yield "classCeilings", JObj sortedClasses
                match norm.DefaultCeiling with
                | Some dc -> yield "defaultCeiling", encodeActionTaintCeiling dc
                | None -> ()
                yield "effectPolicy", JStr norm.EffectPolicy.Value
                yield "formatVersion", JInt norm.FormatVersion
            ]

            JObj fields)

    /// Render a valid `EffectTaintPolicyTable` to canonical UTF-8 JSON text under `Rendering.CrossHost`.
    let renderEffectTaintTable (table: EffectTaintPolicyTable) : Result<string, string> =
        encodeEffectTaintTable table
        |> Result.bind (Canonical.tryWrite Rendering.CrossHost)

    /// Decode and validate an `EffectTaintPolicyTable` from a closed `JVal` AST.
    let decodeEffectTaintTable (v: JVal) : Result<EffectTaintPolicyTable, string> =
        let allowed =
            Set.ofList [
                "actionCeilings"
                "classCeilings"
                "defaultCeiling"
                "effectPolicy"
                "formatVersion"
            ]

        expectClosedObject "$" allowed v
        |> Result.bind (fun m ->
            requireField "$" "formatVersion" m
            |> Result.bind (decodeInt32 "$.formatVersion")
            |> Result.bind (fun formatVer ->
                requireNonEmptyString "$" "effectPolicy" m
                |> Result.bind (fun epStr ->
                    Fuaran.Policy.PolicyHash.tryParse epStr
                    |> Result.mapError (fun e -> "$.effectPolicy: " + e))
                |> Result.bind (fun effectPolicy ->
                    (match m.TryFind "defaultCeiling" with
                     | None -> Ok None
                     | Some dcVal -> decodeActionTaintCeiling "$.defaultCeiling" dcVal |> Result.map Some)
                    |> Result.bind (fun defaultCeiling ->
                        let decodeCeilingMap (fieldName: string) : Result<Map<string, ActionTaintCeiling>, string> =
                            match m.TryFind fieldName with
                            | None -> Ok Map.empty
                            | Some mapVal ->
                                expectObject ("$." + fieldName) mapVal
                                |> Result.bind (fun entries ->
                                    let rec loop (acc: Map<string, ActionTaintCeiling>) rem =
                                        match rem with
                                        | [] -> Ok acc
                                        | (k, cv) :: rest ->
                                            match decodeActionTaintCeiling ("$." + fieldName + "." + k) cv with
                                            | Ok c -> loop (acc.Add(k, c)) rest
                                            | Error e -> Error e

                                    loop Map.empty (Map.toList entries))

                        decodeCeilingMap "actionCeilings"
                        |> Result.bind (fun actionCeilings ->
                            decodeCeilingMap "classCeilings"
                            |> Result.bind (fun classCeilings ->
                                normalizeEffectTaintTable {
                                    FormatVersion = formatVer
                                    EffectPolicy = effectPolicy
                                    DefaultCeiling = defaultCeiling
                                    ActionCeilings = actionCeilings
                                    ClassCeilings = classCeilings
                                }))))))

    /// Parse UTF-8 JSON text strictly and decode a validated `EffectTaintPolicyTable`.
    let parseEffectTaintTable (jsonText: string) : Result<EffectTaintPolicyTable, string> =
        if isNull jsonText then
            Error "effect taint policy table JSON text is null"
        else
            match Canonical.read jsonText with
            | Error err -> Error("JSON parse failure: " + DecodeError.describe err)
            | Ok jval -> decodeEffectTaintTable jval
