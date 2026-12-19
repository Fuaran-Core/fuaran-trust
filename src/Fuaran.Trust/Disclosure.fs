// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

namespace Fuaran.Trust

open System

/// Pure fail-closed disclosure evaluation over `TrustPolicyDocument` and ordered viewer-level data vocabularies.
[<RequireQualifiedAccess>]
module DisclosureEgress =

    /// Return the zero-based privilege index of `viewerLevel` in `doc.ViewerLevels`, or `None` when undeclared.
    let tryViewerLevelIndex (doc: TrustPolicyDocument) (viewerLevel: string) : int option =
        if isNull viewerLevel then
            None
        else
            doc.ViewerLevels |> List.tryFindIndex (fun declared -> declared = viewerLevel)

    /// Detailed pure disclosure evaluation returning both the binary `DisclosureVerdict` and the exact fail-closed `DisclosureRefusalReason` when denied.
    let evaluateDetailed
        (doc: TrustPolicyDocument)
        (context: EgressContext)
        (classification: TrustClassification)
        : DisclosureVerdict * DisclosureRefusalReason option =
        match TrustCodec.normalizeDocument doc with
        | Error detail ->
            DisclosureVerdict.NotDisclosable "invalid-policy-document",
            Some(DisclosureRefusalReason.InvalidDocument detail)
        | Ok normDoc ->
            let surface = if isNull context.Surface then "" else context.Surface

            if surface.Length = 0 || not (List.contains surface normDoc.Surfaces) then
                DisclosureVerdict.NotDisclosable("undeclared-surface:" + surface),
                Some(DisclosureRefusalReason.UndeclaredSurface surface)
            else
                let purposeCheck =
                    match context.Purpose with
                    | None -> Ok()
                    | Some p ->
                        let pSafe = if isNull p then "" else p

                        if pSafe.Length = 0 || not (List.contains pSafe normDoc.Purposes) then
                            Error(
                                DisclosureVerdict.NotDisclosable("undeclared-purpose:" + pSafe),
                                DisclosureRefusalReason.UndeclaredPurpose pSafe
                            )
                        else
                            Ok()

                match purposeCheck with
                | Error(verdict, reason) -> verdict, Some reason
                | Ok() ->
                    let viewerCheck =
                        match context.ViewerLevel with
                        | None -> Ok None
                        | Some v ->
                            let vSafe = if isNull v then "" else v

                            match tryViewerLevelIndex normDoc vSafe with
                            | None ->
                                Error(
                                    DisclosureVerdict.NotDisclosable("undeclared-viewer-level:" + vSafe),
                                    DisclosureRefusalReason.UndeclaredViewerLevel vSafe
                                )
                            | Some idx -> Ok(Some(vSafe, idx))

                    match viewerCheck with
                    | Error(verdict, reason) -> verdict, Some reason
                    | Ok resolvedViewer ->
                        match classification with
                        | TrustClassification.Internal ->
                            DisclosureVerdict.NotDisclosable "Internal",
                            Some DisclosureRefusalReason.InternalClassification
                        | TrustClassification.Surfaceable -> DisclosureVerdict.Disclosable, None
                        | TrustClassification.Restricted rawRef ->
                            let policyRef = if isNull rawRef then "" else rawRef

                            if policyRef.Length = 0 then
                                DisclosureVerdict.NotDisclosable "unknown-policy",
                                Some(DisclosureRefusalReason.UnknownPolicyRef "")
                            else
                                match normDoc.Policies.TryFind policyRef with
                                | None ->
                                    DisclosureVerdict.NotDisclosable policyRef,
                                    Some(DisclosureRefusalReason.UnknownPolicyRef policyRef)
                                | Some rule ->
                                    if not (rule.PermittedSurfaces.Contains surface) then
                                        DisclosureVerdict.NotDisclosable policyRef,
                                        Some(DisclosureRefusalReason.SurfaceNotPermitted policyRef)
                                    else
                                        let rulePurposeOk =
                                            match rule.PermittedPurposes, context.Purpose with
                                            | None, _ -> Ok()
                                            | Some _, None -> Error(DisclosureRefusalReason.PurposeRequired policyRef)
                                            | Some allowed, Some p when allowed.Contains p -> Ok()
                                            | Some _, Some p ->
                                                Error(DisclosureRefusalReason.PurposeNotPermitted(policyRef, p))

                                        match rulePurposeOk with
                                        | Error reason -> DisclosureVerdict.NotDisclosable policyRef, Some reason
                                        | Ok() ->
                                            match rule.MinimumViewerLevel, resolvedViewer with
                                            | None, _ -> DisclosureVerdict.Disclosable, None
                                            | Some minLevel, None ->
                                                DisclosureVerdict.NotDisclosable policyRef,
                                                Some(DisclosureRefusalReason.ViewerLevelRequired(policyRef, minLevel))
                                            | Some minLevel, Some(actualLevel, actualIdx) ->
                                                match tryViewerLevelIndex normDoc minLevel with
                                                | None ->
                                                    DisclosureVerdict.NotDisclosable "invalid-policy-document",
                                                    Some(
                                                        DisclosureRefusalReason.InvalidDocument(
                                                            "undeclared minimumViewerLevel '" + minLevel + "'"
                                                        )
                                                    )
                                                | Some minIdx ->
                                                    if actualIdx >= minIdx then
                                                        DisclosureVerdict.Disclosable, None
                                                    else
                                                        DisclosureVerdict.NotDisclosable policyRef,
                                                        Some(
                                                            DisclosureRefusalReason.ViewerLevelInsufficient(
                                                                policyRef,
                                                                actualLevel,
                                                                minLevel
                                                            )
                                                        )

    /// Pure fail-closed binary disclosure predicate over a `TrustPolicyDocument`, `EgressContext`, and `TrustClassification`.
    let evaluate
        (doc: TrustPolicyDocument)
        (context: EgressContext)
        (classification: TrustClassification)
        : DisclosureVerdict =
        fst (evaluateDetailed doc context classification)

/// Generic population fold and summary-statistics magnitude suppression over ranked items.
[<RequireQualifiedAccess>]
module PopulationDisclosure =

    /// Partition a ranked list of items by `verdictFor (idOf item)`, preserving true one-based ranks on disclosable items
    /// and emitting only value-blind counts grouped and ordinally sorted by policy reference for withheld items.
    let fold<'Item>
        (idOf: 'Item -> string)
        (verdictFor: string -> DisclosureVerdict)
        (ranked: 'Item list)
        : PopulationDisclosure<'Item> =
        let judged =
            ranked |> List.mapi (fun idx item -> idx + 1, item, verdictFor (idOf item))

        let disclosable =
            judged
            |> List.choose (fun (rank, item, verdict) ->
                match verdict with
                | DisclosureVerdict.Disclosable -> Some(rank, item)
                | DisclosureVerdict.NotDisclosable _ -> None)

        let withheldRefs =
            judged
            |> List.choose (fun (_, _, verdict) ->
                match verdict with
                | DisclosureVerdict.Disclosable -> None
                | DisclosureVerdict.NotDisclosable policyRef -> Some policyRef)

        let withheldByPolicy =
            withheldRefs
            |> List.countBy id
            |> List.sortWith (fun (a, _) (b, _) -> TrustTextHelpers.compareOrdinal a b)

        {
            Disclosable = disclosable
            WithheldCount = List.length withheldRefs
            WithheldByPolicy = withheldByPolicy
        }

    /// Return `true` whenever at least one item in `disclosure` was withheld.
    let valuesWithheld<'Item> (disclosure: PopulationDisclosure<'Item>) : bool = disclosure.WithheldCount > 0

    /// Strip value-revealing magnitudes (`Minimum`, `Maximum`, `Mean`) while preserving existence-level metadata.
    let existenceOnly<'Magnitude, 'Existence>
        (stats: PopulationStats<'Magnitude, 'Existence>)
        : PopulationStats<'Magnitude, 'Existence> =
        {
            stats with
                Minimum = None
                Maximum = None
                Mean = None
        }

    /// Gate summary statistics by `disclosure`: magnitudes ride solely when zero items were withheld.
    let disclosedStats<'Item, 'Magnitude, 'Existence>
        (disclosure: PopulationDisclosure<'Item>)
        (stats: PopulationStats<'Magnitude, 'Existence>)
        : PopulationStats<'Magnitude, 'Existence> =
        if valuesWithheld disclosure then
            existenceOnly stats
        else
            stats
