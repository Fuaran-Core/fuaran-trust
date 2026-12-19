// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

namespace Fuaran.Trust.Room

/// Pure, Fact-free `ReleaseGrid` statistical noninterference evaluator enforcing distinct respondent $k$-thresholds,
/// exact-integer $(n, k)$-concentration dominance, margin-rollup complementary suppression, and pairwise overlapping
/// tracker-differencing fixpoint propagation.
[<RequireQualifiedAccess>]
module ReleaseGrid =

    type private AggregatedCell = {
        CellId: string
        Respondents: Set<string>
        DistinctCount: int
        TotalMagnitude: bigint
        TopNMagnitude: bigint
    }

    /// Exact integer $(n, k)$-concentration dominance check: returns `true` iff `topNSum * scaleDenom > totalSum * maxShareNum`.
    let isDominated (topNSum: bigint) (totalSum: bigint) (maxShareNumerator: int64) (scaleDenominator: int64) : bool =
        topNSum * bigint scaleDenominator > totalSum * bigint maxShareNumerator

    /// Pairwise overlapping tracker-differencing conflict check between two distinct cells' respondent sets `sA` and `sB`.
    /// Disjoint cells (`|sA ∩ sB| = 0`) do not conflict; overlapping cells conflict whenever `|sA ∩ sB| < kMin`,
    /// `|sA △ sB| < kMin` (including exact-clone zero-residual `sA = sB`), `0 < |sA \ sB| < kMin`, or `0 < |sB \ sA| < kMin`.
    let hasTrackerConflict (kMin: int) (sA: Set<string>) (sB: Set<string>) : bool =
        let interCount = (Set.intersect sA sB).Count

        if interCount = 0 then
            false
        else
            let diffAB = (Set.difference sA sB).Count
            let diffBA = (Set.difference sB sA).Count
            let symDiff = diffAB + diffBA

            interCount < kMin
            || symDiff < kMin
            || (diffAB > 0 && diffAB < kMin)
            || (diffBA > 0 && diffBA < kMin)

    let private sumTopN (n: int) (magnitudes: bigint list) : bigint =
        if n <= 0 || magnitudes.IsEmpty then
            0I
        else
            let sortedDesc = magnitudes |> List.sortWith (fun a b -> compare b a)

            let rec takeSum remaining count acc =
                if count <= 0 then
                    acc
                else
                    match remaining with
                    | [] -> acc
                    | x :: rest -> takeSum rest (count - 1) (acc + x)

            takeSum sortedDesc n 0I

    let private aggregateCell
        (dominanceN: int)
        (cellId: string)
        (contributions: RespondentContribution list)
        : Result<AggregatedCell, RoomError> =
        if isNull (box contributions) then
            Error(RoomError.InvalidReleaseGrid("$.dataset." + cellId + ": contributions list is null"))
        else
            let rec loop idx (byRespondent: Map<string, bigint>) rem =
                match rem with
                | [] -> Ok byRespondent
                | (c: RespondentContribution) :: rest ->
                    let path = "$.dataset." + cellId + "[" + string idx + "]"

                    if not (RoomHelpers.isValidToken c.RespondentId) then
                        Error(
                            RoomError.InvalidReleaseGrid(path + ".respondentId: must be a non-empty valid UTF-8 string")
                        )
                    elif c.Magnitude < 0L || c.Magnitude > RoomHelpers.MaxSafeJsonInteger then
                        Error(RoomError.InvalidReleaseGrid(path + ".magnitude: must be between 0 and 9007199254740991"))
                    else
                        let prev =
                            match byRespondent.TryFind c.RespondentId with
                            | Some v -> v
                            | None -> 0I

                        loop (idx + 1) (byRespondent.Add(c.RespondentId, prev + bigint c.Magnitude)) rest

            loop 0 Map.empty contributions
            |> Result.bind (fun grouped ->
                let entries = Map.toList grouped
                let respondents = entries |> List.map fst |> Set.ofList
                let magnitudes = entries |> List.map snd
                let total = magnitudes |> List.fold (+) 0I

                if total > bigint RoomHelpers.MaxSafeJsonInteger then
                    Error(
                        RoomError.InvalidReleaseGrid(
                            "$.dataset."
                            + cellId
                            + ": total cell magnitude exceeds safe JSON integer ceiling"
                        )
                    )
                else
                    Ok {
                        CellId = cellId
                        Respondents = respondents
                        DistinctCount = respondents.Count
                        TotalMagnitude = total
                        TopNMagnitude = sumTopN dominanceN magnitudes
                    })

    let private pickSmallestCountThenId (byId: Map<string, AggregatedCell>) (candidates: string list) : string =
        match candidates with
        | [] -> failwith "internal invariant: pickSmallestCountThenId called on empty candidate list"
        | first :: rest ->
            let rec loop bestId bestCount rem =
                match rem with
                | [] -> bestId
                | cid :: tail ->
                    let cnt = byId.[cid].DistinctCount

                    if
                        cnt < bestCount
                        || (cnt = bestCount && RoomHelpers.compareOrdinal cid bestId < 0)
                    then
                        loop cid cnt tail
                    else
                        loop bestId bestCount tail

            loop first byId.[first].DistinctCount rest

    let private stepSuppress
        (spec: ReleaseGridSpec)
        (byId: Map<string, AggregatedCell>)
        (suppressed: Set<string>)
        : Set<string> =
        let unsuppressed =
            spec.CellIds |> List.filter (fun cid -> not (suppressed.Contains cid))

        let mutable next = suppressed

        // 1. Pairwise overlapping tracker-differencing over currently unsuppressed cells
        for cidA in unsuppressed do
            let sA = byId.[cidA].Respondents

            for cidB in unsuppressed do
                if cidA <> cidB && hasTrackerConflict spec.KMin sA byId.[cidB].Respondents then
                    next <- next.Add(cidA).Add(cidB)

        // 2. Margin-rollup complementary suppression evaluated over `suppressed`
        for rollup in spec.Rollups do
            let p = rollup.ParentCellId
            let cs = rollup.ChildCellIds
            let pSuppressed = suppressed.Contains p
            let supChildren = cs |> List.filter (fun c -> suppressed.Contains c)
            let unsupChildren = cs |> List.filter (fun c -> not (suppressed.Contains c))

            match cs with
            | [] -> ()
            | [ onlyChild ] ->
                if suppressed.Contains onlyChild && not pSuppressed then
                    next <- next.Add p
                elif pSuppressed && not (suppressed.Contains onlyChild) then
                    next <- next.Add onlyChild
            | _ ->
                if not pSuppressed && supChildren.Length = 1 then
                    let chosen = pickSmallestCountThenId byId unsupChildren
                    next <- next.Add chosen
                elif pSuppressed && supChildren.Length = 0 then
                    let chosen = pickSmallestCountThenId byId unsupChildren
                    next <- next.Add chosen

        next

    let rec private fixpointSuppress
        (spec: ReleaseGridSpec)
        (byId: Map<string, AggregatedCell>)
        (suppressed: Set<string>)
        : Set<string> =
        let next = stepSuppress spec byId suppressed

        if next.Count = suppressed.Count then
            suppressed
        else
            fixpointSuppress spec byId next

    /// Evaluate a pre-committed `ReleaseGridSpec` over `dataset`, returning released counts/magnitudes and uniform `Withheld` markers.
    let evaluate (spec: ReleaseGridSpec) (dataset: CellDataset list) : Result<ReleaseGridEvaluation, RoomError> =
        if isNull (box dataset) then
            Error(RoomError.InvalidReleaseGrid "$.dataset: dataset list is null")
        else
            RoomCodec.normalizeGridSpec spec
            |> Result.bind (fun normSpec ->
                RoomCodec.gridContentHash normSpec
                |> Result.bind (fun gridDigest ->
                    let declaredSet = Set.ofList normSpec.CellIds

                    let rec indexDataset idx (seen: Map<string, RespondentContribution list>) rem =
                        match rem with
                        | [] -> Ok seen
                        | (entry: CellDataset) :: rest ->
                            if not (RoomHelpers.isValidToken entry.CellId) then
                                Error(
                                    RoomError.InvalidReleaseGrid(
                                        "$.dataset[" + string idx + "].cellId: must be a non-empty valid UTF-8 string"
                                    )
                                )
                            elif not (declaredSet.Contains entry.CellId) then
                                Error(
                                    RoomError.InvalidReleaseGrid(
                                        "$.dataset[" + string idx + "].cellId: undeclared cell '" + entry.CellId + "'"
                                    )
                                )
                            elif seen.ContainsKey entry.CellId then
                                Error(
                                    RoomError.InvalidReleaseGrid(
                                        "$.dataset["
                                        + string idx
                                        + "].cellId: duplicate dataset entry for cell '"
                                        + entry.CellId
                                        + "'"
                                    )
                                )
                            else
                                indexDataset (idx + 1) (seen.Add(entry.CellId, entry.Contributions)) rest

                    indexDataset 0 Map.empty dataset
                    |> Result.bind (fun rawByCell ->
                        let rec aggregateAll (acc: Map<string, AggregatedCell>) rem =
                            match rem with
                            | [] -> Ok acc
                            | cid :: rest ->
                                let contribs =
                                    match rawByCell.TryFind cid with
                                    | Some cs -> cs
                                    | None -> []

                                match aggregateCell normSpec.DominanceN cid contribs with
                                | Error e -> Error e
                                | Ok agg -> aggregateAll (acc.Add(cid, agg)) rest

                        aggregateAll Map.empty normSpec.CellIds
                        |> Result.map (fun byId ->
                            let primarySuppressed =
                                normSpec.CellIds
                                |> List.filter (fun cid ->
                                    let cell = byId.[cid]

                                    cell.DistinctCount < normSpec.KMin
                                    || (cell.DistinctCount > 0
                                        && isDominated
                                            cell.TopNMagnitude
                                            cell.TotalMagnitude
                                            normSpec.MaxShareNumerator
                                            normSpec.ScaleDenominator))
                                |> Set.ofList

                            let finalSuppressed = fixpointSuppress normSpec byId primarySuppressed

                            let mutable releasedCount = 0
                            let mutable withheldCount = 0

                            let evaluatedCells =
                                normSpec.CellIds
                                |> List.map (fun cid ->
                                    if finalSuppressed.Contains cid then
                                        withheldCount <- withheldCount + 1

                                        {
                                            CellId = cid
                                            Outcome = CellOutcome.Withheld
                                        }
                                    else
                                        releasedCount <- releasedCount + 1
                                        let cell = byId.[cid]

                                        {
                                            CellId = cid
                                            Outcome =
                                                CellOutcome.Released {
                                                    DistinctCount = cell.DistinctCount
                                                    TotalMagnitude = int64 cell.TotalMagnitude
                                                }
                                        })

                            {
                                GridDigest = gridDigest
                                Cells = evaluatedCells
                                ReleasedCellCount = releasedCount
                                WithheldCellCount = withheldCount
                            }))))
