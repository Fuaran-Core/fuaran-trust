// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

namespace Fuaran.Trust

open System

/// Product join-semilattice operations and executable algebraic law verifiers for `TaintLabel`.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module TaintLabel =

    /// Clean bottom element: zero policy references and `AdHocDerived = false`.
    let bottom: TaintLabel = { Refs = Set.empty; AdHoc = false }

    /// Ephemeral scratch-upload taint element: zero policy references and `AdHocDerived = true`.
    let adHoc: TaintLabel = { Refs = Set.empty; AdHoc = true }

    /// Construct a `TaintLabel` carrying a single policy reference and `AdHocDerived = false`.
    let ofPolicyRef (policyRef: string) : TaintLabel = {
        Refs = Set.singleton policyRef
        AdHoc = false
    }

    /// Construct a `TaintLabel` from a sequence of policy references with `AdHocDerived = false`.
    let ofPolicyRefs (policyRefs: seq<string>) : TaintLabel = {
        Refs = Set.ofSeq policyRefs
        AdHoc = false
    }

    /// Construct a `TaintLabel` from explicit policy references and an `adHocDerived` flag.
    let create (policyRefs: seq<string>) (adHocDerived: bool) : TaintLabel = {
        Refs = Set.ofSeq policyRefs
        AdHoc = adHocDerived
    }

    /// Return the distinct policy references carried by `label` in ascending UTF-16 code-unit order.
    let policyRefs (label: TaintLabel) : string list =
        label.Refs |> Set.toList |> TrustTextHelpers.sortOrdinal

    /// Return `true` when `label` carries ephemeral ad-hoc scratch taint.
    let hasAdHoc (label: TaintLabel) : bool = label.AdHoc

    /// Return `true` iff `label` equals `bottom` (zero policy references and `AdHocDerived = false`).
    let isBottom (label: TaintLabel) : bool =
        Set.isEmpty label.Refs && not label.AdHoc

    /// Return `true` when `label` carries `policyRef`.
    let contains (policyRef: string) (label: TaintLabel) : bool = Set.contains policyRef label.Refs

    /// Least upper bound in the product lattice: union of policy references and logical OR of `AdHocDerived`.
    let join (left: TaintLabel) (right: TaintLabel) : TaintLabel = {
        Refs = Set.union left.Refs right.Refs
        AdHoc = left.AdHoc || right.AdHoc
    }

    /// Least upper bound over a sequence of `TaintLabel` values (`bottom` when empty).
    let joinAll (labels: seq<TaintLabel>) : TaintLabel = Seq.fold join bottom labels

    /// Product-lattice partial order (`left <= right` iff `join left right = right`).
    let below (left: TaintLabel) (right: TaintLabel) : bool = join left right = right

    /// Declassification narrowing operator: drops policy references for which `clears` returns `true`
    /// while preserving `AdHocDerived` monotonically (`AdHocDerived` is never cleared by declassification).
    let narrowsTo (clears: string -> bool) (label: TaintLabel) : TaintLabel = {
        Refs = label.Refs |> Set.filter (clears >> not)
        AdHoc = label.AdHoc
    }

    /// Return the sorted policy references that `narrowsTo clears` drops from `label`.
    let clearedBy (clears: string -> bool) (label: TaintLabel) : string list =
        label.Refs |> Set.filter clears |> Set.toList |> TrustTextHelpers.sortOrdinal

    /// Render `label` canonically for diagnostics and law-failure reporting.
    let render (label: TaintLabel) : string =
        let refsText = String.concat "," (policyRefs label)
        sprintf "{refs=[%s]; adHoc=%b}" refsText label.AdHoc

    /// Enumerate all `2 * 2^|policyRefs|` elements of the finite product lattice over `declaredRefs`.
    let vocabulary (declaredRefs: string list) : TaintLabel list =
        let distinctRefs = TrustTextHelpers.sortUniqueOrdinal declaredRefs

        let rec subsets rem =
            match rem with
            | [] -> [ [] ]
            | r :: rest ->
                let tail = subsets rest
                tail @ (tail |> List.map (fun s -> r :: s))

        [
            for sub in subsets distinctRefs do
                yield create sub false
                yield create sub true
        ]

    /// Check the join-semilattice laws over `labels` for a candidate binary operator `j`, returning one message per failure.
    let joinLawFailuresOf (j: TaintLabel -> TaintLabel -> TaintLabel) (labels: TaintLabel list) : string list =
        let leq a b = j a b = b

        [
            for a in labels do
                if j bottom a <> a then
                    yield sprintf "left-identity failed for %s" (render a)

                if j a bottom <> a then
                    yield sprintf "right-identity failed for %s" (render a)

                if j a a <> a then
                    yield sprintf "idempotence failed for %s" (render a)

                for b in labels do
                    if j a b <> j b a then
                        yield sprintf "commutativity failed for %s and %s" (render a) (render b)

                    if not (leq a (j a b)) || not (leq b (j a b)) then
                        yield sprintf "upper-bound failed for %s and %s" (render a) (render b)

                    for c in labels do
                        if j (j a b) c <> j a (j b c) then
                            yield sprintf "associativity failed for %s, %s, %s" (render a) (render b) (render c)
        ]

    /// Check the join-semilattice laws over `labels` for `TaintLabel.join`.
    let joinLawFailures (labels: TaintLabel list) : string list = joinLawFailuresOf join labels

    /// Check narrowing laws (descent, idempotence, monotonicity, unscathed non-cleared refs, and `AdHocDerived` preservation) for candidate `narrow`.
    let narrowingLawFailuresOf
        (narrow: (string -> bool) -> TaintLabel -> TaintLabel)
        (clears: string -> bool)
        (labels: TaintLabel list)
        : string list =
        [
            for a in labels do
                let na = narrow clears a

                if not (below na a) then
                    yield sprintf "narrowing raised label %s to %s" (render a) (render na)

                if narrow clears na <> na then
                    yield sprintf "narrowing not idempotent on %s" (render a)

                if a.AdHoc && not na.AdHoc then
                    yield sprintf "narrowing illegally cleared AdHocDerived on %s" (render a)

                for r in a.Refs do
                    if not (clears r) && not (na.Refs.Contains r) then
                        yield sprintf "narrowing dropped non-cleared policy '%s' from %s" r (render a)

                for b in labels do
                    if below a b && not (below na (narrow clears b)) then
                        yield sprintf "narrowing violated monotonicity for %s <= %s" (render a) (render b)
        ]

    /// Check narrowing laws over `labels` for `TaintLabel.narrowsTo`.
    let narrowingLawFailures (clears: string -> bool) (labels: TaintLabel list) : string list =
        narrowingLawFailuresOf narrowsTo clears labels

/// Single entitlement predicate for version-narrowed and contributor-scoped declassification routines.
[<RequireQualifiedAccess>]
module RoutineEntitlement =

    /// Decide whether `routine` crossed at `crossedVersion` is entitled to clear `policyRef` under `doc`.
    /// - Empty `routine.Versions` clears all versions (`unnarrowed_is_version_blind`).
    /// - Non-empty `routine.Versions` clears only named versions and never `None` (`unnamed_version_clears_nothing`).
    /// - Unscoped policies clear under any declared routine at a matching version; contributor-scoped policies clear
    ///   solely when `routine.AcceptedScopes` names that policy's `ContributorScope`. Unknown policy references never clear.
    let clears
        (doc: TrustPolicyDocument)
        (routine: DeclassificationRoutine)
        (crossedVersion: string option)
        (policyRef: string)
        : bool =
        let versionMatches =
            if Set.isEmpty routine.Versions then
                true
            else
                match crossedVersion with
                | Some v -> routine.Versions.Contains v
                | None -> false

        versionMatches
        && match doc.Policies.TryFind policyRef with
           | None -> false
           | Some rule ->
               match rule.ContributorScope with
               | None -> true
               | Some party -> routine.AcceptedScopes.Contains party

/// Pure transform-step algebra computing `TaintLabel` values directly from pipeline structure (`ComputedLineage`).
[<RequireQualifiedAccess>]
type TransformStep<'Source> =
    /// Unary frame transform (filter, projection, sort, group, window) reading only the current working frame.
    | Unary
    /// Relational join combining the working frame with `rightSource`.
    | Join of rightSource: 'Source
    /// Deterministic operation crossing `(operationId, versionOpt)` eligible for declared declassification narrowing.
    | Operation of operationId: string * version: string option

[<RequireQualifiedAccess>]
module TransformTaint =

    /// Apply one `TransformStep` to `currentLabel` under `doc` and source labelling witness `labelOfSource`.
    let applyStep<'Source>
        (doc: TrustPolicyDocument)
        (labelOfSource: 'Source -> TaintLabel)
        (currentLabel: TaintLabel)
        (step: TransformStep<'Source>)
        : TaintLabel =
        match step with
        | TransformStep.Unary -> currentLabel
        | TransformStep.Join rightSource -> TaintLabel.join currentLabel (labelOfSource rightSource)
        | TransformStep.Operation(opId, verOpt) ->
            match doc.DeclassificationRoutines.TryFind opId with
            | None -> currentLabel
            | Some routine -> TaintLabel.narrowsTo (RoutineEntitlement.clears doc routine verOpt) currentLabel

    /// Fold a pipeline `(rootSource, steps)` to its exact output `TaintLabel`.
    let evaluatePipeline<'Source>
        (doc: TrustPolicyDocument)
        (labelOfSource: 'Source -> TaintLabel)
        (rootSource: 'Source)
        (steps: TransformStep<'Source> list)
        : TaintLabel =
        List.fold (applyStep doc labelOfSource) (labelOfSource rootSource) steps

/// Pure lineage taint analysis over abstract `TrustNode` derivation graphs with `ComputedLineage` vs `LineageInferred` honesty.
[<RequireQualifiedAccess>]
module TrustTaint =

    /// Prefix emitted when surviving inherited taint belongs to one or more unsatisfied contributor scopes.
    [<Literal>]
    let MultiPartyUnsatisfiedPrefix = "multi-party-unsatisfied:"

    /// Format the deterministic conjunction refusal reference for `unsatisfiedScopes`.
    let unsatisfiedRef (unsatisfiedScopes: string list) : string =
        MultiPartyUnsatisfiedPrefix
        + String.concat "," (TrustTextHelpers.sortUniqueOrdinal unsatisfiedScopes)

    let private ownTaintRefs (doc: TrustPolicyDocument) (node: TrustNode) : string list =
        match node.Classification with
        | TrustClassification.Surfaceable
        | TrustClassification.Internal -> []
        | TrustClassification.Restricted rawRef ->
            let pRef = if isNull rawRef then "" else rawRef

            if pRef.Length = 0 then
                [ "unknown-policy" ]
            else
                match doc.Policies.TryFind pRef with
                | Some rule when rule.Mode = TrustMode.Plain -> []
                | Some _ -> [ pRef ]
                // Unknown policy reference on an upstream node fails closed as propagating taint that no routine clears.
                | None -> [ pRef ]

    let private scopeOf (doc: TrustPolicyDocument) (policyRef: string) : string option =
        doc.Policies.TryFind policyRef |> Option.bind _.ContributorScope

    /// Analyse lineage taint reaching `targetId` in `graph` under `doc` and optional `computedLineage`.
    let analyze
        (doc: TrustPolicyDocument)
        (computedLineage: Map<string, TaintLabel>)
        (graph: Map<string, TrustNode>)
        (targetId: string)
        : TaintOutcome =
        let mutable memo: Map<string, string list * bool> = Map.empty
        let mutable crossings: Map<string, TaintCrossing> = Map.empty
        let mutable crossingOrder: string list = []
        let mutable contributors: Set<string> = Set.empty
        let mutable inferredNodes: Set<string> = Set.empty

        let noteContributor (policyRef: string) =
            match scopeOf doc policyRef with
            | Some party -> contributors <- contributors.Add party
            | None -> ()

        let recordCrossing
            (nodeId: string)
            (routine: DeclassificationRoutine)
            (verOpt: string option)
            (cleared: string list)
            =
            if not (crossings.ContainsKey nodeId) then
                let accepted =
                    cleared |> List.choose (scopeOf doc) |> TrustTextHelpers.sortUniqueOrdinal

                let entry = {
                    NodeId = nodeId
                    OperationId = routine.OperationId
                    OperationVersion = verOpt
                    Rationale = routine.Rationale
                    ClearedPolicies = TrustTextHelpers.sortUniqueOrdinal cleared
                    AcceptedScopes = accepted
                    BudgetKey = routine.BudgetKey
                }

                crossings <- crossings.Add(nodeId, entry)
                crossingOrder <- nodeId :: crossingOrder

        let rec inputTaintOf (visiting: Set<string>) (node: TrustNode) : string list * bool =
            match computedLineage.TryFind node.NodeId with
            | Some computed ->
                let refs = TaintLabel.policyRefs computed
                refs |> List.iter noteContributor
                refs, computed.AdHocDerived
            | None ->
                if node.UpstreamIds.IsEmpty then
                    [], false
                else
                    inferredNodes <- inferredNodes.Add node.NodeId

                    let mutable accRefs: string list = []
                    let mutable accAdHoc = false

                    for upId in node.UpstreamIds do
                        let uRefs, uAdHoc = outputTaint visiting upId
                        accRefs <- accRefs @ uRefs
                        accAdHoc <- accAdHoc || uAdHoc

                    List.distinct accRefs, accAdHoc

        and outputTaint (visiting: Set<string>) (nodeId: string) : string list * bool =
            match memo.TryFind nodeId with
            | Some cached -> cached
            | None ->
                if visiting.Contains nodeId then
                    [], false
                else
                    let result =
                        match graph.TryFind nodeId with
                        | None -> [], false
                        | Some node ->
                            let visitingNext = visiting.Add nodeId
                            let inRefs, inAdHoc = inputTaintOf visitingNext node
                            let ownRefs = ownTaintRefs doc node
                            let ownAdHoc = node.IsAdHocScratch

                            match node.Classification with
                            | TrustClassification.Restricted pRef -> noteContributor pRef
                            | _ -> ()

                            let narrowedInRefs =
                                match node.Operation with
                                | Some(opId, verOpt) ->
                                    match doc.DeclassificationRoutines.TryFind opId with
                                    | Some routine ->
                                        let cleared, retained =
                                            inRefs |> List.partition (RoutineEntitlement.clears doc routine verOpt)

                                        if not cleared.IsEmpty then
                                            recordCrossing nodeId routine verOpt cleared

                                        retained
                                    | None -> inRefs
                                | None -> inRefs

                            let combinedRefs = ownRefs @ narrowedInRefs |> List.distinct
                            let combinedAdHoc = ownAdHoc || inAdHoc
                            combinedRefs |> List.iter noteContributor
                            combinedRefs, combinedAdHoc

                    memo <- memo.Add(nodeId, result)
                    result

        let targetOpt = graph.TryFind targetId

        let rawInRefs, rawInAdHoc =
            match targetOpt, computedLineage.TryFind targetId with
            | Some node, _ -> inputTaintOf (Set.singleton targetId) node
            | None, Some computed ->
                let refs = TaintLabel.policyRefs computed
                refs |> List.iter noteContributor
                refs, computed.AdHocDerived
            | None, None -> [], false

        let inheritedRefs =
            match targetOpt |> Option.bind _.Operation with
            | Some(opId, verOpt) ->
                match doc.DeclassificationRoutines.TryFind opId with
                | Some routine ->
                    let cleared, retained =
                        rawInRefs |> List.partition (RoutineEntitlement.clears doc routine verOpt)

                    if not cleared.IsEmpty then
                        recordCrossing targetId routine verOpt cleared

                    retained
                | None -> rawInRefs
            | None -> rawInRefs

        let targetOwnAdHoc =
            targetOpt |> Option.map _.IsAdHocScratch |> Option.defaultValue false

        targetOpt
        |> Option.iter (fun node ->
            match node.Classification with
            | TrustClassification.Restricted pRef -> noteContributor pRef
            | _ -> ())

        let finalAdHoc = targetOwnAdHoc || rawInAdHoc

        let unsatisfied =
            inheritedRefs |> List.choose (scopeOf doc) |> TrustTextHelpers.sortUniqueOrdinal

        let orderedCrossings =
            crossingOrder |> List.rev |> List.choose (fun nid -> crossings.TryFind nid)

        let findings =
            if Set.isEmpty inferredNodes then
                []
            else
                [
                    TrustFinding.LineageInferred(inferredNodes |> Set.toList |> TrustTextHelpers.sortOrdinal)
                ]

        {
            InheritedPolicyRef = List.tryHead inheritedRefs
            InheritedPolicyRefs = inheritedRefs
            UnsatisfiedScopes = unsatisfied
            ContributorScopes = contributors |> Set.toList |> TrustTextHelpers.sortOrdinal
            Crossings = orderedCrossings
            InheritedLabel = TaintLabel.create inheritedRefs finalAdHoc
            Findings = findings
        }

/// Full staged node governance gate: vocabulary & viewer egress + derivation taint + `AdHocDerived` surface check + pure crossing budgets.
[<RequireQualifiedAccess>]
module TrustGate =

    /// Evaluate `targetId` in `graph` against `doc`, `context`, optional `computedLineage`, and pure `budgetSnapshot`.
    /// `UpdatedBudgets` advances solely when the final verdict is `DisclosureVerdict.Disclosable`.
    let evaluateNode
        (doc: TrustPolicyDocument)
        (context: EgressContext)
        (computedLineage: Map<string, TaintLabel>)
        (graph: Map<string, TrustNode>)
        (budgetSnapshot: Map<string, int64>)
        (targetId: string)
        : DisclosureEvaluation =
        let unchanged hash verdict refusal taintOpt : DisclosureEvaluation = {
            Verdict = verdict
            Refusal = Some refusal
            Taint = taintOpt
            ConsumedBudgets = []
            UpdatedBudgets = budgetSnapshot
            PolicyHash = hash
        }

        match TrustCodec.normalizeDocument doc with
        | Error detail ->
            unchanged
                None
                (DisclosureVerdict.NotDisclosable "invalid-policy-document")
                (DisclosureRefusalReason.InvalidDocument detail)
                None
        | Ok normDoc ->
            let hashOpt = TrustCodec.contentHash normDoc |> Result.toOption

            if budgetSnapshot |> Map.exists (fun _ count -> count < 0L) then
                unchanged
                    hashOpt
                    (DisclosureVerdict.NotDisclosable "invalid-budget-snapshot")
                    (DisclosureRefusalReason.InvalidBudgetSnapshot "budget snapshot contains a negative counter")
                    None
            elif isNull targetId || targetId.Length = 0 then
                unchanged
                    hashOpt
                    (DisclosureVerdict.NotDisclosable "unknown-node")
                    (DisclosureRefusalReason.UnknownNode "")
                    None
            else
                match graph.TryFind targetId with
                | None ->
                    unchanged
                        hashOpt
                        (DisclosureVerdict.NotDisclosable("unknown-node:" + targetId))
                        (DisclosureRefusalReason.UnknownNode targetId)
                        None
                | Some targetNode ->
                    match DisclosureEgress.evaluateDetailed normDoc context targetNode.Classification with
                    | DisclosureVerdict.NotDisclosable pRef, Some reason ->
                        unchanged hashOpt (DisclosureVerdict.NotDisclosable pRef) reason None
                    | DisclosureVerdict.NotDisclosable pRef, None ->
                        unchanged
                            hashOpt
                            (DisclosureVerdict.NotDisclosable pRef)
                            (DisclosureRefusalReason.UnknownPolicyRef pRef)
                            None
                    | DisclosureVerdict.Disclosable, _ ->
                        let taint = TrustTaint.analyze normDoc computedLineage graph targetId

                        match taint.InheritedPolicyRef with
                        | Some nearestRef ->
                            let denyRef =
                                if taint.UnsatisfiedScopes.IsEmpty then
                                    nearestRef
                                else
                                    TrustTaint.unsatisfiedRef taint.UnsatisfiedScopes

                            unchanged
                                hashOpt
                                (DisclosureVerdict.NotDisclosable denyRef)
                                (DisclosureRefusalReason.InheritedTaint(nearestRef, taint.UnsatisfiedScopes))
                                (Some taint)
                        | None ->
                            if
                                taint.InheritedLabel.AdHocDerived
                                && not (normDoc.AdHocPermittedSurfaces.Contains context.Surface)
                            then
                                unchanged
                                    hashOpt
                                    (DisclosureVerdict.NotDisclosable "ad-hoc-derived")
                                    DisclosureRefusalReason.AdHocScratchTaint
                                    (Some taint)
                            else
                                let budgetDemands =
                                    taint.Crossings
                                    |> List.choose (fun c -> c.BudgetKey |> Option.map (fun bk -> bk, c.OperationId))

                                let rec charge
                                    (running: Map<string, int64>)
                                    (deltas: Map<string, int64>)
                                    (rem: (string * string) list)
                                    =
                                    match rem with
                                    | [] -> Ok(running, deltas)
                                    | (bKey, opId) :: rest ->
                                        match normDoc.Budgets.TryFind bKey with
                                        | None ->
                                            Error(
                                                DisclosureVerdict.NotDisclosable "invalid-policy-document",
                                                DisclosureRefusalReason.InvalidDocument(
                                                    "undeclared budget key '" + bKey + "'"
                                                )
                                            )
                                        | Some ceiling ->
                                            let current = running.TryFind bKey |> Option.defaultValue 0L

                                            if current >= ceiling || current > Int64.MaxValue - 1L then
                                                Error(
                                                    DisclosureVerdict.NotDisclosable("budget-exhausted:" + bKey),
                                                    DisclosureRefusalReason.BudgetExhausted(bKey, opId)
                                                )
                                            else
                                                let nextVal = current + 1L
                                                let prevDelta = deltas.TryFind bKey |> Option.defaultValue 0L

                                                charge
                                                    (running.Add(bKey, nextVal))
                                                    (deltas.Add(bKey, prevDelta + 1L))
                                                    rest

                                match charge budgetSnapshot Map.empty budgetDemands with
                                | Error(verdict, reason) -> unchanged hashOpt verdict reason (Some taint)
                                | Ok(updatedBudgets, deltas) ->
                                    let sortedDeltas =
                                        deltas
                                        |> Map.toList
                                        |> List.sortWith (fun (a, _) (b, _) -> TrustTextHelpers.compareOrdinal a b)

                                    {
                                        Verdict = DisclosureVerdict.Disclosable
                                        Refusal = None
                                        Taint = Some taint
                                        ConsumedBudgets = sortedDeltas
                                        UpdatedBudgets = updatedBudgets
                                        PolicyHash = hashOpt
                                    }

/// Pure fail-closed binding validator and evaluator coupling `TrustPolicyDocument.EffectPolicy` to an `EffectTaintPolicyTable`.
[<RequireQualifiedAccess>]
module EffectTaintPolicy =

    /// Construct an `EffectTaintPolicyTable` (`formatVersion = 1`) for `effectPolicy`.
    let create
        (effectPolicy: Fuaran.Policy.PolicyHash)
        (defaultCeiling: ActionTaintCeiling option)
        (actionCeilings: Map<string, ActionTaintCeiling>)
        (classCeilings: Map<string, ActionTaintCeiling>)
        : EffectTaintPolicyTable =
        {
            FormatVersion = 1
            EffectPolicy = effectPolicy
            DefaultCeiling = defaultCeiling
            ActionCeilings = actionCeilings
            ClassCeilings = classCeilings
        }

    /// Validate `doc`, `table`, and `activeEffectPolicy` fail-closed:
    /// requires `doc.EffectPolicy = Some activeEffectPolicy`, `table.EffectPolicy = activeEffectPolicy`,
    /// and every `policyRef` named in `MaxPermittedTaint` to be declared in `doc.Policies`.
    let validateBinding
        (doc: TrustPolicyDocument)
        (activeEffectPolicy: Fuaran.Policy.PolicyHash)
        (table: EffectTaintPolicyTable)
        : Result<EffectTaintPolicyTable, string> =
        match TrustCodec.normalizeDocument doc with
        | Error docErr -> Error("invalid TrustPolicyDocument: " + docErr)
        | Ok normDoc ->
            match TrustCodec.normalizeEffectTaintTable table with
            | Error tblErr -> Error("invalid EffectTaintPolicyTable: " + tblErr)
            | Ok normTable ->
                match normDoc.EffectPolicy with
                | None ->
                    Error
                        "TrustPolicyDocument.EffectPolicy is None; an explicit EffectPolicy hash is required to bind EffectTaintPolicyTable."
                | Some declaredEffectHash when declaredEffectHash <> activeEffectPolicy ->
                    Error(
                        sprintf
                            "TrustPolicyDocument.EffectPolicy '%s' does not match active Fuaran.Policy '%s'."
                            declaredEffectHash.Value
                            activeEffectPolicy.Value
                    )
                | Some _ when normTable.EffectPolicy <> activeEffectPolicy ->
                    Error(
                        sprintf
                            "EffectTaintPolicyTable.EffectPolicy '%s' does not match active Fuaran.Policy '%s'."
                            normTable.EffectPolicy.Value
                            activeEffectPolicy.Value
                    )
                | Some _ ->
                    let checkRefs (path: string) (ceiling: ActionTaintCeiling) : Result<unit, string> =
                        match
                            ceiling.MaxPermittedTaint.PolicyRefs
                            |> Seq.tryFind (fun pRef -> not (normDoc.Policies.ContainsKey pRef))
                        with
                        | Some undeclared ->
                            Error(
                                path
                                + ": policyRef '"
                                + undeclared
                                + "' in MaxPermittedTaint is not declared in TrustPolicyDocument.Policies"
                            )
                        | None -> Ok()

                    let allCeilings = [
                        match normTable.DefaultCeiling with
                        | Some dc -> yield "$.defaultCeiling", dc
                        | None -> ()
                        for (actId, c) in Map.toList normTable.ActionCeilings do
                            yield "$.actionCeilings." + actId, c
                        for (clsName, c) in Map.toList normTable.ClassCeilings do
                            yield "$.classCeilings." + clsName, c
                    ]

                    let rec verifyAll rem =
                        match rem with
                        | [] -> Ok normTable
                        | (p, c) :: rest ->
                            match checkRefs p c with
                            | Ok() -> verifyAll rest
                            | Error e -> Error e

                    verifyAll allCeilings

    /// Deterministically evaluate `activeTaint` for `(actionId, actionClasses)` against `(doc, activeEffectPolicy, table)`.
    /// Any binding error fails closed (`DeniedByTaint`), and when multiple applicable ceilings are exceeded,
    /// `OnTaintedAuthority.Deny` strictly dominates `OnTaintedAuthority.RequireApproval`.
    let evaluate
        (doc: TrustPolicyDocument)
        (activeEffectPolicy: Fuaran.Policy.PolicyHash)
        (table: EffectTaintPolicyTable)
        (actionId: string)
        (actionClasses: string list)
        (activeTaint: TaintLabel)
        : TaintAuthorityVerdict =
        if not (TrustTextHelpers.isValidToken actionId) then
            TaintAuthorityVerdict.DeniedByTaint(
                "invalid-action-id",
                "Action identifier must be a non-empty valid UTF-8 string.",
                activeTaint,
                None
            )
        else
            match validateBinding doc activeEffectPolicy table with
            | Error bindErr ->
                TaintAuthorityVerdict.DeniedByTaint("invalid-taint-policy-binding", bindErr, activeTaint, None)
            | Ok normTable ->
                let specificRules = [
                    match normTable.ActionCeilings.TryFind actionId with
                    | Some c -> yield "action:" + actionId, c
                    | None -> ()
                    for cls in TrustTextHelpers.sortUniqueOrdinal actionClasses do
                        match normTable.ClassCeilings.TryFind cls with
                        | Some c -> yield "class:" + cls, c
                        | None -> ()
                ]

                let applicableRules =
                    if not specificRules.IsEmpty then
                        specificRules
                    else
                        match normTable.DefaultCeiling with
                        | Some dc -> [ "default", dc ]
                        | None -> []

                let breached =
                    applicableRules
                    |> List.filter (fun (_, rule) -> not (TaintLabel.below activeTaint rule.MaxPermittedTaint))

                match breached with
                | [] -> TaintAuthorityVerdict.Permitted
                | violations ->
                    match
                        violations
                        |> List.tryFind (fun (_, r) -> r.OnTaintedAuthority = OnTaintedAuthority.Deny)
                    with
                    | Some(ruleId, denyRule) ->
                        let msg =
                            sprintf
                                "Session taint %s exceeds ceiling %s on '%s' (%s -> Deny)."
                                (TaintLabel.render activeTaint)
                                (TaintLabel.render denyRule.MaxPermittedTaint)
                                actionId
                                ruleId

                        TaintAuthorityVerdict.DeniedByTaint(
                            "taint-ceiling-exceeded",
                            msg,
                            activeTaint,
                            Some denyRule.MaxPermittedTaint
                        )
                    | None ->
                        let (ruleId, approvalRule) = violations.Head

                        TaintAuthorityVerdict.DowngradeToApproval(ruleId, activeTaint, approvalRule.MaxPermittedTaint)
