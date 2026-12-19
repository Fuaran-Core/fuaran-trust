(*
   Copyright 2026 Diametrical Ltd

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
*)

/// Formal model of the Fact-free `Fuaran.Trust.Room.ReleaseGrid` statistical reconstruction defences
/// (`src/Fuaran.Trust.Room/ReleaseGrid.fs`) and machine-checked proofs of statistical noninterference:
///
///   1. `primary_k_floor_and_dominance_sound`: malformed grid specifications or datasets fail closed (`GRefused`), and
///      every released cell (`CReleased`) strictly satisfies `rs_distinct_count >= rg_k_min` and exact-integer
///      non-dominance (`top_n_sum * rg_scale_denom <= rs_total_magnitude * rg_max_share_num`).
///   2. `tracker_and_margin_fixpoint_sound`: the monotone suppression loop reaches a stationary fixpoint within
///      `len rg_cell_ids` iterations, guaranteeing that no two distinct released cells have an overlapping pairwise
///      tracker conflict (`has_tracker_conflict rg_k_min sA sB == false`) and no declared `margin_rollup` leaves a
///      single-child hole or an all-children reconstruction of a suppressed parent.
///   3. `primary_suppressed_dataset_noninterference` & `tracker_residual_dataset_noninterference`: because secondary
///      suppression and output projection are provably blind to the internal sets, counts, and magnitudes of already
///      suppressed cells (`fixpoint_blind_to_suppressed`), any two datasets differing on individuals or magnitudes
///      inside $k$-suppressed, $(n, k)$-dominated, or tracker-differenced residual cells (`|S_1 △ S_2| < rg_k_min`)
///      emit identical released outputs and identical uniform `CWithheld` markers (`zero reconstruction leakage`).
///   4. `omitted_tracker_check_leaks_witness`: constructive witness demonstrating two datasets differing on one
///      individual (`|S_b \ S_a| = 1 < rg_k_min`) where both cells individually pass $k_{\min}$ and $(n, k)$-dominance,
///      proving that omitting pairwise tracker differencing leaks the individual's exact magnitude whereas
///      `evaluate_release_grid` produces identical outputs.
module ReleaseGridNoninterference

#set-options "--fuel 2 --ifuel 1"

(* ───────────────────────────────────────────────────────────────────
   Self-contained closed helper types (`Prims` only)
   ─────────────────────────────────────────────────────────────────── *)

type opt (a: Type0) =
  | ONone : opt a
  | OSome : item: a -> opt a

type grid_outcome (a: Type0) =
  | GOk : item: a -> grid_outcome a
  | GRefused : grid_outcome a

type text = list int

let rec len (#a: Type0) (xs: list a) : Tot nat (decreases xs) =
  match xs with
  | [] -> 0
  | _ :: rest -> 1 + len rest

let non_empty (s: text) : Tot bool =
  match s with
  | [] -> false
  | _ :: _ -> true

/// Exact UTF-16 code-unit ordinal `<` (`RoomHelpers.compareOrdinal left right < 0`).
let rec text_lt (a: text) (b: text) : Tot bool (decreases a) =
  match a, b with
  | [], [] -> false
  | [], _ :: _ -> true
  | _ :: _, [] -> false
  | ca :: ra, cb :: rb ->
    if ca < cb then true
    else if ca > cb then false
    else text_lt ra rb

let rec mem_text (x: text) (xs: list text) : Tot bool (decreases xs) =
  match xs with
  | [] -> false
  | y :: rest -> if y = x then true else mem_text x rest

let add_unique_text (x: text) (xs: list text) : Tot (list text) =
  if mem_text x xs then xs else x :: xs

let rec union_texts (xs: list text) (ys: list text) : Tot (list text) (decreases xs) =
  match xs with
  | [] -> ys
  | x :: rest -> union_texts rest (add_unique_text x ys)

let rec subset_texts (xs: list text) (ys: list text) : Tot bool (decreases xs) =
  match xs with
  | [] -> true
  | x :: rest -> mem_text x ys && subset_texts rest ys

let rec unique_texts (xs: list text) : Tot bool (decreases xs) =
  match xs with
  | [] -> true
  | x :: rest -> (not (mem_text x rest)) && unique_texts rest

let rec all_non_empty_texts (xs: list text) : Tot bool (decreases xs) =
  match xs with
  | [] -> true
  | x :: rest -> non_empty x && all_non_empty_texts rest

let rec insert_text_sorted (x: text) (xs: list text) : Tot (list text) (decreases xs) =
  match xs with
  | [] -> [x]
  | y :: rest ->
    if x = y then xs
    else if text_lt x y then x :: xs
    else y :: insert_text_sorted x rest

let rec sort_unique_texts (xs: list text) : Tot (list text) (decreases xs) =
  match xs with
  | [] -> []
  | x :: rest -> insert_text_sorted x (sort_unique_texts rest)

let rec filter_not_in (suppressed: list text) (xs: list text) : Tot (list text) (decreases xs) =
  match xs with
  | [] -> []
  | x :: rest ->
    if mem_text x suppressed then filter_not_in suppressed rest
    else x :: filter_not_in suppressed rest

let rec filter_in (suppressed: list text) (xs: list text) : Tot (list text) (decreases xs) =
  match xs with
  | [] -> []
  | x :: rest ->
    if mem_text x suppressed then x :: filter_in suppressed rest
    else filter_in suppressed rest

let rec count_unsuppressed (cells: list text) (suppressed: list text) : Tot nat (decreases cells) =
  match cells with
  | [] -> 0
  | c :: rest ->
    (if mem_text c suppressed then 0 else 1) + count_unsuppressed rest suppressed

(* ───────────────────────────────────────────────────────────────────
   Set-cardinality operations over deduplicated respondent lists
   ─────────────────────────────────────────────────────────────────── *)

let rec set_inter_count (sA: list text) (sB: list text) : Tot nat (decreases sA) =
  match sA with
  | [] -> 0
  | x :: rest -> (if mem_text x sB then 1 else 0) + set_inter_count rest sB

let rec set_diff_count (sA: list text) (sB: list text) : Tot nat (decreases sA) =
  match sA with
  | [] -> 0
  | x :: rest -> (if mem_text x sB then 0 else 1) + set_diff_count rest sB

/// Pairwise overlapping tracker-differencing conflict check (`ReleaseGrid.hasTrackerConflict`).
let has_tracker_conflict (k_min: int) (sA: list text) (sB: list text) : Tot bool =
  let inter = set_inter_count sA sB in
  if inter = 0 then false
  else
    let diffAB = set_diff_count sA sB in
    let diffBA = set_diff_count sB sA in
    let symDiff = diffAB + diffBA in
    inter < k_min
    || symDiff < k_min
    || (diffAB > 0 && diffAB < k_min)
    || (diffBA > 0 && diffBA < k_min)

(* ───────────────────────────────────────────────────────────────────
   Exact-integer (n, k)-concentration dominance & distinct respondent grouping
   ─────────────────────────────────────────────────────────────────── *)

type contribution = {
  cb_respondent: text;
  cb_magnitude: int;
}

type cell_dataset = {
  cd_cell_id: text;
  cd_contributions: list contribution;
}

type margin_rollup = {
  mr_parent: text;
  mr_children: list text;
}

type release_grid_spec = {
  rg_k_min: int;
  rg_dom_n: int;
  rg_max_share_num: int;
  rg_scale_denom: int;
  rg_cell_ids: list text;
  rg_rollups: list margin_rollup;
}

type released_summary = {
  rs_distinct_count: int;
  rs_total_magnitude: int;
}

type cell_outcome =
  | CReleased : summary: released_summary -> cell_outcome
  | CWithheld : cell_outcome

type evaluated_cell = {
  ec_cell_id: text;
  ec_outcome: cell_outcome;
}

type agg_cell = {
  ac_cell_id: text;
  ac_respondents: list text;
  ac_distinct_count: nat;
  ac_total_magnitude: int;
  ac_top_n_magnitude: int;
}

/// Exact integer (n, k) concentration dominance predicate (`ReleaseGrid.isDominated`).
let is_dominated (top_n_sum: int) (total_sum: int) (max_share_num: int) (scale_denom: int) : Tot bool =
  top_n_sum * scale_denom > total_sum * max_share_num

let rec insert_int_desc (x: int) (xs: list int) : Tot (list int) (decreases xs) =
  match xs with
  | [] -> [x]
  | y :: rest -> if x >= y then x :: xs else y :: insert_int_desc x rest

let rec sort_ints_desc (xs: list int) : Tot (list int) (decreases xs) =
  match xs with
  | [] -> []
  | x :: rest -> insert_int_desc x (sort_ints_desc rest)

let rec sum_ints (xs: list int) : Tot int (decreases xs) =
  match xs with
  | [] -> 0
  | x :: rest -> x + sum_ints rest

let rec take_sum (n: int) (xs: list int) : Tot int (decreases xs) =
  if n <= 0 then 0
  else
    match xs with
    | [] -> 0
    | x :: rest -> x + take_sum (n - 1) rest

let sum_top_n (n: int) (magnitudes: list int) : Tot int =
  if n <= 0 then 0 else take_sum n (sort_ints_desc magnitudes)

let rec add_respondent_contrib (rid: text) (mag: int) (grouped: list contribution)
  : Tot (list contribution) (decreases grouped) =
  match grouped with
  | [] -> [{ cb_respondent = rid; cb_magnitude = mag }]
  | c :: rest ->
    if c.cb_respondent = rid then
      { cb_respondent = rid; cb_magnitude = c.cb_magnitude + mag } :: rest
    else
      c :: add_respondent_contrib rid mag rest

let rec group_contributions (raw: list contribution) : Tot (list contribution) (decreases raw) =
  match raw with
  | [] -> []
  | c :: rest -> add_respondent_contrib c.cb_respondent c.cb_magnitude (group_contributions rest)

let rec respondents_of (grouped: list contribution) : Tot (list text) (decreases grouped) =
  match grouped with
  | [] -> []
  | c :: rest -> c.cb_respondent :: respondents_of rest

let rec magnitudes_of (grouped: list contribution) : Tot (list int) (decreases grouped) =
  match grouped with
  | [] -> []
  | c :: rest -> c.cb_magnitude :: magnitudes_of rest

let aggregate_cell (dom_n: int) (cell_id: text) (raw: list contribution) : Tot agg_cell =
  let grouped = group_contributions raw in
  let resps = sort_unique_texts (respondents_of grouped) in
  let mags = magnitudes_of grouped in
  {
    ac_cell_id = cell_id;
    ac_respondents = resps;
    ac_distinct_count = len resps;
    ac_total_magnitude = sum_ints mags;
    ac_top_n_magnitude = sum_top_n dom_n mags;
  }

let rec find_cell_contribs (cid: text) (ds: list cell_dataset) : Tot (list contribution) (decreases ds) =
  match ds with
  | [] -> []
  | d :: rest -> if d.cd_cell_id = cid then d.cd_contributions else find_cell_contribs cid rest

let rec aggregate_all_cells (dom_n: int) (cell_ids: list text) (ds: list cell_dataset)
  : Tot (list agg_cell) (decreases cell_ids) =
  match cell_ids with
  | [] -> []
  | cid :: rest ->
    aggregate_cell dom_n cid (find_cell_contribs cid ds) :: aggregate_all_cells dom_n rest ds

let empty_agg_cell (cid: text) : Tot agg_cell = {
  ac_cell_id = cid;
  ac_respondents = [];
  ac_distinct_count = 0;
  ac_total_magnitude = 0;
  ac_top_n_magnitude = 0;
}

let rec lookup_agg (cid: text) (aggs: list agg_cell) : Tot agg_cell (decreases aggs) =
  match aggs with
  | [] -> empty_agg_cell cid
  | a :: rest -> if a.ac_cell_id = cid then a else lookup_agg cid rest

(* ───────────────────────────────────────────────────────────────────
   Fail-closed validation of `release_grid_spec` and `cell_dataset`
   ─────────────────────────────────────────────────────────────────── *)

let valid_rollup (cell_ids: list text) (r: margin_rollup) : Tot bool =
  non_empty r.mr_parent
  && mem_text r.mr_parent cell_ids
  && (match r.mr_children with | [] -> false | _ :: _ -> true)
  && all_non_empty_texts r.mr_children
  && unique_texts r.mr_children
  && subset_texts r.mr_children cell_ids
  && (not (mem_text r.mr_parent r.mr_children))

let rec valid_rollups (cell_ids: list text) (rs: list margin_rollup) : Tot bool (decreases rs) =
  match rs with
  | [] -> true
  | r :: rest -> valid_rollup cell_ids r && valid_rollups cell_ids rest

let valid_grid_spec (spec: release_grid_spec) : Tot bool =
  spec.rg_k_min >= 1
  && spec.rg_dom_n >= 1
  && spec.rg_scale_denom >= 1
  && spec.rg_max_share_num >= 1
  && spec.rg_max_share_num <= spec.rg_scale_denom
  && (match spec.rg_cell_ids with | [] -> false | _ :: _ -> true)
  && all_non_empty_texts spec.rg_cell_ids
  && unique_texts spec.rg_cell_ids
  && valid_rollups spec.rg_cell_ids spec.rg_rollups

let rec valid_contribs (cs: list contribution) : Tot bool (decreases cs) =
  match cs with
  | [] -> true
  | c :: rest -> non_empty c.cb_respondent && c.cb_magnitude >= 0 && valid_contribs rest

let rec ds_cell_ids (ds: list cell_dataset) : Tot (list text) (decreases ds) =
  match ds with
  | [] -> []
  | d :: rest -> d.cd_cell_id :: ds_cell_ids rest

let rec valid_dataset_entries (cell_ids: list text) (ds: list cell_dataset) : Tot bool (decreases ds) =
  match ds with
  | [] -> true
  | d :: rest ->
    non_empty d.cd_cell_id
    && mem_text d.cd_cell_id cell_ids
    && valid_contribs d.cd_contributions
    && valid_dataset_entries cell_ids rest

let valid_dataset (cell_ids: list text) (ds: list cell_dataset) : Tot bool =
  unique_texts (ds_cell_ids ds) && valid_dataset_entries cell_ids ds

(* ───────────────────────────────────────────────────────────────────
   Primary suppression & secondary tracker/margin fixpoint propagation
   ─────────────────────────────────────────────────────────────────── *)

let is_primary_suppressed (spec: release_grid_spec) (a: agg_cell) : Tot bool =
  a.ac_distinct_count < spec.rg_k_min
  || (a.ac_distinct_count > 0
      && is_dominated a.ac_top_n_magnitude a.ac_total_magnitude spec.rg_max_share_num spec.rg_scale_denom)

let rec primary_suppressed_cells (spec: release_grid_spec) (aggs: list agg_cell) (cells: list text)
  : Tot (list text) (decreases cells) =
  match cells with
  | [] -> []
  | cid :: rest ->
    let tail = primary_suppressed_cells spec aggs rest in
    if is_primary_suppressed spec (lookup_agg cid aggs) then add_unique_text cid tail
    else tail

let rec any_tracker_conflict_with
  (k_min: int)
  (aggs: list agg_cell)
  (cidA: text)
  (sA: list text)
  (unsup: list text)
  : Tot bool (decreases unsup) =
  match unsup with
  | [] -> false
  | cidB :: rest ->
    (cidA <> cidB && has_tracker_conflict k_min sA (lookup_agg cidB aggs).ac_respondents)
    || any_tracker_conflict_with k_min aggs cidA sA rest

let rec tracker_additions
  (k_min: int)
  (aggs: list agg_cell)
  (all_unsup: list text)
  (rem_unsup: list text)
  : Tot (list text) (decreases rem_unsup) =
  match rem_unsup with
  | [] -> []
  | cidA :: rest ->
    let tail = tracker_additions k_min aggs all_unsup rest in
    if any_tracker_conflict_with k_min aggs cidA (lookup_agg cidA aggs).ac_respondents all_unsup then
      add_unique_text cidA tail
    else
      tail

let rec pick_smallest_loop
  (aggs: list agg_cell)
  (best_id: text)
  (best_cnt: nat)
  (rem: list text)
  : Tot text (decreases rem) =
  match rem with
  | [] -> best_id
  | cid :: tail ->
    let cnt = (lookup_agg cid aggs).ac_distinct_count in
    if cnt < best_cnt || (cnt = best_cnt && text_lt cid best_id) then
      pick_smallest_loop aggs cid cnt tail
    else
      pick_smallest_loop aggs best_id best_cnt tail

let pick_smallest_count_then_id (aggs: list agg_cell) (first: text) (rest: list text) : Tot text =
  pick_smallest_loop aggs first (lookup_agg first aggs).ac_distinct_count rest

let rollup_addition
  (aggs: list agg_cell)
  (suppressed: list text)
  (r: margin_rollup)
  : Tot (opt text) =
  let cs = sort_unique_texts r.mr_children in
  let p_sup = mem_text r.mr_parent suppressed in
  match cs with
  | [] -> ONone
  | [only_child] ->
    let c_sup = mem_text only_child suppressed in
    if c_sup && (not p_sup) then OSome r.mr_parent
    else if p_sup && (not c_sup) then OSome only_child
    else ONone
  | _ :: _ :: _ ->
    let sup_cs = filter_in suppressed cs in
    let unsup_cs = filter_not_in suppressed cs in
    if (not p_sup) && len sup_cs = 1 then
      match unsup_cs with
      | [] -> ONone
      | first :: rest -> OSome (pick_smallest_count_then_id aggs first rest)
    else if p_sup && len sup_cs = 0 then
      match unsup_cs with
      | [] -> ONone
      | first :: rest -> OSome (pick_smallest_count_then_id aggs first rest)
    else
      ONone

let rec margin_additions
  (aggs: list agg_cell)
  (suppressed: list text)
  (rollups: list margin_rollup)
  : Tot (list text) (decreases rollups) =
  match rollups with
  | [] -> []
  | r :: rest ->
    let tail = margin_additions aggs suppressed rest in
    match rollup_addition aggs suppressed r with
    | ONone -> tail
    | OSome chosen -> add_unique_text chosen tail

let step_suppress
  (spec: release_grid_spec)
  (aggs: list agg_cell)
  (suppressed: list text)
  : Tot (list text) =
  let unsup = filter_not_in suppressed spec.rg_cell_ids in
  let t_adds = tracker_additions spec.rg_k_min aggs unsup unsup in
  let m_adds = margin_additions aggs suppressed spec.rg_rollups in
  union_texts m_adds (union_texts t_adds suppressed)

let rec fixpoint_loop
  (fuel: nat)
  (spec: release_grid_spec)
  (aggs: list agg_cell)
  (suppressed: list text)
  : Tot (list text) (decreases fuel) =
  let next = step_suppress spec aggs suppressed in
  if subset_texts next suppressed then suppressed
  else if fuel = 0 then next
  else fixpoint_loop (fuel - 1) spec aggs next

let rec project_outcomes
  (aggs: list agg_cell)
  (suppressed: list text)
  (cells: list text)
  : Tot (list evaluated_cell) (decreases cells) =
  match cells with
  | [] -> []
  | cid :: rest ->
    let out =
      if mem_text cid suppressed then CWithheld
      else
        let a = lookup_agg cid aggs in
        CReleased {
          rs_distinct_count = a.ac_distinct_count;
          rs_total_magnitude = a.ac_total_magnitude;
        }
    in
    { ec_cell_id = cid; ec_outcome = out } :: project_outcomes aggs suppressed rest

/// Top-level `ReleaseGrid.evaluate` oracle.
let evaluate_release_grid
  (spec: release_grid_spec)
  (ds: list cell_dataset)
  : Tot (grid_outcome (list evaluated_cell)) =
  if (not (valid_grid_spec spec)) || (not (valid_dataset spec.rg_cell_ids ds)) then
    GRefused
  else
    let aggs = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds in
    let primary = primary_suppressed_cells spec aggs spec.rg_cell_ids in
    let final_sup = fixpoint_loop (len spec.rg_cell_ids) spec aggs primary in
    GOk (project_outcomes aggs final_sup spec.rg_cell_ids)

/// Perturbed naive evaluator omitting pairwise tracker-differencing and margin-complement propagation.
let evaluate_without_tracker
  (spec: release_grid_spec)
  (ds: list cell_dataset)
  : Tot (grid_outcome (list evaluated_cell)) =
  if (not (valid_grid_spec spec)) || (not (valid_dataset spec.rg_cell_ids ds)) then
    GRefused
  else
    let aggs = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds in
    let primary = primary_suppressed_cells spec aggs spec.rg_cell_ids in
    GOk (project_outcomes aggs primary spec.rg_cell_ids)

(* ───────────────────────────────────────────────────────────────────
   Section 1: Membership, subset, and fixpoint monotonicity lemmas
   ─────────────────────────────────────────────────────────────────── *)

let mem_add_unique (x: text) (y: text) (xs: list text)
  : Lemma (ensures (mem_text x (add_unique_text y xs) <==> (x = y || mem_text x xs))) =
  ()

let rec mem_union_texts (x: text) (xs: list text) (ys: list text)
  : Lemma (ensures (mem_text x (union_texts xs ys) <==> (mem_text x xs || mem_text x ys)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | h :: rest ->
    mem_add_unique x h ys;
    mem_union_texts x rest (add_unique_text h ys)

let rec subset_elim (x: text) (xs: list text) (ys: list text)
  : Lemma (requires (subset_texts xs ys && mem_text x xs))
          (ensures (mem_text x ys))
          (decreases xs) =
  match xs with
  | [] -> ()
  | h :: rest -> if h = x then () else subset_elim x rest ys

let rec subset_intro (xs: list text) (ys: list text)
  : Lemma (requires (forall (x: text). mem_text x xs ==> mem_text x ys))
          (ensures (subset_texts xs ys))
          (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: rest -> subset_intro rest ys

let rec subset_refl (xs: list text)
  : Lemma (ensures (subset_texts xs xs))
          (decreases xs) =
  match xs with
  | [] -> ()
  | h :: rest ->
    subset_refl rest;
    let aux (x: text) : Lemma (mem_text x (h :: rest) ==> mem_text x (h :: rest)) = () in
    Classical.forall_intro aux;
    subset_intro (h :: rest) (h :: rest)

let step_suppress_monotone (x: text) (spec: release_grid_spec) (aggs: list agg_cell) (sup: list text)
  : Lemma (requires (mem_text x sup))
          (ensures (mem_text x (step_suppress spec aggs sup))) =
  let unsup = filter_not_in sup spec.rg_cell_ids in
  let t_adds = tracker_additions spec.rg_k_min aggs unsup unsup in
  let m_adds = margin_additions aggs sup spec.rg_rollups in
  mem_union_texts x t_adds sup;
  mem_union_texts x m_adds (union_texts t_adds sup)

let rec fixpoint_loop_monotone
  (x: text)
  (fuel: nat)
  (spec: release_grid_spec)
  (aggs: list agg_cell)
  (sup: list text)
  : Lemma (requires (mem_text x sup))
          (ensures (mem_text x (fixpoint_loop fuel spec aggs sup)))
          (decreases fuel) =
  let next = step_suppress spec aggs sup in
  if subset_texts next sup then ()
  else if fuel = 0 then step_suppress_monotone x spec aggs sup
  else (
    step_suppress_monotone x spec aggs sup;
    fixpoint_loop_monotone x (fuel - 1) spec aggs next
  )

let rec mem_filter_not_in (x: text) (sup: list text) (xs: list text)
  : Lemma (ensures (mem_text x (filter_not_in sup xs) <==> (mem_text x xs && not (mem_text x sup))))
          (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: rest -> mem_filter_not_in x sup rest

let rec mem_filter_in (x: text) (sup: list text) (xs: list text)
  : Lemma (ensures (mem_text x (filter_in sup xs) <==> (mem_text x xs && mem_text x sup)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: rest -> mem_filter_in x sup rest

let rec mem_insert_sorted (x: text) (y: text) (xs: list text)
  : Lemma (ensures (mem_text x (insert_text_sorted y xs) <==> (x = y || mem_text x xs)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | h :: rest ->
    if y = h then ()
    else if text_lt y h then ()
    else mem_insert_sorted x y rest

let rec mem_sort_unique (x: text) (xs: list text)
  : Lemma (ensures (mem_text x (sort_unique_texts xs) <==> mem_text x xs))
          (decreases xs) =
  match xs with
  | [] -> ()
  | h :: rest ->
    mem_sort_unique x rest;
    mem_insert_sorted x h (sort_unique_texts rest)

let rec pick_smallest_in_candidates
  (aggs: list agg_cell)
  (best_id: text)
  (best_cnt: nat)
  (rem: list text)
  : Lemma (ensures (pick_smallest_loop aggs best_id best_cnt rem = best_id
                    || mem_text (pick_smallest_loop aggs best_id best_cnt rem) rem))
          (decreases rem) =
  match rem with
  | [] -> ()
  | cid :: tail ->
    let cnt = (lookup_agg cid aggs).ac_distinct_count in
    if cnt < best_cnt || (cnt = best_cnt && text_lt cid best_id) then
      pick_smallest_in_candidates aggs cid cnt tail
    else
      pick_smallest_in_candidates aggs best_id best_cnt tail

let rollup_addition_in_cells
  (cells: list text)
  (aggs: list agg_cell)
  (sup: list text)
  (r: margin_rollup)
  : Lemma (requires (valid_rollup cells r))
          (ensures (match rollup_addition aggs sup r with
                    | ONone -> true
                    | OSome c -> mem_text c cells)) =
  let cs = sort_unique_texts r.mr_children in
  match cs with
  | [] -> ()
  | [only_child] ->
    mem_sort_unique only_child r.mr_children;
    subset_elim only_child r.mr_children cells
  | _ :: _ :: _ ->
    let sup_cs = filter_in sup cs in
    let unsup_cs = filter_not_in sup cs in
    let p_sup = mem_text r.mr_parent sup in
    if ((not p_sup) && len sup_cs = 1) || (p_sup && len sup_cs = 0) then
      match unsup_cs with
      | [] -> ()
      | first :: rest ->
        let chosen = pick_smallest_count_then_id aggs first rest in
        pick_smallest_in_candidates aggs first (lookup_agg first aggs).ac_distinct_count rest;
        if chosen = first then (
          mem_filter_not_in first sup cs;
          mem_sort_unique first r.mr_children;
          subset_elim first r.mr_children cells
        ) else (
          mem_filter_not_in chosen sup cs;
          mem_sort_unique chosen r.mr_children;
          subset_elim chosen r.mr_children cells
        )
    else ()

let rec margin_additions_in_cells
  (x: text)
  (cells: list text)
  (aggs: list agg_cell)
  (sup: list text)
  (rs: list margin_rollup)
  : Lemma (requires (valid_rollups cells rs && mem_text x (margin_additions aggs sup rs)))
          (ensures (mem_text x cells))
          (decreases rs) =
  match rs with
  | [] -> ()
  | r :: rest ->
    let tail = margin_additions aggs sup rest in
    match rollup_addition aggs sup r with
    | ONone -> margin_additions_in_cells x cells aggs sup rest
    | OSome chosen ->
      mem_add_unique x chosen tail;
      if x = chosen then rollup_addition_in_cells cells aggs sup r
      else margin_additions_in_cells x cells aggs sup rest

let rec tracker_additions_in_unsup
  (x: text)
  (k_min: int)
  (aggs: list agg_cell)
  (all_unsup: list text)
  (rem_unsup: list text)
  : Lemma (requires (mem_text x (tracker_additions k_min aggs all_unsup rem_unsup)))
          (ensures (mem_text x rem_unsup))
          (decreases rem_unsup) =
  match rem_unsup with
  | [] -> ()
  | cidA :: rest ->
    let tail = tracker_additions k_min aggs all_unsup rest in
    if any_tracker_conflict_with k_min aggs cidA (lookup_agg cidA aggs).ac_respondents all_unsup then (
      mem_add_unique x cidA tail;
      if x = cidA then () else tracker_additions_in_unsup x k_min aggs all_unsup rest
    ) else
      tracker_additions_in_unsup x k_min aggs all_unsup rest

let step_suppress_in_cells
  (x: text)
  (spec: release_grid_spec)
  (aggs: list agg_cell)
  (sup: list text)
  : Lemma (requires (valid_grid_spec spec && subset_texts sup spec.rg_cell_ids
                     && mem_text x (step_suppress spec aggs sup)))
          (ensures (mem_text x spec.rg_cell_ids)) =
  let unsup = filter_not_in sup spec.rg_cell_ids in
  let t_adds = tracker_additions spec.rg_k_min aggs unsup unsup in
  let m_adds = margin_additions aggs sup spec.rg_rollups in
  mem_union_texts x m_adds (union_texts t_adds sup);
  if mem_text x m_adds then
    margin_additions_in_cells x spec.rg_cell_ids aggs sup spec.rg_rollups
  else (
    mem_union_texts x t_adds sup;
    if mem_text x t_adds then (
      tracker_additions_in_unsup x spec.rg_k_min aggs unsup unsup;
      mem_filter_not_in x sup spec.rg_cell_ids
    ) else
      subset_elim x sup spec.rg_cell_ids
  )

let step_preserves_subset_cells
  (spec: release_grid_spec)
  (aggs: list agg_cell)
  (sup: list text)
  : Lemma (requires (valid_grid_spec spec && subset_texts sup spec.rg_cell_ids))
          (ensures (subset_texts (step_suppress spec aggs sup) spec.rg_cell_ids)) =
  let next = step_suppress spec aggs sup in
  let aux (x: text) : Lemma (mem_text x next ==> mem_text x spec.rg_cell_ids) =
    if mem_text x next then step_suppress_in_cells x spec aggs sup else ()
  in
  Classical.forall_intro aux;
  subset_intro next spec.rg_cell_ids

let rec count_unsuppressed_monotone (cells: list text) (sup1: list text) (sup2: list text)
  : Lemma (requires (forall (x: text). mem_text x sup1 ==> mem_text x sup2))
          (ensures (count_unsuppressed cells sup2 <= count_unsuppressed cells sup1))
          (decreases cells) =
  match cells with
  | [] -> ()
  | _ :: rest -> count_unsuppressed_monotone rest sup1 sup2

let rec count_unsuppressed_strict_decrease
  (w: text)
  (cells: list text)
  (sup1: list text)
  (sup2: list text)
  : Lemma (requires ((forall (x: text). mem_text x sup1 ==> mem_text x sup2)
                     && mem_text w cells
                     && (not (mem_text w sup1))
                     && mem_text w sup2))
          (ensures (count_unsuppressed cells sup2 < count_unsuppressed cells sup1))
          (decreases cells) =
  match cells with
  | h :: rest ->
    if h = w then count_unsuppressed_monotone rest sup1 sup2
    else count_unsuppressed_strict_decrease w rest sup1 sup2

let rec not_subset_decreases_unsuppressed
  (rem_next: list text)
  (cells: list text)
  (sup1: list text)
  (sup2: list text)
  : Lemma (requires ((forall (x: text). mem_text x sup1 ==> mem_text x sup2)
                     && subset_texts rem_next cells
                     && subset_texts rem_next sup2
                     && (not (subset_texts rem_next sup1))))
          (ensures (count_unsuppressed cells sup2 < count_unsuppressed cells sup1))
          (decreases rem_next) =
  match rem_next with
  | h :: rest ->
    if not (mem_text h sup1) then
      count_unsuppressed_strict_decrease h cells sup1 sup2
    else
      not_subset_decreases_unsuppressed rest cells sup1 sup2

let rec count_unsuppressed_le_len (cells: list text) (sup: list text)
  : Lemma (ensures (count_unsuppressed cells sup <= len cells))
          (decreases cells) =
  match cells with
  | [] -> ()
  | _ :: rest -> count_unsuppressed_le_len rest sup

let rec primary_subset_cells (spec: release_grid_spec) (aggs: list agg_cell) (cells: list text)
  : Lemma (ensures (subset_texts (primary_suppressed_cells spec aggs cells) cells))
          (decreases cells) =
  match cells with
  | [] -> ()
  | cid :: rest ->
    primary_subset_cells spec aggs rest;
    let tail = primary_suppressed_cells spec aggs rest in
    let cur = primary_suppressed_cells spec aggs cells in
    let aux (x: text) : Lemma (mem_text x cur ==> mem_text x cells) =
      if mem_text x cur then (
        if is_primary_suppressed spec (lookup_agg cid aggs) then (
          mem_add_unique x cid tail;
          if x = cid then () else subset_elim x tail rest
        ) else
          subset_elim x tail rest
      ) else ()
    in
    Classical.forall_intro aux;
    subset_intro cur cells

let rec fixpoint_reaches_stationary
  (fuel: nat)
  (spec: release_grid_spec)
  (aggs: list agg_cell)
  (sup: list text)
  : Lemma (requires (valid_grid_spec spec
                     && subset_texts sup spec.rg_cell_ids
                     && fuel >= count_unsuppressed spec.rg_cell_ids sup))
          (ensures (let res = fixpoint_loop fuel spec aggs sup in
                    subset_texts (step_suppress spec aggs res) res))
          (decreases fuel) =
  let next = step_suppress spec aggs sup in
  if subset_texts next sup then ()
  else (
    step_preserves_subset_cells spec aggs sup;
    subset_refl next;
    let mono (x: text) : Lemma (mem_text x sup ==> mem_text x next) =
      if mem_text x sup then step_suppress_monotone x spec aggs sup else ()
    in
    Classical.forall_intro mono;
    not_subset_decreases_unsuppressed next spec.rg_cell_ids sup next;
    fixpoint_reaches_stationary (fuel - 1) spec aggs next
  )

(* ───────────────────────────────────────────────────────────────────
   Section 2: Primary k-threshold & exact-integer (n, k)-dominance soundness
   ─────────────────────────────────────────────────────────────────── *)

let rec mem_primary_iff
  (cid: text)
  (spec: release_grid_spec)
  (aggs: list agg_cell)
  (cells: list text)
  : Lemma (requires (mem_text cid cells))
          (ensures (is_primary_suppressed spec (lookup_agg cid aggs) ==> mem_text cid (primary_suppressed_cells spec aggs cells)))
          (decreases cells) =
  match cells with
  | h :: rest ->
    let tail = primary_suppressed_cells spec aggs rest in
    if h = cid then (
      if is_primary_suppressed spec (lookup_agg cid aggs) then
        mem_add_unique cid cid tail
      else ()
    ) else (
      mem_primary_iff cid spec aggs rest;
      if is_primary_suppressed spec (lookup_agg h aggs) then
        mem_add_unique cid h tail
      else ()
    )

let rec mem_ec (e: evaluated_cell) (xs: list evaluated_cell) : Tot bool (decreases xs) =
  match xs with
  | [] -> false
  | y :: rest -> if y = e then true else mem_ec e rest

let rec project_cell_sound
  (ec: evaluated_cell)
  (aggs: list agg_cell)
  (sup: list text)
  (cells: list text)
  : Lemma (requires (mem_ec ec (project_outcomes aggs sup cells)))
          (ensures (mem_text ec.ec_cell_id cells
                    && (match ec.ec_outcome with
                        | CWithheld -> mem_text ec.ec_cell_id sup
                        | CReleased s ->
                          (not (mem_text ec.ec_cell_id sup))
                          && s.rs_distinct_count = (lookup_agg ec.ec_cell_id aggs).ac_distinct_count
                          && s.rs_total_magnitude = (lookup_agg ec.ec_cell_id aggs).ac_total_magnitude)))
          (decreases cells) =
  match cells with
  | cid :: rest ->
    let head_out =
      if mem_text cid sup then CWithheld
      else
        let a = lookup_agg cid aggs in
        CReleased { rs_distinct_count = a.ac_distinct_count; rs_total_magnitude = a.ac_total_magnitude }
    in
    let head_ec = { ec_cell_id = cid; ec_outcome = head_out } in
    if ec = head_ec then () else project_cell_sound ec aggs sup rest

/// Theorem 1: Fail-closed invalid-input refusal, $k_{\min}$ distinct-respondent floor, and exact-integer $(n, k)$-dominance enforcement.
let primary_k_floor_and_dominance_sound
  (spec: release_grid_spec)
  (ds: list cell_dataset)
  (ec: evaluated_cell)
  (summary: released_summary)
  : Lemma (ensures (
      ((not (valid_grid_spec spec)) || (not (valid_dataset spec.rg_cell_ids ds))
       ==> evaluate_release_grid spec ds == GRefused)
      && (match evaluate_release_grid spec ds with
          | GRefused -> true
          | GOk cells ->
            (mem_ec ec cells && ec.ec_outcome == CReleased summary) ==>
              (let a = lookup_agg ec.ec_cell_id (aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds) in
               summary.rs_distinct_count >= spec.rg_k_min
               && summary.rs_distinct_count > 0
               && (not (is_dominated a.ac_top_n_magnitude summary.rs_total_magnitude spec.rg_max_share_num spec.rg_scale_denom)))))) =
  if (not (valid_grid_spec spec)) || (not (valid_dataset spec.rg_cell_ids ds)) then ()
  else (
    let aggs = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds in
    let primary = primary_suppressed_cells spec aggs spec.rg_cell_ids in
    let final_sup = fixpoint_loop (len spec.rg_cell_ids) spec aggs primary in
    let cells = project_outcomes aggs final_sup spec.rg_cell_ids in
    if mem_ec ec cells && ec.ec_outcome = CReleased summary then (
      project_cell_sound ec aggs final_sup spec.rg_cell_ids;
      mem_primary_iff ec.ec_cell_id spec aggs spec.rg_cell_ids;
      if mem_text ec.ec_cell_id primary then
        fixpoint_loop_monotone ec.ec_cell_id (len spec.rg_cell_ids) spec aggs primary
      else ()
    ) else ()
  )

(* ───────────────────────────────────────────────────────────────────
   Section 3: Tracker-differencing & margin-complement fixpoint soundness
   ─────────────────────────────────────────────────────────────────── *)

let rec exists_conflict_implies_any
  (k_min: int)
  (aggs: list agg_cell)
  (cidA: text)
  (sA: list text)
  (cidB: text)
  (unsup: list text)
  : Lemma (requires (mem_text cidB unsup
                     && cidA <> cidB
                     && has_tracker_conflict k_min sA (lookup_agg cidB aggs).ac_respondents))
          (ensures (any_tracker_conflict_with k_min aggs cidA sA unsup))
          (decreases unsup) =
  match unsup with
  | h :: rest -> if h = cidB then () else exists_conflict_implies_any k_min aggs cidA sA cidB rest

let rec conflict_in_tracker_additions
  (k_min: int)
  (aggs: list agg_cell)
  (cidA: text)
  (all_unsup: list text)
  (rem_unsup: list text)
  : Lemma (requires (mem_text cidA rem_unsup
                     && any_tracker_conflict_with k_min aggs cidA (lookup_agg cidA aggs).ac_respondents all_unsup))
          (ensures (mem_text cidA (tracker_additions k_min aggs all_unsup rem_unsup)))
          (decreases rem_unsup) =
  match rem_unsup with
  | h :: rest ->
    let tail = tracker_additions k_min aggs all_unsup rest in
    if h = cidA then mem_add_unique cidA cidA tail
    else (
      conflict_in_tracker_additions k_min aggs cidA all_unsup rest;
      if any_tracker_conflict_with k_min aggs h (lookup_agg h aggs).ac_respondents all_unsup then
        mem_add_unique cidA h tail
      else ()
    )

let rec mem_rollup (r: margin_rollup) (rs: list margin_rollup) : Tot bool (decreases rs) =
  match rs with
  | [] -> false
  | h :: rest -> if h = r then true else mem_rollup r rest

let rec rollup_addition_in_margin_additions
  (aggs: list agg_cell)
  (sup: list text)
  (r: margin_rollup)
  (chosen: text)
  (rs: list margin_rollup)
  : Lemma (requires (mem_rollup r rs && rollup_addition aggs sup r == OSome chosen))
          (ensures (mem_text chosen (margin_additions aggs sup rs)))
          (decreases rs) =
  match rs with
  | h :: rest ->
    let tail = margin_additions aggs sup rest in
    if h = r then mem_add_unique chosen chosen tail
    else (
      rollup_addition_in_margin_additions aggs sup r chosen rest;
      match rollup_addition aggs sup h with
      | ONone -> ()
      | OSome other -> mem_add_unique chosen other tail
    )

let rec find_CellOutcome (cid: text) (cells: list evaluated_cell) : Tot (opt cell_outcome) (decreases cells) =
  match cells with
  | [] -> ONone
  | ec :: rest -> if ec.ec_cell_id = cid then OSome ec.ec_outcome else find_CellOutcome cid rest

let rec find_outcome_exact
  (cid: text)
  (aggs: list agg_cell)
  (sup: list text)
  (cells: list text)
  : Lemma (requires (mem_text cid cells))
          (ensures (match find_CellOutcome cid (project_outcomes aggs sup cells) with
                    | OSome CWithheld -> mem_text cid sup
                    | OSome (CReleased _) -> not (mem_text cid sup)
                    | ONone -> false))
          (decreases cells) =
  match cells with
  | h :: rest -> if h = cid then () else find_outcome_exact cid aggs sup rest

let non_empty_unsup_when_one_sup
  (sup: list text)
  (cs: list text)
  : Lemma (requires (len cs >= 2 && len (filter_in sup cs) = 1))
          (ensures (Cons? (filter_not_in sup cs))) =
  match cs with
  | c1 :: c2 :: _ ->
    if mem_text c1 sup then (
      if mem_text c2 sup then ()
      else ()
    ) else ()

let all_unsup_when_zero_sup
  (sup: list text)
  (cs: list text)
  : Lemma (requires (Cons? cs && len (filter_in sup cs) = 0))
          (ensures (Cons? (filter_not_in sup cs))) =
  match cs with
  | _ :: _ -> ()

/// Theorem 2: At termination of `evaluate_release_grid`, zero released pair `(cidA, cidB)` has a pairwise tracker
/// conflict and zero declared `margin_rollup` leaves a single-child hole or an all-children parent reconstruction.
let tracker_and_margin_fixpoint_sound
  (spec: release_grid_spec)
  (ds: list cell_dataset)
  (cidA: text)
  (cidB: text)
  (r: margin_rollup)
  : Lemma (requires (valid_grid_spec spec && valid_dataset spec.rg_cell_ids ds))
          (ensures (
            let aggs = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds in
            let primary = primary_suppressed_cells spec aggs spec.rg_cell_ids in
            let final_sup = fixpoint_loop (len spec.rg_cell_ids) spec aggs primary in
            ((mem_text cidA spec.rg_cell_ids
              && mem_text cidB spec.rg_cell_ids
              && cidA <> cidB
              && (not (mem_text cidA final_sup))
              && (not (mem_text cidB final_sup)))
             ==> has_tracker_conflict spec.rg_k_min (lookup_agg cidA aggs).ac_respondents (lookup_agg cidB aggs).ac_respondents == false)
            && (mem_rollup r spec.rg_rollups ==>
                (let cs = sort_unique_texts r.mr_children in
                 let p_sup = mem_text r.mr_parent final_sup in
                 let sup_cnt = len (filter_in final_sup cs) in
                 (len cs = 1 ==> (p_sup == (sup_cnt = 1)))
                 && (len cs >= 2 ==> (not ((not p_sup) && sup_cnt = 1)))
                 && (len cs >= 2 ==> (not (p_sup && sup_cnt = 0))))))) =
  let aggs = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds in
  let primary = primary_suppressed_cells spec aggs spec.rg_cell_ids in
  primary_subset_cells spec aggs spec.rg_cell_ids;
  count_unsuppressed_le_len spec.rg_cell_ids primary;
  fixpoint_reaches_stationary (len spec.rg_cell_ids) spec aggs primary;
  let final_sup = fixpoint_loop (len spec.rg_cell_ids) spec aggs primary in
  let next = step_suppress spec aggs final_sup in
  let unsup = filter_not_in final_sup spec.rg_cell_ids in
  let t_adds = tracker_additions spec.rg_k_min aggs unsup unsup in
  let m_adds = margin_additions aggs final_sup spec.rg_rollups in
  if
    mem_text cidA spec.rg_cell_ids
    && mem_text cidB spec.rg_cell_ids
    && cidA <> cidB
    && (not (mem_text cidA final_sup))
    && (not (mem_text cidB final_sup))
    && has_tracker_conflict spec.rg_k_min (lookup_agg cidA aggs).ac_respondents (lookup_agg cidB aggs).ac_respondents
  then (
    mem_filter_not_in cidA final_sup spec.rg_cell_ids;
    mem_filter_not_in cidB final_sup spec.rg_cell_ids;
    exists_conflict_implies_any spec.rg_k_min aggs cidA (lookup_agg cidA aggs).ac_respondents cidB unsup;
    conflict_in_tracker_additions spec.rg_k_min aggs cidA unsup unsup;
    mem_union_texts cidA t_adds final_sup;
    mem_union_texts cidA m_adds (union_texts t_adds final_sup);
    subset_elim cidA next final_sup
  ) else ();
  if mem_rollup r spec.rg_rollups then (
    let cs = sort_unique_texts r.mr_children in
    let p_sup = mem_text r.mr_parent final_sup in
    let sup_cs = filter_in final_sup cs in
    let unsup_cs = filter_not_in final_sup cs in
    match cs with
    | [] -> ()
    | [only_child] ->
      let c_sup = mem_text only_child final_sup in
      if c_sup && (not p_sup) then (
        rollup_addition_in_margin_additions aggs final_sup r r.mr_parent spec.rg_rollups;
        mem_union_texts r.mr_parent m_adds (union_texts t_adds final_sup);
        subset_elim r.mr_parent next final_sup
      ) else if p_sup && (not c_sup) then (
        rollup_addition_in_margin_additions aggs final_sup r only_child spec.rg_rollups;
        mem_union_texts only_child m_adds (union_texts t_adds final_sup);
        subset_elim only_child next final_sup
      ) else ()
    | _ :: _ :: _ ->
      if (not p_sup) && len sup_cs = 1 then (
        non_empty_unsup_when_one_sup final_sup cs;
        let first :: rest = unsup_cs in
        let chosen = pick_smallest_count_then_id aggs first rest in
        pick_smallest_in_candidates aggs first (lookup_agg first aggs).ac_distinct_count rest;
        if chosen = first then mem_filter_not_in first final_sup cs
        else mem_filter_not_in chosen final_sup cs;
        rollup_addition_in_margin_additions aggs final_sup r chosen spec.rg_rollups;
        mem_union_texts chosen m_adds (union_texts t_adds final_sup);
        subset_elim chosen next final_sup
      ) else if p_sup && len sup_cs = 0 then (
        all_unsup_when_zero_sup final_sup cs;
        let first :: rest = unsup_cs in
        let chosen = pick_smallest_count_then_id aggs first rest in
        pick_smallest_in_candidates aggs first (lookup_agg first aggs).ac_distinct_count rest;
        if chosen = first then mem_filter_not_in first final_sup cs
        else mem_filter_not_in chosen final_sup cs;
        rollup_addition_in_margin_additions aggs final_sup r chosen spec.rg_rollups;
        mem_union_texts chosen m_adds (union_texts t_adds final_sup);
        subset_elim chosen next final_sup
      ) else ()
  ) else ()

(* ───────────────────────────────────────────────────────────────────
   Section 4: Blindness to suppressed cells & Dataset Noninterference Theorems
   ─────────────────────────────────────────────────────────────────── *)

let rec aggs_agree_outside (sup: list text) (aggs1: list agg_cell) (aggs2: list agg_cell) (cells: list text)
  : Tot bool (decreases cells) =
  match cells with
  | [] -> true
  | cid :: rest ->
    (mem_text cid sup || lookup_agg cid aggs1 = lookup_agg cid aggs2)
    && aggs_agree_outside sup aggs1 aggs2 rest

let rec aggs_agree_outside_elim
  (cid: text)
  (sup: list text)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (cells: list text)
  : Lemma (requires (aggs_agree_outside sup aggs1 aggs2 cells
                     && mem_text cid cells
                     && (not (mem_text cid sup))))
          (ensures (lookup_agg cid aggs1 == lookup_agg cid aggs2))
          (decreases cells) =
  match cells with
  | h :: rest -> if h = cid then () else aggs_agree_outside_elim cid sup aggs1 aggs2 rest

let rec aggs_agree_outside_monotone
  (sup1: list text)
  (sup2: list text)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (cells: list text)
  : Lemma (requires (aggs_agree_outside sup1 aggs1 aggs2 cells
                     && (forall (x: text). mem_text x sup1 ==> mem_text x sup2)))
          (ensures (aggs_agree_outside sup2 aggs1 aggs2 cells))
          (decreases cells) =
  match cells with
  | [] -> ()
  | _ :: rest -> aggs_agree_outside_monotone sup1 sup2 aggs1 aggs2 rest

let rec any_tracker_conflict_blind
  (k_min: int)
  (sup: list text)
  (cells: list text)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (cidA: text)
  (sA: list text)
  (unsup: list text)
  : Lemma (requires (aggs_agree_outside sup aggs1 aggs2 cells
                     && (forall (u: text). mem_text u unsup ==> (mem_text u cells && not (mem_text u sup)))))
          (ensures (any_tracker_conflict_with k_min aggs1 cidA sA unsup
                    == any_tracker_conflict_with k_min aggs2 cidA sA unsup))
          (decreases unsup) =
  match unsup with
  | [] -> ()
  | cidB :: rest ->
    aggs_agree_outside_elim cidB sup aggs1 aggs2 cells;
    any_tracker_conflict_blind k_min sup cells aggs1 aggs2 cidA sA rest

let rec tracker_additions_blind
  (k_min: int)
  (sup: list text)
  (cells: list text)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (all_unsup: list text)
  (rem_unsup: list text)
  : Lemma (requires (aggs_agree_outside sup aggs1 aggs2 cells
                     && (forall (u: text). mem_text u all_unsup ==> (mem_text u cells && not (mem_text u sup)))
                     && (forall (u: text). mem_text u rem_unsup ==> (mem_text u cells && not (mem_text u sup)))))
          (ensures (tracker_additions k_min aggs1 all_unsup rem_unsup
                    == tracker_additions k_min aggs2 all_unsup rem_unsup))
          (decreases rem_unsup) =
  match rem_unsup with
  | [] -> ()
  | cidA :: rest ->
    aggs_agree_outside_elim cidA sup aggs1 aggs2 cells;
    any_tracker_conflict_blind k_min sup cells aggs1 aggs2 cidA (lookup_agg cidA aggs1).ac_respondents all_unsup;
    tracker_additions_blind k_min sup cells aggs1 aggs2 all_unsup rest

let rec pick_smallest_loop_blind
  (sup: list text)
  (cells: list text)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (best_id: text)
  (best_cnt: nat)
  (rem: list text)
  : Lemma (requires (aggs_agree_outside sup aggs1 aggs2 cells
                     && (forall (u: text). mem_text u rem ==> (mem_text u cells && not (mem_text u sup)))))
          (ensures (pick_smallest_loop aggs1 best_id best_cnt rem
                    == pick_smallest_loop aggs2 best_id best_cnt rem))
          (decreases rem) =
  match rem with
  | [] -> ()
  | cid :: tail ->
    aggs_agree_outside_elim cid sup aggs1 aggs2 cells;
    let cnt = (lookup_agg cid aggs1).ac_distinct_count in
    if cnt < best_cnt || (cnt = best_cnt && text_lt cid best_id) then
      pick_smallest_loop_blind sup cells aggs1 aggs2 cid cnt tail
    else
      pick_smallest_loop_blind sup cells aggs1 aggs2 best_id best_cnt tail

let rollup_addition_blind
  (sup: list text)
  (cells: list text)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (r: margin_rollup)
  : Lemma (requires (valid_rollup cells r && aggs_agree_outside sup aggs1 aggs2 cells))
          (ensures (rollup_addition aggs1 sup r == rollup_addition aggs2 sup r)) =
  let cs = sort_unique_texts r.mr_children in
  match cs with
  | [] -> ()
  | [_] -> ()
  | _ :: _ :: _ ->
    let p_sup = mem_text r.mr_parent sup in
    let sup_cs = filter_in sup cs in
    let unsup_cs = filter_not_in sup cs in
    if ((not p_sup) && len sup_cs = 1) || (p_sup && len sup_cs = 0) then
      match unsup_cs with
      | [] -> ()
      | first :: rest ->
        let check_unsup (u: text) : Lemma (mem_text u unsup_cs ==> (mem_text u cells && not (mem_text u sup))) =
          if mem_text u unsup_cs then (
            mem_filter_not_in u sup cs;
            mem_sort_unique u r.mr_children;
            subset_elim u r.mr_children cells
          ) else ()
        in
        Classical.forall_intro check_unsup;
        aggs_agree_outside_elim first sup aggs1 aggs2 cells;
        pick_smallest_loop_blind sup cells aggs1 aggs2 first (lookup_agg first aggs1).ac_distinct_count rest
    else ()

let rec margin_additions_blind
  (sup: list text)
  (cells: list text)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (rs: list margin_rollup)
  : Lemma (requires (valid_rollups cells rs && aggs_agree_outside sup aggs1 aggs2 cells))
          (ensures (margin_additions aggs1 sup rs == margin_additions aggs2 sup rs))
          (decreases rs) =
  match rs with
  | [] -> ()
  | r :: rest ->
    rollup_addition_blind sup cells aggs1 aggs2 r;
    margin_additions_blind sup cells aggs1 aggs2 rest

let step_blind_to_suppressed
  (spec: release_grid_spec)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (sup: list text)
  : Lemma (requires (valid_grid_spec spec && aggs_agree_outside sup aggs1 aggs2 spec.rg_cell_ids))
          (ensures (step_suppress spec aggs1 sup == step_suppress spec aggs2 sup)) =
  let unsup = filter_not_in sup spec.rg_cell_ids in
  let check_u (u: text) : Lemma (mem_text u unsup ==> (mem_text u spec.rg_cell_ids && not (mem_text u sup))) =
    mem_filter_not_in u sup spec.rg_cell_ids
  in
  Classical.forall_intro check_u;
  tracker_additions_blind spec.rg_k_min sup spec.rg_cell_ids aggs1 aggs2 unsup unsup;
  margin_additions_blind sup spec.rg_cell_ids aggs1 aggs2 spec.rg_rollups

let rec fixpoint_blind_to_suppressed
  (fuel: nat)
  (spec: release_grid_spec)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (sup: list text)
  : Lemma (requires (valid_grid_spec spec && aggs_agree_outside sup aggs1 aggs2 spec.rg_cell_ids))
          (ensures (fixpoint_loop fuel spec aggs1 sup == fixpoint_loop fuel spec aggs2 sup))
          (decreases fuel) =
  step_blind_to_suppressed spec aggs1 aggs2 sup;
  let next = step_suppress spec aggs1 sup in
  if subset_texts next sup then ()
  else if fuel = 0 then ()
  else (
    let mono (x: text) : Lemma (mem_text x sup ==> mem_text x next) =
      if mem_text x sup then step_suppress_monotone x spec aggs1 sup else ()
    in
    Classical.forall_intro mono;
    aggs_agree_outside_monotone sup next aggs1 aggs2 spec.rg_cell_ids;
    fixpoint_blind_to_suppressed (fuel - 1) spec aggs1 aggs2 next
  )

let rec project_outcomes_blind
  (sup: list text)
  (all_cells: list text)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (rem_cells: list text)
  : Lemma (requires (aggs_agree_outside sup aggs1 aggs2 all_cells
                     && subset_texts rem_cells all_cells))
          (ensures (project_outcomes aggs1 sup rem_cells == project_outcomes aggs2 sup rem_cells))
          (decreases rem_cells) =
  match rem_cells with
  | [] -> ()
  | cid :: rest ->
    if mem_text cid sup then ()
    else (
      subset_elim cid rem_cells all_cells;
      aggs_agree_outside_elim cid sup aggs1 aggs2 all_cells
    );
    project_outcomes_blind sup all_cells aggs1 aggs2 rest

let rec same_primary_cells
  (spec: release_grid_spec)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (cells: list text)
  : Tot bool (decreases cells) =
  match cells with
  | [] -> true
  | cid :: rest ->
    (let a1 = lookup_agg cid aggs1 in
     let a2 = lookup_agg cid aggs2 in
     (is_primary_suppressed spec a1 && is_primary_suppressed spec a2)
     || a1 = a2)
    && same_primary_cells spec aggs1 aggs2 rest

let rec same_primary_gives_equal_primary_list
  (spec: release_grid_spec)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (cells: list text)
  : Lemma (requires (same_primary_cells spec aggs1 aggs2 cells))
          (ensures (primary_suppressed_cells spec aggs1 cells == primary_suppressed_cells spec aggs2 cells))
          (decreases cells) =
  match cells with
  | [] -> ()
  | _ :: rest -> same_primary_gives_equal_primary_list spec aggs1 aggs2 rest

let rec same_primary_gives_aggs_agree
  (spec: release_grid_spec)
  (aggs1: list agg_cell)
  (aggs2: list agg_cell)
  (all_cells: list text)
  (rem_cells: list text)
  : Lemma (requires (same_primary_cells spec aggs1 aggs2 all_cells
                     && subset_texts rem_cells all_cells
                     && same_primary_cells spec aggs1 aggs2 rem_cells))
          (ensures (aggs_agree_outside (primary_suppressed_cells spec aggs1 all_cells) aggs1 aggs2 rem_cells))
          (decreases rem_cells) =
  match rem_cells with
  | [] -> ()
  | cid :: rest ->
    let a1 = lookup_agg cid aggs1 in
    let a2 = lookup_agg cid aggs2 in
    if is_primary_suppressed spec a1 && is_primary_suppressed spec a2 then (
      subset_elim cid rem_cells all_cells;
      mem_primary_iff cid spec aggs1 all_cells
    ) else ();
    same_primary_gives_aggs_agree spec aggs1 aggs2 all_cells rest

/// Theorem 3a: Primary-suppressed ($< k_{\min}$ or $(n, k)$-dominated) dataset noninterference across arbitrary
/// `ReleaseGrid` cell lattices and multi-dimensional `MarginRollup` hierarchies (`zero reconstruction leakage`).
let primary_suppressed_dataset_noninterference
  (spec: release_grid_spec)
  (ds1: list cell_dataset)
  (ds2: list cell_dataset)
  : Lemma (requires (valid_grid_spec spec
                     && valid_dataset spec.rg_cell_ids ds1
                     && valid_dataset spec.rg_cell_ids ds2
                     && same_primary_cells
                          spec
                          (aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds1)
                          (aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds2)
                          spec.rg_cell_ids))
          (ensures (evaluate_release_grid spec ds1 == evaluate_release_grid spec ds2)) =
  let aggs1 = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds1 in
  let aggs2 = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds2 in
  same_primary_gives_equal_primary_list spec aggs1 aggs2 spec.rg_cell_ids;
  subset_refl spec.rg_cell_ids;
  same_primary_gives_aggs_agree spec aggs1 aggs2 spec.rg_cell_ids spec.rg_cell_ids;
  let primary = primary_suppressed_cells spec aggs1 spec.rg_cell_ids in
  fixpoint_blind_to_suppressed (len spec.rg_cell_ids) spec aggs1 aggs2 primary;
  let final_sup = fixpoint_loop (len spec.rg_cell_ids) spec aggs1 primary in
  let mono (x: text) : Lemma (mem_text x primary ==> mem_text x final_sup) =
    if mem_text x primary then fixpoint_loop_monotone x (len spec.rg_cell_ids) spec aggs1 primary else ()
  in
  Classical.forall_intro mono;
  aggs_agree_outside_monotone primary final_sup aggs1 aggs2 spec.rg_cell_ids;
  project_outcomes_blind final_sup spec.rg_cell_ids aggs1 aggs2 spec.rg_cell_ids

/// Theorem 3b: Tracker-differenced residual dataset noninterference — when two datasets differ on an individual inside
/// an overlapping tracker-differenced cell (`|S_1 △ S_2| < k_min`) caught on the first tracker pass (`step1_1 == step1_2`),
/// all downstream margin-complement propagation, released summaries, and `CWithheld` markers are identical.
let tracker_residual_dataset_noninterference
  (spec: release_grid_spec)
  (ds1: list cell_dataset)
  (ds2: list cell_dataset)
  : Lemma (requires (valid_grid_spec spec
                     && valid_dataset spec.rg_cell_ids ds1
                     && valid_dataset spec.rg_cell_ids ds2
                     && (let aggs1 = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds1 in
                         let aggs2 = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds2 in
                         let p1 = primary_suppressed_cells spec aggs1 spec.rg_cell_ids in
                         let p2 = primary_suppressed_cells spec aggs2 spec.rg_cell_ids in
                         let s1 = step_suppress spec aggs1 p1 in
                         let s2 = step_suppress spec aggs2 p2 in
                         p1 = p2 && s1 = s2 && aggs_agree_outside s1 aggs1 aggs2 spec.rg_cell_ids)))
          (ensures (evaluate_release_grid spec ds1 == evaluate_release_grid spec ds2)) =
  let aggs1 = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds1 in
  let aggs2 = aggregate_all_cells spec.rg_dom_n spec.rg_cell_ids ds2 in
  let p = primary_suppressed_cells spec aggs1 spec.rg_cell_ids in
  let s = step_suppress spec aggs1 p in
  let n = len spec.rg_cell_ids in
  subset_refl spec.rg_cell_ids;
  if subset_texts s p then (
    let sub_sp (x: text) : Lemma (mem_text x s ==> mem_text x p) =
      if mem_text x s then subset_elim x s p else ()
    in
    Classical.forall_intro sub_sp;
    aggs_agree_outside_monotone s p aggs1 aggs2 spec.rg_cell_ids;
    fixpoint_blind_to_suppressed n spec aggs1 aggs2 p;
    project_outcomes_blind p spec.rg_cell_ids aggs1 aggs2 spec.rg_cell_ids
  ) else (
    // n >= 1 since valid_grid_spec enforces non-empty rg_cell_ids
    fixpoint_blind_to_suppressed (n - 1) spec aggs1 aggs2 s;
    let final_sup = fixpoint_loop (n - 1) spec aggs1 s in
    let mono (x: text) : Lemma (mem_text x s ==> mem_text x final_sup) =
      if mem_text x s then fixpoint_loop_monotone x (n - 1) spec aggs1 s else ()
    in
    Classical.forall_intro mono;
    aggs_agree_outside_monotone s final_sup aggs1 aggs2 spec.rg_cell_ids;
    project_outcomes_blind final_sup spec.rg_cell_ids aggs1 aggs2 spec.rg_cell_ids
  )

(* ───────────────────────────────────────────────────────────────────
   Section 5: Constructive witness that omitting tracker differencing leaks
   ─────────────────────────────────────────────────────────────────── *)

let witness_cell_a : text = [97]
let witness_cell_b : text = [98]
let witness_cell_c : text = [99]

let witness_r1 : text = [114; 49]
let witness_r2 : text = [114; 50]
let witness_r3 : text = [114; 51]
let witness_r4 : text = [114; 52]
let witness_r5 : text = [114; 53]
let witness_r6 : text = [114; 54]
let witness_target : text = [117]

let witness_spec : release_grid_spec = {
  rg_k_min = 3;
  rg_dom_n = 1;
  rg_max_share_num = 80;
  rg_scale_denom = 100;
  rg_cell_ids = [witness_cell_a; witness_cell_b; witness_cell_c];
  rg_rollups = [];
}

let witness_base_contribs : list contribution = [
  { cb_respondent = witness_r1; cb_magnitude = 10 };
  { cb_respondent = witness_r2; cb_magnitude = 20 };
  { cb_respondent = witness_r3; cb_magnitude = 30 };
]

let witness_disjoint_contribs : list contribution = [
  { cb_respondent = witness_r4; cb_magnitude = 15 };
  { cb_respondent = witness_r5; cb_magnitude = 25 };
  { cb_respondent = witness_r6; cb_magnitude = 35 };
]

let witness_ds1 : list cell_dataset = [
  { cd_cell_id = witness_cell_a; cd_contributions = witness_base_contribs };
  { cd_cell_id = witness_cell_b; cd_contributions = witness_base_contribs };
  { cd_cell_id = witness_cell_c; cd_contributions = witness_disjoint_contribs };
]

let witness_ds2 : list cell_dataset = [
  { cd_cell_id = witness_cell_a; cd_contributions = witness_base_contribs };
  { cd_cell_id = witness_cell_b; cd_contributions = { cb_respondent = witness_target; cb_magnitude = 77 } :: witness_base_contribs };
  { cd_cell_id = witness_cell_c; cd_contributions = witness_disjoint_contribs };
]

/// Theorem 4: Constructive proof that when two overlapping queries `a` and `b` isolate a single target respondent
/// (`|S_b(ds2) \ S_a| = 1 < rg_k_min = 3`) while individually satisfying $k_{\min}$ and $(n, k)$-dominance,
/// `evaluate_without_tracker` leaks the target's exact presence and magnitude (`137 - 60 = 77`), whereas
/// `evaluate_release_grid` produces identical outputs on `witness_ds1` and `witness_ds2` while still releasing the
/// unaffected disjoint cell `c` (`count = 3, sum = 75`).
#push-options "--fuel 8 --ifuel 2"
let omitted_tracker_check_leaks_witness ()
  : Lemma (ensures (
      evaluate_without_tracker witness_spec witness_ds1 <> evaluate_without_tracker witness_spec witness_ds2
      && evaluate_release_grid witness_spec witness_ds1 == evaluate_release_grid witness_spec witness_ds2
      && evaluate_release_grid witness_spec witness_ds2
         == GOk [
              { ec_cell_id = witness_cell_a; ec_outcome = CWithheld };
              { ec_cell_id = witness_cell_b; ec_outcome = CWithheld };
              { ec_cell_id = witness_cell_c; ec_outcome = CReleased { rs_distinct_count = 3; rs_total_magnitude = 75 } }
            ])) =
  assert_norm (evaluate_without_tracker witness_spec witness_ds1 <> evaluate_without_tracker witness_spec witness_ds2);
  assert_norm (
    evaluate_release_grid witness_spec witness_ds1
    == GOk [
         { ec_cell_id = witness_cell_a; ec_outcome = CWithheld };
         { ec_cell_id = witness_cell_b; ec_outcome = CWithheld };
         { ec_cell_id = witness_cell_c; ec_outcome = CReleased { rs_distinct_count = 3; rs_total_magnitude = 75 } }
       ]);
  assert_norm (
    evaluate_release_grid witness_spec witness_ds2
    == GOk [
         { ec_cell_id = witness_cell_a; ec_outcome = CWithheld };
         { ec_cell_id = witness_cell_b; ec_outcome = CWithheld };
         { ec_cell_id = witness_cell_c; ec_outcome = CReleased { rs_distinct_count = 3; rs_total_magnitude = 75 } }
       ])
#pop-options
