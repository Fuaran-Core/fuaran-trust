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

/// Formal model of the `Fuaran.Trust` pre-normalisation retrieval admission algebra
/// (`src/Fuaran.Trust/Retrieval.fs`, `RetrievalAdmission.admitThenNormalizeAndTopK`):
///
///   1. `admitted_only_and_bounded_topk`: every returned candidate carries an affirmative `PassageVerdict` matching
///      `target_scope` and a non-empty identifier, normalized rational score `0 <= nc_norm_num <= nc_norm_den` with
///      `nc_norm_den > 0`, and output count bounded by `max 0 top_k`.
///   2. `admission_score_noninterference` (and `insert_inadmissible_invariant`): filtering candidates by
///      `PassageVerdict` BEFORE min-max score normalisation and `TopK` guarantees that any two candidate pools
///      sharing the same admitted sub-list produce identical returned ids, ordering, and normalized scores —
///      eliminating cross-collection score side-channels regardless of the presence, count, positions, or extreme raw
///      scores of inadmissible candidates.
///   3. `post_normalisation_side_channel_witness`: constructive witness proving that post-normalisation filtering
///      (`post_normalize_then_admit`) leaks inadmissible outlier scores into admitted candidates' normalized scores
///      and drops admissible results below a `minNormalizedScore` floor.
module RetrievalAlgebra

#set-options "--fuel 1 --ifuel 1"

(* ───────────────────────────────────────────────────────────────────
   Self-contained closed helper types (`Prims` only)
   ─────────────────────────────────────────────────────────────────── *)

type opt (a: Type0) =
  | ONone : opt a
  | OSome : item: a -> opt a

type pair (a: Type0) (b: Type0) =
  | Pair : first: a -> second: b -> pair a b

type text = list int

let rec len (#a: Type0) (xs: list a) : Tot nat (decreases xs) =
  match xs with
  | [] -> 0
  | _ :: rest -> 1 + len rest

let rec append (#a: Type0) (xs: list a) (ys: list a) : Tot (list a) (decreases xs) =
  match xs with
  | [] -> ys
  | x :: rest -> x :: append rest ys

let non_empty (s: text) : Tot bool =
  match s with
  | [] -> false
  | _ :: _ -> true

let rec text_lt (a: text) (b: text) : Tot bool (decreases a) =
  match a, b with
  | [], [] -> false
  | [], _ :: _ -> true
  | _ :: _, [] -> false
  | ca :: ra, cb :: rb ->
    if ca < cb then true
    else if ca > cb then false
    else text_lt ra rb

(* ───────────────────────────────────────────────────────────────────
   Candidates, pre-normalisation admission, min-max rational scores, and TopK
   ─────────────────────────────────────────────────────────────────── *)

type passage_verdict_tag =
  | PVAdmitted : passage_id: text -> scope: text -> passage_verdict_tag
  | PVRefused : reason: text -> passage_verdict_tag

type raw_candidate = {
  rc_id: text;
  rc_raw_score: int;
  rc_verdict: passage_verdict_tag;
}

/// Exact rational representation `nc_norm_num / nc_norm_den` of `(raw - minS) / (maxS - minS)` (`1 / 1` when `maxS = minS`).
type norm_candidate = {
  nc_id: text;
  nc_raw_score: int;
  nc_norm_num: int;
  nc_norm_den: int;
  nc_scope: text;
}

let is_admitted_for (target_scope: text) (c: raw_candidate) : Tot bool =
  if not (non_empty c.rc_id) then false
  else
    match c.rc_verdict with
    | PVAdmitted pid sc -> (pid = c.rc_id) && (sc = target_scope)
    | PVRefused _ -> false

let rec admit_pool (target_scope: text) (pool: list raw_candidate) : Tot (list raw_candidate) (decreases pool) =
  match pool with
  | [] -> []
  | c :: rest ->
    if is_admitted_for target_scope c then c :: admit_pool target_scope rest
    else admit_pool target_scope rest

/// Ordering predicate: `a` ranks strictly ahead of `b` when `a.rc_raw_score > b.rc_raw_score`, or scores tie and `text_lt a.rc_id b.rc_id`.
let ranks_before (a: raw_candidate) (b: raw_candidate) : Tot bool =
  if a.rc_raw_score > b.rc_raw_score then true
  else if a.rc_raw_score < b.rc_raw_score then false
  else text_lt a.rc_id b.rc_id

let rec insert_candidate (c: raw_candidate) (sorted: list raw_candidate) : Tot (list raw_candidate) (decreases sorted) =
  match sorted with
  | [] -> [c]
  | head :: rest ->
    if ranks_before head c then head :: insert_candidate c rest else c :: sorted

let rec sort_candidates (cs: list raw_candidate) : Tot (list raw_candidate) (decreases cs) =
  match cs with
  | [] -> []
  | c :: rest -> insert_candidate c (sort_candidates rest)

let rec min_score_acc (cur: int) (cs: list raw_candidate) : Tot int (decreases cs) =
  match cs with
  | [] -> cur
  | c :: rest -> min_score_acc (if c.rc_raw_score < cur then c.rc_raw_score else cur) rest

let rec max_score_acc (cur: int) (cs: list raw_candidate) : Tot int (decreases cs) =
  match cs with
  | [] -> cur
  | c :: rest -> max_score_acc (if c.rc_raw_score > cur then c.rc_raw_score else cur) rest

let normalize_one (min_s: int) (max_s: int) (target_scope: text) (c: raw_candidate) : Tot norm_candidate =
  let range = max_s - min_s in
  if range <= 0 then
    { nc_id = c.rc_id; nc_raw_score = c.rc_raw_score; nc_norm_num = 1; nc_norm_den = 1; nc_scope = target_scope }
  else
    { nc_id = c.rc_id; nc_raw_score = c.rc_raw_score; nc_norm_num = c.rc_raw_score - min_s; nc_norm_den = range; nc_scope = target_scope }

let rec map_normalize (min_s: int) (max_s: int) (target_scope: text) (cs: list raw_candidate)
  : Tot (list norm_candidate) (decreases cs) =
  match cs with
  | [] -> []
  | c :: rest -> normalize_one min_s max_s target_scope c :: map_normalize min_s max_s target_scope rest

let normalize_admitted_sorted (target_scope: text) (sorted: list raw_candidate) : Tot (list norm_candidate) =
  match sorted with
  | [] -> []
  | first :: rest ->
    let min_s = min_score_acc first.rc_raw_score rest in
    let max_s = max_score_acc first.rc_raw_score rest in
    map_normalize min_s max_s target_scope sorted

/// Exact rational comparison `nc_norm_num / nc_norm_den >= floor_num / floor_den` when `floor_den > 0` and `nc_norm_den > 0`.
let meets_floor (floor: pair int int) (nc: norm_candidate) : Tot bool =
  match floor with
  | Pair f_num f_den ->
    if f_den <= 0 then false
    else (nc.nc_norm_num * f_den) >= (f_num * nc.nc_norm_den)

let rec filter_floor (opt_floor: opt (pair int int)) (cs: list norm_candidate)
  : Tot (list norm_candidate) (decreases cs) =
  match opt_floor with
  | ONone -> cs
  | OSome fl ->
    match cs with
    | [] -> []
    | c :: rest ->
      if meets_floor fl c then c :: filter_floor opt_floor rest
      else filter_floor opt_floor rest

let rec take_top_k (k: int) (cs: list norm_candidate) : Tot (list norm_candidate) (decreases cs) =
  if k <= 0 then []
  else
    match cs with
    | [] -> []
    | c :: rest -> c :: take_top_k (k - 1) rest

/// F#: `RetrievalAdmission.admitThenNormalizeAndTopK` — filters BEFORE min-max normalisation and `TopK`.
let admit_then_normalize_and_topk
  (target_scope: text)
  (top_k: int)
  (min_floor: opt (pair int int))
  (pool: list raw_candidate)
  : Tot (list norm_candidate) =
  if top_k <= 0 then []
  else
    let admitted = admit_pool target_scope pool in
    let sorted = sort_candidates admitted in
    let normalized = normalize_admitted_sorted target_scope sorted in
    let thresholded = filter_floor min_floor normalized in
    take_top_k top_k thresholded

(* ───────────────────────────────────────────────────────────────────
   Contrast model: vulnerable post-normalisation admission
   ─────────────────────────────────────────────────────────────────── *)

let rec raw_pool_has_admitted_id (target_scope: text) (cid: text) (ps: list raw_candidate)
  : Tot bool (decreases ps) =
  match ps with
  | [] -> false
  | p :: ps_rest ->
    if p.rc_id = cid && is_admitted_for target_scope p then true
    else raw_pool_has_admitted_id target_scope cid ps_rest

let rec keep_admitted_from_pool (target_scope: text) (pool: list raw_candidate) (ns: list norm_candidate)
  : Tot (list norm_candidate) (decreases ns) =
  match ns with
  | [] -> []
  | n :: rest ->
    if raw_pool_has_admitted_id target_scope n.nc_id pool then
      n :: keep_admitted_from_pool target_scope pool rest
    else
      keep_admitted_from_pool target_scope pool rest

let post_normalize_then_admit
  (target_scope: text)
  (top_k: int)
  (min_floor: opt (pair int int))
  (pool: list raw_candidate)
  : Tot (list norm_candidate) =
  if top_k <= 0 then []
  else
    let sorted_all = sort_candidates pool in
    let normed_all = normalize_admitted_sorted target_scope sorted_all in
    let thresholded_all = filter_floor min_floor normed_all in
    let top_all = take_top_k top_k thresholded_all in
    keep_admitted_from_pool target_scope pool top_all

(* ───────────────────────────────────────────────────────────────────
   Well-formedness predicates and proofs
   ─────────────────────────────────────────────────────────────────── *)

let valid_norm_candidate (target_scope: text) (nc: norm_candidate) : Tot bool =
  non_empty nc.nc_id &&
  (nc.nc_scope = target_scope) &&
  (nc.nc_norm_den > 0) &&
  (0 <= nc.nc_norm_num) &&
  (nc.nc_norm_num <= nc.nc_norm_den)

let rec all_valid_norm (target_scope: text) (cs: list norm_candidate) : Tot bool (decreases cs) =
  match cs with
  | [] -> true
  | c :: rest -> valid_norm_candidate target_scope c && all_valid_norm target_scope rest

let rec all_admitted_raw (target_scope: text) (cs: list raw_candidate) : Tot bool (decreases cs) =
  match cs with
  | [] -> true
  | c :: rest -> is_admitted_for target_scope c && all_admitted_raw target_scope rest

let rec admit_pool_all_admitted (target_scope: text) (pool: list raw_candidate)
  : Lemma (ensures all_admitted_raw target_scope (admit_pool target_scope pool) == true) (decreases pool) =
  match pool with
  | [] -> ()
  | _ :: rest -> admit_pool_all_admitted target_scope rest

let rec insert_preserves_admitted (target_scope: text) (c: raw_candidate) (sorted: list raw_candidate)
  : Lemma
      (requires is_admitted_for target_scope c == true /\ all_admitted_raw target_scope sorted == true)
      (ensures all_admitted_raw target_scope (insert_candidate c sorted) == true)
      (decreases sorted) =
  match sorted with
  | [] -> ()
  | head :: rest ->
    if ranks_before head c then insert_preserves_admitted target_scope c rest else ()

let rec sort_preserves_admitted (target_scope: text) (cs: list raw_candidate)
  : Lemma
      (requires all_admitted_raw target_scope cs == true)
      (ensures all_admitted_raw target_scope (sort_candidates cs) == true)
      (decreases cs) =
  match cs with
  | [] -> ()
  | c :: rest ->
    sort_preserves_admitted target_scope rest;
    insert_preserves_admitted target_scope c (sort_candidates rest)

let rec in_bounds_list (lo: int) (hi: int) (cs: list raw_candidate) : Tot bool (decreases cs) =
  match cs with
  | [] -> true
  | c :: rest -> (lo <= c.rc_raw_score) && (c.rc_raw_score <= hi) && in_bounds_list lo hi rest

let rec widen_bounds_list (lo1 hi1 lo2 hi2: int) (cs: list raw_candidate)
  : Lemma
      (requires lo2 <= lo1 /\ hi1 <= hi2 /\ in_bounds_list lo1 hi1 cs == true)
      (ensures in_bounds_list lo2 hi2 cs == true)
      (decreases cs) =
  match cs with
  | [] -> ()
  | _ :: rest -> widen_bounds_list lo1 hi1 lo2 hi2 rest

let rec min_acc_le (cur: int) (rem: list raw_candidate)
  : Lemma (ensures min_score_acc cur rem <= cur) (decreases rem) =
  match rem with
  | [] -> ()
  | c :: rest ->
    let next_min = if c.rc_raw_score < cur then c.rc_raw_score else cur in
    min_acc_le next_min rest

let rec max_acc_ge (cur: int) (rem: list raw_candidate)
  : Lemma (ensures cur <= max_score_acc cur rem) (decreases rem) =
  match rem with
  | [] -> ()
  | c :: rest ->
    let next_max = if c.rc_raw_score > cur then c.rc_raw_score else cur in
    max_acc_ge next_max rest

let rec min_max_encloses (cur_min: int) (cur_max: int) (rem: list raw_candidate)
  : Lemma
      (requires cur_min <= cur_max)
      (ensures
        min_score_acc cur_min rem <= cur_min /\
        cur_max <= max_score_acc cur_max rem /\
        in_bounds_list (min_score_acc cur_min rem) (max_score_acc cur_max rem) rem == true)
      (decreases rem) =
  min_acc_le cur_min rem;
  max_acc_ge cur_max rem;
  match rem with
  | [] -> ()
  | c :: rest ->
    let next_min = if c.rc_raw_score < cur_min then c.rc_raw_score else cur_min in
    let next_max = if c.rc_raw_score > cur_max then c.rc_raw_score else cur_max in
    min_max_encloses next_min next_max rest

let rec map_normalize_valid
  (min_s: int)
  (max_s: int)
  (target_scope: text)
  (cs: list raw_candidate)
  : Lemma
      (requires
        min_s <= max_s /\
        all_admitted_raw target_scope cs == true /\
        in_bounds_list min_s max_s cs == true)
      (ensures all_valid_norm target_scope (map_normalize min_s max_s target_scope cs) == true)
      (decreases cs) =
  match cs with
  | [] -> ()
  | _ :: rest -> map_normalize_valid min_s max_s target_scope rest

let rec filter_floor_valid (target_scope: text) (opt_floor: opt (pair int int)) (cs: list norm_candidate)
  : Lemma
      (requires all_valid_norm target_scope cs == true)
      (ensures all_valid_norm target_scope (filter_floor opt_floor cs) == true)
      (decreases cs) =
  match opt_floor with
  | ONone -> ()
  | OSome _ ->
    match cs with
    | [] -> ()
    | _ :: rest -> filter_floor_valid target_scope opt_floor rest

let rec take_top_k_valid_and_bounded (target_scope: text) (k: int) (cs: list norm_candidate)
  : Lemma
      (requires all_valid_norm target_scope cs == true)
      (ensures
        all_valid_norm target_scope (take_top_k k cs) == true /\
        len (take_top_k k cs) <= (if k <= 0 then 0 else k))
      (decreases cs) =
  if k <= 0 then ()
  else
    match cs with
    | [] -> ()
    | _ :: rest -> take_top_k_valid_and_bounded target_scope (k - 1) rest

/// Theorem 1: Every output candidate is admitted for `target_scope`, carries valid `[0, 1]` rational bounds, and respects `top_k`.
let admitted_only_and_bounded_topk
  (target_scope: text)
  (top_k: int)
  (min_floor: opt (pair int int))
  (pool: list raw_candidate)
  : Lemma
      (ensures
        all_valid_norm target_scope (admit_then_normalize_and_topk target_scope top_k min_floor pool) == true /\
        len (admit_then_normalize_and_topk target_scope top_k min_floor pool) <= (if top_k <= 0 then 0 else top_k)) =
  if top_k <= 0 then ()
  else (
    admit_pool_all_admitted target_scope pool;
    let admitted = admit_pool target_scope pool in
    sort_preserves_admitted target_scope admitted;
    let sorted = sort_candidates admitted in
    match sorted with
    | [] -> ()
    | first :: rest ->
      min_max_encloses first.rc_raw_score first.rc_raw_score rest;
      let min_s = min_score_acc first.rc_raw_score rest in
      let max_s = max_score_acc first.rc_raw_score rest in
      map_normalize_valid min_s max_s target_scope sorted;
      let normalized = normalize_admitted_sorted target_scope sorted in
      filter_floor_valid target_scope min_floor normalized;
      take_top_k_valid_and_bounded target_scope top_k (filter_floor min_floor normalized)
  )

/// Theorem 2: Score and TopK noninterference across any two pools sharing the same admitted slice.
let admission_score_noninterference
  (target_scope: text)
  (top_k: int)
  (min_floor: opt (pair int int))
  (pool1 pool2: list raw_candidate)
  : Lemma
      (requires admit_pool target_scope pool1 == admit_pool target_scope pool2)
      (ensures
        admit_then_normalize_and_topk target_scope top_k min_floor pool1 ==
        admit_then_normalize_and_topk target_scope top_k min_floor pool2) =
  ()

let rec admit_pool_append (target_scope: text) (xs ys: list raw_candidate)
  : Lemma
      (ensures admit_pool target_scope (append xs ys) == append (admit_pool target_scope xs) (admit_pool target_scope ys))
      (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: rest -> admit_pool_append target_scope rest ys

/// Corollary: inserting an inadmissible candidate at any position with any extreme score leaves all outputs invariant.
let insert_inadmissible_invariant
  (target_scope: text)
  (top_k: int)
  (min_floor: opt (pair int int))
  (prefix suffix: list raw_candidate)
  (inadmissible: raw_candidate)
  : Lemma
      (requires is_admitted_for target_scope inadmissible == false)
      (ensures
        admit_then_normalize_and_topk target_scope top_k min_floor (append prefix (inadmissible :: suffix)) ==
        admit_then_normalize_and_topk target_scope top_k min_floor (append prefix suffix)) =
  admit_pool_append target_scope prefix (inadmissible :: suffix);
  admit_pool_append target_scope prefix suffix;
  admission_score_noninterference
    target_scope
    top_k
    min_floor
    (append prefix (inadmissible :: suffix))
    (append prefix suffix)

#push-options "--fuel 4 --ifuel 2"
/// Theorem 3: Constructive proof that post-normalisation admission violates score noninterference under an inadmissible outlier.
let post_normalisation_side_channel_witness (_: unit)
  : Lemma
      (ensures
        (let scope = [115; 49] in
         let c_low = { rc_id = [97]; rc_raw_score = 10; rc_verdict = PVAdmitted [97] scope } in
         let c_mid = { rc_id = [98]; rc_raw_score = 20; rc_verdict = PVAdmitted [98] scope } in
         let c_secret_outlier = { rc_id = [122]; rc_raw_score = 110; rc_verdict = PVRefused [110; 111] } in
         let floor_half = OSome (Pair 1 2) in
         let clean_pool = [c_mid; c_low] in
         let poisoned_pool = [c_secret_outlier; c_mid; c_low] in
         admit_pool scope clean_pool == admit_pool scope poisoned_pool /\
         admit_then_normalize_and_topk scope 2 floor_half clean_pool ==
           admit_then_normalize_and_topk scope 2 floor_half poisoned_pool /\
         len (post_normalize_then_admit scope 2 floor_half clean_pool) == 1 /\
         len (post_normalize_then_admit scope 2 floor_half poisoned_pool) == 0 /\
         post_normalize_then_admit scope 2 floor_half clean_pool <>
           post_normalize_then_admit scope 2 floor_half poisoned_pool)) =
  ()
#pop-options
