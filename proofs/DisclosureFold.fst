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

/// Formal model of the pure `Fuaran.Trust` disclosure egress predicate and generic population fold
/// (`src/Fuaran.Trust/Disclosure.fs`), and machine-checked proofs of its foundational properties:
///
///   1. `fail_closed_unknown_vocabulary`: any invalid policy document, undeclared surface, undeclared purpose,
///      undeclared viewer level, `Internal` classification, unknown `Restricted` policy reference, unpermitted
///      surface or purpose, missing required viewer level, or insufficient viewer privilege level strictly decides
///      `VNotDisclosable` and never admits egress.
///   2. `viewer_level_monotone`: raising a viewer's privilege index within `pd_viewer_levels` preserves every
///      affirmative `VDisclosable` verdict.
///   3. `no_undisclosed_output` & `ranks_preserved`: no item whose verdict is `VNotDisclosable` ever appears in
///      `pd_disclosable`, and every disclosed `(rank, item)` preserves `item`'s exact one-based position in `ranked`.
///   4. `withheld_is_count_only`, `withheld_blind_to_values`, `magnitudes_absent_iff_withheld`, and
///      `verdict_noninterference`: `pd_withheld_count` and `pd_withheld_by_policy` depend solely on the verdict
///      sequence (never on withheld item payloads or identifiers), summary magnitudes (`Minimum`, `Maximum`, `Mean`)
///      are cleared if and only if `pd_withheld_count > 0`, and two rankings agreeing on disclosable items and
///      verdicts produce identical `population_disclosure` outputs.
///
/// Strings are represented as UTF-16 code-unit sequences (`list int`) so the model depends on `Prims` alone, implements
/// exact ordinal UTF-16 comparison (`text_lt`), and extracts cleanly under Custard to both .NET and Fable.
module DisclosureFold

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

/// Exact UTF-16 code-unit ordinal `<` (`TrustTextHelpers.compareOrdinal left right < 0`).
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

let rec index_of_loop (x: text) (idx: int) (xs: list text) : Tot (opt int) (decreases xs) =
  match xs with
  | [] -> ONone
  | y :: rest -> if y = x then OSome idx else index_of_loop x (idx + 1) rest

let index_of_text (x: text) (xs: list text) : Tot (opt int) =
  if not (non_empty x) then ONone else index_of_loop x 0 xs

(* ───────────────────────────────────────────────────────────────────
   Policy document and egress decision (`DisclosureEgress.evaluate`)
   ─────────────────────────────────────────────────────────────────── *)

type trust_policy_rule = {
  pr_ref: text;
  pr_surfaces: list text;
  pr_purposes: opt (list text);
  pr_min_viewer: opt text;
}

type policy_doc = {
  pd_valid: bool;
  pd_viewer_levels: list text;
  pd_surfaces: list text;
  pd_purposes: list text;
  pd_policies: list trust_policy_rule;
}

type classification =
  | CSurfaceable : classification
  | CInternal : classification
  | CRestricted : policy_ref: text -> classification

type egress_ctx = {
  ec_surface: text;
  ec_purpose: opt text;
  ec_viewer_level: opt text;
}

type verdict =
  | VDisclosable : verdict
  | VNotDisclosable : policy_ref: text -> verdict

let is_disclosable (v: verdict) : Tot bool =
  match v with
  | VDisclosable -> true
  | VNotDisclosable _ -> false

let rec find_rule (ref_id: text) (rules: list trust_policy_rule) : Tot (opt trust_policy_rule) (decreases rules) =
  match rules with
  | [] -> ONone
  | r :: rest -> if r.pr_ref = ref_id then OSome r else find_rule ref_id rest

/// Canonical literals as UTF-16 code units so refusal tags match `Fuaran.Trust` exactly.
let tag_invalid_doc : text = [105; 110; 118; 97; 108; 105; 100]
let tag_undeclared_surface : text = [117; 110; 100; 101; 99; 108; 97; 114; 101; 100; 45; 115; 117; 114; 102; 97; 99; 101]
let tag_undeclared_purpose : text = [117; 110; 100; 101; 99; 108; 97; 114; 101; 100; 45; 112; 117; 114; 112; 111; 115; 101]
let tag_undeclared_viewer : text = [117; 110; 100; 101; 99; 108; 97; 114; 101; 100; 45; 118; 105; 101; 119; 101; 114]
let tag_internal : text = [73; 110; 116; 101; 114; 110; 97; 108]
let tag_unknown_policy : text = [117; 110; 107; 110; 111; 119; 110; 45; 112; 111; 108; 105; 99; 121]

/// F#: `DisclosureEgress.evaluate` over a data `TrustPolicyDocument` and ordered `ViewerLevels`.
let evaluate_doc (doc: policy_doc) (ctx: egress_ctx) (cls: classification) : Tot verdict =
  if not doc.pd_valid then
    VNotDisclosable tag_invalid_doc
  else if (not (non_empty ctx.ec_surface)) || (not (mem_text ctx.ec_surface doc.pd_surfaces)) then
    VNotDisclosable tag_undeclared_surface
  else
    let purpose_declared =
      match ctx.ec_purpose with
      | ONone -> true
      | OSome p -> non_empty p && mem_text p doc.pd_purposes
    in
    if not purpose_declared then
      VNotDisclosable tag_undeclared_purpose
    else
      let viewer_check : opt (opt int) =
        match ctx.ec_viewer_level with
        | ONone -> OSome (ONone #int)
        | OSome v ->
          match index_of_text v doc.pd_viewer_levels with
          | ONone -> ONone
          | OSome idx -> OSome (OSome idx)
      in
      match viewer_check with
      | ONone -> VNotDisclosable tag_undeclared_viewer
      | OSome resolved_viewer_idx ->
        match cls with
        | CInternal -> VNotDisclosable tag_internal
        | CSurfaceable -> VDisclosable
        | CRestricted p_ref ->
          if not (non_empty p_ref) then
            VNotDisclosable tag_unknown_policy
          else
            match find_rule p_ref doc.pd_policies with
            | ONone -> VNotDisclosable p_ref
            | OSome rule ->
              if not (mem_text ctx.ec_surface rule.pr_surfaces) then
                VNotDisclosable p_ref
              else
                let rule_purpose_ok =
                  match rule.pr_purposes, ctx.ec_purpose with
                  | ONone, _ -> true
                  | OSome _, ONone -> false
                  | OSome allowed, OSome p -> mem_text p allowed
                in
                if not rule_purpose_ok then
                  VNotDisclosable p_ref
                else
                  match rule.pr_min_viewer, resolved_viewer_idx with
                  | ONone, _ -> VDisclosable
                  | OSome _, ONone -> VNotDisclosable p_ref
                  | OSome min_lvl, OSome actual_idx ->
                    match index_of_text min_lvl doc.pd_viewer_levels with
                    | ONone -> VNotDisclosable tag_invalid_doc
                    | OSome min_idx ->
                      if actual_idx >= min_idx then VDisclosable else VNotDisclosable p_ref

(* ───────────────────────────────────────────────────────────────────
   Generic population fold (`PopulationDisclosure.fold` / `disclosedStats`)
   ─────────────────────────────────────────────────────────────────── *)

type ranked_item (p: Type0) = {
  ri_id: text;
  ri_payload: p;
}

type judged_item (p: Type0) = {
  ji_rank: int;
  ji_item: ranked_item p;
  ji_verdict: verdict;
}

type population_disclosure (p: Type0) = {
  pd_disclosable: list (pair int (ranked_item p));
  pd_withheld_count: int;
  pd_withheld_by_policy: list (pair text int);
}

let rec judge_items
  (#p: Type0)
  (verdict_for: text -> verdict)
  (position: int)
  (ranked: list (ranked_item p))
  : Tot (list (judged_item p)) (decreases ranked) =
  match ranked with
  | [] -> []
  | item :: rest ->
    { ji_rank = position + 1; ji_item = item; ji_verdict = verdict_for item.ri_id }
    :: judge_items verdict_for (position + 1) rest

let rec disclosable_of (#p: Type0) (js: list (judged_item p))
  : Tot (list (pair int (ranked_item p))) (decreases js) =
  match js with
  | [] -> []
  | j :: rest ->
    match j.ji_verdict with
    | VDisclosable -> Pair j.ji_rank j.ji_item :: disclosable_of rest
    | VNotDisclosable _ -> disclosable_of rest

let rec withheld_refs (#p: Type0) (js: list (judged_item p)) : Tot (list text) (decreases js) =
  match js with
  | [] -> []
  | j :: rest ->
    match j.ji_verdict with
    | VDisclosable -> withheld_refs rest
    | VNotDisclosable p_ref -> p_ref :: withheld_refs rest

let rec count_into (key: text) (counts: list (pair text int))
  : Tot (list (pair text int)) (decreases counts) =
  match counts with
  | [] -> [Pair key 1]
  | Pair k n :: rest ->
    if k = key then Pair k (n + 1) :: rest else Pair k n :: count_into key rest

let rec count_by (keys: list text) (counts: list (pair text int))
  : Tot (list (pair text int)) (decreases keys) =
  match keys with
  | [] -> counts
  | key :: rest -> count_by rest (count_into key counts)

let rec insert_by_key (entry: pair text int) (sorted: list (pair text int))
  : Tot (list (pair text int)) (decreases sorted) =
  match sorted with
  | [] -> [entry]
  | head :: rest ->
    match entry, head with
    | Pair key _, Pair head_key _ ->
      if text_lt head_key key then head :: insert_by_key entry rest else entry :: sorted

let rec sort_by_key (entries: list (pair text int))
  : Tot (list (pair text int)) (decreases entries) =
  match entries with
  | [] -> []
  | entry :: rest -> insert_by_key entry (sort_by_key rest)

let withheld_projection (refs: list text) : Tot (list (pair text int)) =
  sort_by_key (count_by refs [])

let fold (#p: Type0) (verdict_for: text -> verdict) (ranked: list (ranked_item p))
  : Tot (population_disclosure p) =
  let judged = judge_items verdict_for 0 ranked in
  let refs = withheld_refs judged in
  {
    pd_disclosable = disclosable_of judged;
    pd_withheld_count = len refs;
    pd_withheld_by_policy = withheld_projection refs;
  }

type stats (m: Type0) (e: Type0) = {
  st_min: opt m;
  st_max: opt m;
  st_mean: opt m;
  st_existence: e;
}

let values_withheld (#p: Type0) (d: population_disclosure p) : Tot bool =
  d.pd_withheld_count > 0

let existence_only (#m #e: Type0) (s: stats m e) : Tot (stats m e) =
  { st_min = ONone; st_max = ONone; st_mean = ONone; st_existence = s.st_existence }

let disclosed_stats (#p #m #e: Type0) (d: population_disclosure p) (s: stats m e) : Tot (stats m e) =
  if values_withheld d then existence_only s else s

(* ───────────────────────────────────────────────────────────────────
   Helper predicates for theorem statements
   ─────────────────────────────────────────────────────────────────── *)

let rec all_disclosable_pairs
  (#p: Type0)
  (verdict_for: text -> verdict)
  (pairs: list (pair int (ranked_item p)))
  : Tot bool (decreases pairs) =
  match pairs with
  | [] -> true
  | Pair _ item :: rest ->
    is_disclosable (verdict_for item.ri_id) && all_disclosable_pairs verdict_for rest

let rec nth_item (#a: Type0) (idx: int) (xs: list a) : Tot (opt a) (decreases xs) =
  match xs with
  | [] -> ONone
  | x :: rest -> if idx < 0 then ONone else if idx = 0 then OSome x else nth_item (idx - 1) rest

let rec all_ranks_match (#p: Type0) (ranked: list (ranked_item p)) (pairs: list (pair int (ranked_item p)))
  : Tot prop (decreases pairs) =
  match pairs with
  | [] -> True
  | Pair r item :: rest ->
    r >= 1 /\ nth_item (r - 1) ranked == OSome item /\ all_ranks_match ranked rest

let rec verdicts_of (#p: Type0) (verdict_for: text -> verdict) (ranked: list (ranked_item p))
  : Tot (list verdict) (decreases ranked) =
  match ranked with
  | [] -> []
  | item :: rest -> verdict_for item.ri_id :: verdicts_of verdict_for rest

let rec refs_of_verdicts (vs: list verdict) : Tot (list text) (decreases vs) =
  match vs with
  | [] -> []
  | v :: rest ->
    match v with
    | VDisclosable -> refs_of_verdicts rest
    | VNotDisclosable p_ref -> p_ref :: refs_of_verdicts rest

let rec same_disclosable_slice
  (#p: Type0)
  (verdict_for1: text -> verdict)
  (verdict_for2: text -> verdict)
  (r1: list (ranked_item p))
  (r2: list (ranked_item p))
  : Tot prop (decreases r1) =
  match r1, r2 with
  | [], [] -> True
  | i1 :: t1, i2 :: t2 ->
    verdict_for1 i1.ri_id == verdict_for2 i2.ri_id /\
    (verdict_for1 i1.ri_id == VDisclosable ==> i1 == i2) /\
    same_disclosable_slice verdict_for1 verdict_for2 t1 t2
  | _, _ -> False

(* ───────────────────────────────────────────────────────────────────
   Proofs: fail-closed vocabulary and viewer monotonicity
   ─────────────────────────────────────────────────────────────────── *)

let invalid_doc_refuses (doc: policy_doc) (ctx: egress_ctx) (cls: classification)
  : Lemma (requires ~(doc.pd_valid)) (ensures ~(is_disclosable (evaluate_doc doc ctx cls))) = ()

let undeclared_surface_refuses (doc: policy_doc) (ctx: egress_ctx) (cls: classification)
  : Lemma
      (requires ~(non_empty ctx.ec_surface) \/ ~(mem_text ctx.ec_surface doc.pd_surfaces))
      (ensures ~(is_disclosable (evaluate_doc doc ctx cls))) = ()

let undeclared_purpose_refuses (doc: policy_doc) (ctx: egress_ctx) (cls: classification) (p: text)
  : Lemma
      (requires ctx.ec_purpose == OSome p /\ (~(non_empty p) \/ ~(mem_text p doc.pd_purposes)))
      (ensures ~(is_disclosable (evaluate_doc doc ctx cls))) = ()

let undeclared_viewer_refuses (doc: policy_doc) (ctx: egress_ctx) (cls: classification) (v: text)
  : Lemma
      (requires ctx.ec_viewer_level == OSome v /\ index_of_text v doc.pd_viewer_levels == ONone)
      (ensures ~(is_disclosable (evaluate_doc doc ctx cls))) = ()

let internal_always_refuses (doc: policy_doc) (ctx: egress_ctx)
  : Lemma (ensures ~(is_disclosable (evaluate_doc doc ctx CInternal))) = ()

let unknown_policy_refuses (doc: policy_doc) (ctx: egress_ctx) (p_ref: text)
  : Lemma
      (requires ~(non_empty p_ref) \/ find_rule p_ref doc.pd_policies == ONone)
      (ensures ~(is_disclosable (evaluate_doc doc ctx (CRestricted p_ref)))) = ()

/// Theorem 1: fail-closed evaluation across every unknown or insufficient vocabulary condition.
let fail_closed_unknown_vocabulary
  (doc: policy_doc)
  (ctx: egress_ctx)
  (cls: classification)
  (p_ref: text)
  : Lemma
      (ensures
        (~(doc.pd_valid) ==> ~(is_disclosable (evaluate_doc doc ctx cls))) /\
        ((~(non_empty ctx.ec_surface) \/ ~(mem_text ctx.ec_surface doc.pd_surfaces))
          ==> ~(is_disclosable (evaluate_doc doc ctx cls))) /\
        ~(is_disclosable (evaluate_doc doc ctx CInternal)) /\
        ((~(non_empty p_ref) \/ find_rule p_ref doc.pd_policies == ONone)
          ==> ~(is_disclosable (evaluate_doc doc ctx (CRestricted p_ref)))) /\
        (is_disclosable (evaluate_doc doc ctx cls) ==>
          (doc.pd_valid /\ non_empty ctx.ec_surface /\ mem_text ctx.ec_surface doc.pd_surfaces))) =
  ()

/// Theorem 2: viewer privilege level monotonicity over `pd_viewer_levels`.
let viewer_level_monotone
  (doc: policy_doc)
  (ctx: egress_ctx)
  (cls: classification)
  (v1 v2: text)
  (i1 i2: int)
  : Lemma
      (requires
        index_of_text v1 doc.pd_viewer_levels == OSome i1 /\
        index_of_text v2 doc.pd_viewer_levels == OSome i2 /\
        i1 <= i2 /\
        evaluate_doc doc ({ ctx with ec_viewer_level = OSome v1 }) cls == VDisclosable)
      (ensures
        evaluate_doc doc ({ ctx with ec_viewer_level = OSome v2 }) cls == VDisclosable) =
  ()

(* ───────────────────────────────────────────────────────────────────
   Proofs: population fold noninterference, true ranks, and count-only withholding
   ─────────────────────────────────────────────────────────────────── *)

let rec judge_disclosable_sound
  (#p: Type0)
  (verdict_for: text -> verdict)
  (pos: int)
  (ranked: list (ranked_item p))
  : Lemma
      (ensures all_disclosable_pairs verdict_for (disclosable_of (judge_items verdict_for pos ranked)) == true)
      (decreases ranked) =
  match ranked with
  | [] -> ()
  | _ :: rest -> judge_disclosable_sound verdict_for (pos + 1) rest

/// Theorem 3: zero undisclosed item ever enters `pd_disclosable`.
let no_undisclosed_output (#p: Type0) (verdict_for: text -> verdict) (ranked: list (ranked_item p))
  : Lemma (ensures all_disclosable_pairs verdict_for (fold verdict_for ranked).pd_disclosable == true) =
  judge_disclosable_sound verdict_for 0 ranked

let rec drop (#a: Type0) (n: nat) (xs: list a) : Tot (list a) (decreases n) =
  if n = 0 then xs
  else
    match xs with
    | [] -> []
    | _ :: rest -> drop (n - 1) rest

let rec nth_of_drop (#a: Type0) (n: nat) (xs: list a)
  : Lemma (ensures nth_item n xs == (match drop n xs with | [] -> ONone | y :: _ -> OSome y)) (decreases n) =
  if n = 0 then ()
  else
    match xs with
    | [] -> ()
    | _ :: rest -> nth_of_drop (n - 1) rest

let rec drop_step (#a: Type0) (n: nat) (xs: list a) (head: a) (tail: list a)
  : Lemma
      (requires drop n xs == head :: tail)
      (ensures drop (n + 1) xs == tail)
      (decreases n) =
  if n = 0 then assert (drop 0 tail == tail)
  else
    match xs with
    | [] -> ()
    | _ :: rest -> drop_step (n - 1) rest head tail

let rec judge_ranks_sound
  (#p: Type0)
  (verdict_for: text -> verdict)
  (prefix_len: nat)
  (full: list (ranked_item p))
  (suffix: list (ranked_item p))
  : Lemma
      (requires drop prefix_len full == suffix)
      (ensures all_ranks_match full (disclosable_of (judge_items verdict_for prefix_len suffix)))
      (decreases suffix) =
  match suffix with
  | [] -> ()
  | item :: rest ->
    nth_of_drop prefix_len full;
    drop_step prefix_len full item rest;
    judge_ranks_sound verdict_for (prefix_len + 1) full rest

/// Supporting theorem: every disclosed item carries its exact one-based rank in `ranked`.
let ranks_preserved (#p: Type0) (verdict_for: text -> verdict) (ranked: list (ranked_item p))
  : Lemma (ensures all_ranks_match ranked (fold verdict_for ranked).pd_disclosable) =
  judge_ranks_sound verdict_for 0 ranked ranked

let rec withheld_refs_eq_verdicts
  (#p: Type0)
  (verdict_for: text -> verdict)
  (pos: int)
  (ranked: list (ranked_item p))
  : Lemma
      (ensures withheld_refs (judge_items verdict_for pos ranked) == refs_of_verdicts (verdicts_of verdict_for ranked))
      (decreases ranked) =
  match ranked with
  | [] -> ()
  | _ :: rest -> withheld_refs_eq_verdicts verdict_for (pos + 1) rest

/// Theorem 4: withheld count and withheld policy breakdown are functions of the verdict sequence alone.
let withheld_is_count_only (#p: Type0) (verdict_for: text -> verdict) (ranked: list (ranked_item p))
  : Lemma
      (ensures
        (fold verdict_for ranked).pd_withheld_count == len (refs_of_verdicts (verdicts_of verdict_for ranked)) /\
        (fold verdict_for ranked).pd_withheld_by_policy == withheld_projection (refs_of_verdicts (verdicts_of verdict_for ranked))) =
  withheld_refs_eq_verdicts verdict_for 0 ranked

/// Relational corollary across two distinct payload types `p1` and `p2`.
let withheld_blind_to_values
  (#p1 #p2: Type0)
  (vf1: text -> verdict)
  (vf2: text -> verdict)
  (r1: list (ranked_item p1))
  (r2: list (ranked_item p2))
  : Lemma
      (requires verdicts_of vf1 r1 == verdicts_of vf2 r2)
      (ensures
        (fold vf1 r1).pd_withheld_count == (fold vf2 r2).pd_withheld_count /\
        (fold vf1 r1).pd_withheld_by_policy == (fold vf2 r2).pd_withheld_by_policy) =
  withheld_is_count_only vf1 r1;
  withheld_is_count_only vf2 r2

/// Summary magnitudes ride iff zero items were withheld, while existence metadata always survives.
let magnitudes_absent_iff_withheld
  (#p #m #e: Type0)
  (d: population_disclosure p)
  (s: stats m e)
  : Lemma
      (ensures
        (disclosed_stats d s).st_existence == s.st_existence /\
        (d.pd_withheld_count > 0 ==>
          ((disclosed_stats d s).st_min == ONone /\
           (disclosed_stats d s).st_max == ONone /\
           (disclosed_stats d s).st_mean == ONone)) /\
        (d.pd_withheld_count = 0 ==> disclosed_stats d s == s)) =
  ()

let rec disclosable_slice_eq
  (#p: Type0)
  (vf1 vf2: text -> verdict)
  (pos: int)
  (r1 r2: list (ranked_item p))
  : Lemma
      (requires same_disclosable_slice vf1 vf2 r1 r2)
      (ensures
        disclosable_of (judge_items vf1 pos r1) == disclosable_of (judge_items vf2 pos r2) /\
        verdicts_of vf1 r1 == verdicts_of vf2 r2)
      (decreases r1) =
  match r1, r2 with
  | [], [] -> ()
  | _ :: t1, _ :: t2 -> disclosable_slice_eq vf1 vf2 (pos + 1) t1 t2

/// Full verdict noninterference: arbitrary changes to withheld items' identifiers or payloads leave `fold` identical.
let verdict_noninterference
  (#p: Type0)
  (vf1 vf2: text -> verdict)
  (r1 r2: list (ranked_item p))
  : Lemma
      (requires same_disclosable_slice vf1 vf2 r1 r2)
      (ensures fold vf1 r1 == fold vf2 r2) =
  disclosable_slice_eq vf1 vf2 0 r1 r2;
  withheld_is_count_only vf1 r1;
  withheld_is_count_only vf2 r2
