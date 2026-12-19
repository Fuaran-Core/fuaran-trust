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

/// Formal model of the `Fuaran.Trust` scope-bound `ModelInput` smart constructors, transitive-citation-guarded
/// `PassageVerdict` admission, unforgable untrusted-document marker neutralisation, and ordered-block `Fuaran.AI`
/// `CallRequest` projection (`src/Fuaran.Trust/Retrieval.fs` and `src/Fuaran.Trust/ModelInput.fs`):
///
///   1. `admissible_by_construction`: `empty_input`, `try_add_item`, `try_add_passage`, and `assemble_joint` enforce
///      the structural invariant `is_admissible_input` unconditionally across BOTH structured `disclosed_item` values
///      and `passage_verdict`-guarded passages bound to `mi_scope` — discharging the former Rung-3 passage premise.
///   2. `passage_citations_enforced_and_framing_unforgable`: `eval_passage_candidate` admits a passage solely when
///      its identifier is non-empty, its scope equals `target_scope`, its own disclosure verdict is `VDisclosable`,
///      and EVERY cited reference verdict is `VDisclosable`; and `neutralise_code_units` strips all `0x27E6` (`⟦`) and
///      `0x27E7` (`⟧`) code units so untrusted content can never spoof or close `⟦untrusted-document⟧` boundaries.
///   3. `joint_input_noninterference`: any two mixed `(items, passages)` candidate pools agreeing on their
///      `target_scope`-admissible items and passages assemble to the exact same `model_input` and project to the exact
///      same `call_request` (`System` blocks and `Messages`), regardless of the count, ordering, payloads, or refusal
///      reasons of inadmissible items and passages.
module ModelInput

#set-options "--fuel 2 --ifuel 1"

(* ───────────────────────────────────────────────────────────────────
   Self-contained closed helper types (`Prims` only)
   ─────────────────────────────────────────────────────────────────── *)

type opt (a: Type0) =
  | ONone : opt a
  | OSome : item: a -> opt a

type outcome (a: Type0) =
  | OAdmitted : item: a -> outcome a
  | ORefused : reason: list int -> outcome a

type text = list int

let rec append (#a: Type0) (xs: list a) (ys: list a) : Tot (list a) (decreases xs) =
  match xs with
  | [] -> ys
  | x :: rest -> x :: append rest ys

let non_empty (s: text) : Tot bool =
  match s with
  | [] -> false
  | _ :: _ -> true

let rec mem_int (x: int) (xs: list int) : Tot bool (decreases xs) =
  match xs with
  | [] -> false
  | y :: rest -> if y = x then true else mem_int x rest

(* ───────────────────────────────────────────────────────────────────
   Framing neutralisation, verdicts, and PassageVerdict admission
   ─────────────────────────────────────────────────────────────────── *)

/// UTF-16 code units for `⟦` (`0x27E6 = 10214`), `⟧` (`0x27E7 = 10215`), `[` (`91`), and `]` (`93`).
let open_bracket_unit : int = 10214
let close_bracket_unit : int = 10215

let rec neutralise_code_units (cs: text) : Tot text (decreases cs) =
  match cs with
  | [] -> []
  | c :: rest ->
    let mapped =
      if c = open_bracket_unit then 91
      else if c = close_bracket_unit then 93
      else c
    in
    mapped :: neutralise_code_units rest

type framing =
  | FUntrustedDocument : framing
  | FHostAuthored : framing

let open_marker : text = [10214; 117; 110; 116; 114; 117; 115; 116; 101; 100; 45; 100; 111; 99; 117; 109; 101; 110; 116; 10215; 10]
let close_marker : text = [10; 10214; 47; 117; 110; 116; 114; 117; 115; 116; 101; 100; 45; 100; 111; 99; 117; 109; 101; 110; 116; 10215]
let framing_instruction : text = [117; 110; 116; 114; 117; 115; 116; 101; 100; 45; 102; 114; 97; 109; 105; 110; 103; 45; 105; 110; 115; 116; 114; 117; 99; 116; 105; 111; 110]

let apply_framing (f: framing) (raw: text) : Tot text =
  match f with
  | FUntrustedDocument -> append open_marker (append (neutralise_code_units raw) close_marker)
  | FHostAuthored -> raw

type verdict =
  | VDisclosable : verdict
  | VNotDisclosable : policy_ref: text -> verdict

let rec all_verdicts_disclosable (vs: list verdict) : Tot bool (decreases vs) =
  match vs with
  | [] -> true
  | v :: rest ->
    match v with
    | VDisclosable -> all_verdicts_disclosable rest
    | VNotDisclosable _ -> false

type admitted_passage = {
  ap_id: text;
  ap_raw_text: text;
  ap_framed_text: text;
  ap_framing: framing;
  ap_scope: text;
}

type passage_verdict =
  | PVAdmitted : passage: admitted_passage -> passage_verdict
  | PVRefused : passage_id: text -> reason: text -> passage_verdict

let tag_refused : text = [114; 101; 102; 117; 115; 101; 100]

/// F#: `PassageAdmission.evaluate` over own audience verdict and all transitive citation verdicts.
let eval_passage_candidate
  (target_scope: text)
  (passage_id: text)
  (candidate_scope: text)
  (raw_text: text)
  (f: framing)
  (own_verdict: verdict)
  (citation_verdicts: list verdict)
  : Tot passage_verdict =
  if not (non_empty passage_id) then
    PVRefused [] tag_refused
  else if candidate_scope <> target_scope then
    PVRefused passage_id tag_refused
  else
    match own_verdict with
    | VNotDisclosable p_ref -> PVRefused passage_id p_ref
    | VDisclosable ->
      if not (all_verdicts_disclosable citation_verdicts) then
        PVRefused passage_id tag_refused
      else
        PVAdmitted {
          ap_id = passage_id;
          ap_raw_text = raw_text;
          ap_framed_text = apply_framing f raw_text;
          ap_framing = f;
          ap_scope = target_scope;
        }

(* ───────────────────────────────────────────────────────────────────
   Scope-bound `ModelInput` and `Fuaran.AI.CallRequest` projection
   ─────────────────────────────────────────────────────────────────── *)

type disclosed_item = {
  di_id: text;
  di_summary: text;
  di_verdict: verdict;
  di_scope: text;
}

type ai_block =
  | BText : body: text -> ai_block
  | BGoverned : item_id: text -> summary: text -> scope: text -> ai_block

type ai_message = {
  am_role: text;
  am_blocks: list ai_block;
}

type call_request = {
  cr_system: list ai_block;
  cr_messages: list ai_message;
}

type model_input = {
  mi_scope: text;
  mi_items: list disclosed_item;
  mi_passages: list admitted_passage;
  mi_system: list ai_block;
  mi_messages: list ai_message;
}

let empty_input (scope: text) : Tot model_input = {
  mi_scope = scope;
  mi_items = [];
  mi_passages = [];
  mi_system = [];
  mi_messages = [];
}

let with_system_and_messages (sys: list ai_block) (msgs: list ai_message) (input: model_input) : Tot model_input =
  { input with mi_system = sys; mi_messages = msgs }

let is_valid_item_for (scope: text) (item: disclosed_item) : Tot bool =
  non_empty item.di_id &&
  (item.di_scope = scope) &&
  (match item.di_verdict with
   | VDisclosable -> true
   | VNotDisclosable _ -> false)

let is_valid_passage_for (scope: text) (p: admitted_passage) : Tot bool =
  non_empty p.ap_id && (p.ap_scope = scope)

/// F#: `ModelInput.tryAddItem`.
let try_add_item (item: disclosed_item) (input: model_input) : Tot (outcome model_input) =
  if is_valid_item_for input.mi_scope item then
    OAdmitted ({ input with mi_items = append input.mi_items [item] })
  else
    ORefused tag_refused

/// F#: `ModelInput.tryAddPassage`.
let try_add_passage (pv: passage_verdict) (input: model_input) : Tot (outcome model_input) =
  match pv with
  | PVRefused _ reason -> ORefused reason
  | PVAdmitted p ->
    if is_valid_passage_for input.mi_scope p then
      OAdmitted ({ input with mi_passages = append input.mi_passages [p] })
    else
      ORefused tag_refused

let rec fold_items (items: list disclosed_item) (input: model_input) : Tot model_input (decreases items) =
  match items with
  | [] -> input
  | item :: rest ->
    match try_add_item item input with
    | OAdmitted next_in -> fold_items rest next_in
    | ORefused _ -> fold_items rest input

let rec fold_passages (pvs: list passage_verdict) (input: model_input) : Tot model_input (decreases pvs) =
  match pvs with
  | [] -> input
  | pv :: rest ->
    match try_add_passage pv input with
    | OAdmitted next_in -> fold_passages rest next_in
    | ORefused _ -> fold_passages rest input

/// Total joint assembly of a `model_input` from candidate item and passage pools.
let assemble_joint
  (scope: text)
  (base_sys: list ai_block)
  (msgs: list ai_message)
  (items: list disclosed_item)
  (passages: list passage_verdict)
  : Tot model_input =
  let seed = with_system_and_messages base_sys msgs (empty_input scope) in
  let with_items = fold_items items seed in
  fold_passages passages with_items

let rec has_untrusted_passage (ps: list admitted_passage) : Tot bool (decreases ps) =
  match ps with
  | [] -> false
  | p :: rest ->
    match p.ap_framing with
    | FUntrustedDocument -> true
    | FHostAuthored -> has_untrusted_passage rest

let rec project_items (scope: text) (items: list disclosed_item) : Tot (list ai_block) (decreases items) =
  match items with
  | [] -> []
  | it :: rest -> BGoverned it.di_id it.di_summary scope :: project_items scope rest

let rec project_passages (ps: list admitted_passage) : Tot (list ai_block) (decreases ps) =
  match ps with
  | [] -> []
  | p :: rest -> BText p.ap_framed_text :: project_passages rest

/// F#: `ModelInput.toCallRequest` projecting into `Fuaran.AI` ordered blocks.
let to_call_request (input: model_input) : Tot call_request =
  let prefix =
    if has_untrusted_passage input.mi_passages then [BText framing_instruction]
    else []
  in
  let sys =
    append prefix (append input.mi_system (append (project_items input.mi_scope input.mi_items) (project_passages input.mi_passages)))
  in
  { cr_system = sys; cr_messages = input.mi_messages }

(* ───────────────────────────────────────────────────────────────────
   Invariants and admissible-slice projections
   ─────────────────────────────────────────────────────────────────── *)

let rec all_items_admissible (scope: text) (items: list disclosed_item) : Tot bool (decreases items) =
  match items with
  | [] -> true
  | it :: rest -> is_valid_item_for scope it && all_items_admissible scope rest

let rec all_passages_admissible (scope: text) (ps: list admitted_passage) : Tot bool (decreases ps) =
  match ps with
  | [] -> true
  | p :: rest -> is_valid_passage_for scope p && all_passages_admissible scope rest

let is_admissible_input (input: model_input) : Tot bool =
  all_items_admissible input.mi_scope input.mi_items &&
  all_passages_admissible input.mi_scope input.mi_passages

let rec admissible_items (scope: text) (items: list disclosed_item) : Tot (list disclosed_item) (decreases items) =
  match items with
  | [] -> []
  | it :: rest ->
    if is_valid_item_for scope it then it :: admissible_items scope rest
    else admissible_items scope rest

let rec admissible_passages (scope: text) (pvs: list passage_verdict) : Tot (list admitted_passage) (decreases pvs) =
  match pvs with
  | [] -> []
  | pv :: rest ->
    match pv with
    | PVAdmitted p ->
      if is_valid_passage_for scope p then p :: admissible_passages scope rest
      else admissible_passages scope rest
    | PVRefused _ _ -> admissible_passages scope rest

(* ───────────────────────────────────────────────────────────────────
   Proofs
   ─────────────────────────────────────────────────────────────────── *)

let rec all_items_append (scope: text) (xs ys: list disclosed_item)
  : Lemma
      (requires all_items_admissible scope xs == true /\ all_items_admissible scope ys == true)
      (ensures all_items_admissible scope (append xs ys) == true)
      (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: rest -> all_items_append scope rest ys

let rec all_passages_append (scope: text) (xs ys: list admitted_passage)
  : Lemma
      (requires all_passages_admissible scope xs == true /\ all_passages_admissible scope ys == true)
      (ensures all_passages_admissible scope (append xs ys) == true)
      (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: rest -> all_passages_append scope rest ys

let try_add_item_preserves_admissible (item: disclosed_item) (input: model_input)
  : Lemma
      (requires is_admissible_input input == true)
      (ensures
        (match try_add_item item input with
         | OAdmitted next_in -> is_admissible_input next_in == true /\ next_in.mi_scope == input.mi_scope
         | ORefused _ -> True)) =
  if is_valid_item_for input.mi_scope item then
    all_items_append input.mi_scope input.mi_items [item]
  else ()

let try_add_passage_preserves_admissible (pv: passage_verdict) (input: model_input)
  : Lemma
      (requires is_admissible_input input == true)
      (ensures
        (match try_add_passage pv input with
         | OAdmitted next_in -> is_admissible_input next_in == true /\ next_in.mi_scope == input.mi_scope
         | ORefused _ -> True)) =
  match pv with
  | PVRefused _ _ -> ()
  | PVAdmitted p ->
    if is_valid_passage_for input.mi_scope p then
      all_passages_append input.mi_scope input.mi_passages [p]
    else ()

let rec fold_items_preserves_admissible (items: list disclosed_item) (input: model_input)
  : Lemma
      (requires is_admissible_input input == true)
      (ensures is_admissible_input (fold_items items input) == true /\ (fold_items items input).mi_scope == input.mi_scope)
      (decreases items) =
  match items with
  | [] -> ()
  | item :: rest ->
    try_add_item_preserves_admissible item input;
    match try_add_item item input with
    | OAdmitted next_in -> fold_items_preserves_admissible rest next_in
    | ORefused _ -> fold_items_preserves_admissible rest input

let rec fold_passages_preserves_admissible (pvs: list passage_verdict) (input: model_input)
  : Lemma
      (requires is_admissible_input input == true)
      (ensures is_admissible_input (fold_passages pvs input) == true /\ (fold_passages pvs input).mi_scope == input.mi_scope)
      (decreases pvs) =
  match pvs with
  | [] -> ()
  | pv :: rest ->
    try_add_passage_preserves_admissible pv input;
    match try_add_passage pv input with
    | OAdmitted next_in -> fold_passages_preserves_admissible rest next_in
    | ORefused _ -> fold_passages_preserves_admissible rest input

/// Theorem 1: Total structural admissibility across both structured items and `PassageVerdict`-guarded passages.
let admissible_by_construction
  (scope: text)
  (base_sys: list ai_block)
  (msgs: list ai_message)
  (items: list disclosed_item)
  (passages: list passage_verdict)
  : Lemma
      (ensures
        is_admissible_input (empty_input scope) == true /\
        is_admissible_input (assemble_joint scope base_sys msgs items passages) == true /\
        (assemble_joint scope base_sys msgs items passages).mi_scope == scope) =
  let seed = with_system_and_messages base_sys msgs (empty_input scope) in
  fold_items_preserves_admissible items seed;
  fold_passages_preserves_admissible passages (fold_items items seed)

let rec neutralise_excludes_markers (cs: text)
  : Lemma
      (ensures
        mem_int open_bracket_unit (neutralise_code_units cs) == false /\
        mem_int close_bracket_unit (neutralise_code_units cs) == false)
      (decreases cs) =
  match cs with
  | [] -> ()
  | _ :: rest -> neutralise_excludes_markers rest

/// Theorem 2: Transitive citation verdicts are mandatory for `PVAdmitted`, and untrusted framing neutralises marker brackets.
let passage_citations_enforced_and_framing_unforgable
  (target_scope: text)
  (passage_id: text)
  (candidate_scope: text)
  (raw_text: text)
  (f: framing)
  (own_verdict: verdict)
  (citation_verdicts: list verdict)
  : Lemma
      (ensures
        (PVAdmitted? (eval_passage_candidate target_scope passage_id candidate_scope raw_text f own_verdict citation_verdicts) ==>
          (non_empty passage_id == true /\
           candidate_scope == target_scope /\
           own_verdict == VDisclosable /\
           all_verdicts_disclosable citation_verdicts == true)) /\
        mem_int open_bracket_unit (neutralise_code_units raw_text) == false /\
        mem_int close_bracket_unit (neutralise_code_units raw_text) == false) =
  neutralise_excludes_markers raw_text

let rec append_assoc (#a: Type0) (xs ys zs: list a)
  : Lemma (ensures append (append xs ys) zs == append xs (append ys zs)) (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: rest -> append_assoc rest ys zs

let rec fold_items_exact (items: list disclosed_item) (input: model_input)
  : Lemma
      (ensures
        fold_items items input ==
        { input with mi_items = append input.mi_items (admissible_items input.mi_scope items) })
      (decreases items) =
  match items with
  | [] ->
    let rec app_nil (#a: Type0) (xs: list a) : Lemma (ensures append xs [] == xs) (decreases xs) =
      match xs with
      | [] -> ()
      | _ :: r -> app_nil r
    in
    app_nil input.mi_items
  | item :: rest ->
    if is_valid_item_for input.mi_scope item then (
      let next_in = { input with mi_items = append input.mi_items [item] } in
      fold_items_exact rest next_in;
      append_assoc input.mi_items [item] (admissible_items input.mi_scope rest)
    ) else
      fold_items_exact rest input

let rec fold_passages_exact (pvs: list passage_verdict) (input: model_input)
  : Lemma
      (ensures
        fold_passages pvs input ==
        { input with mi_passages = append input.mi_passages (admissible_passages input.mi_scope pvs) })
      (decreases pvs) =
  match pvs with
  | [] ->
    let rec app_nil (#a: Type0) (xs: list a) : Lemma (ensures append xs [] == xs) (decreases xs) =
      match xs with
      | [] -> ()
      | _ :: r -> app_nil r
    in
    app_nil input.mi_passages
  | pv :: rest ->
    match pv with
    | PVAdmitted p ->
      if is_valid_passage_for input.mi_scope p then (
        let next_in = { input with mi_passages = append input.mi_passages [p] } in
        fold_passages_exact rest next_in;
        append_assoc input.mi_passages [p] (admissible_passages input.mi_scope rest)
      ) else
        fold_passages_exact rest input
    | PVRefused _ _ -> fold_passages_exact rest input

/// Theorem 3: Joint noninterference over both structured items and `PassageVerdict`-guarded passages into `Fuaran.AI` `CallRequest`.
let joint_input_noninterference
  (scope: text)
  (base_sys: list ai_block)
  (msgs: list ai_message)
  (items1 items2: list disclosed_item)
  (passages1 passages2: list passage_verdict)
  : Lemma
      (requires
        admissible_items scope items1 == admissible_items scope items2 /\
        admissible_passages scope passages1 == admissible_passages scope passages2)
      (ensures
        assemble_joint scope base_sys msgs items1 passages1 ==
        assemble_joint scope base_sys msgs items2 passages2 /\
        to_call_request (assemble_joint scope base_sys msgs items1 passages1) ==
        to_call_request (assemble_joint scope base_sys msgs items2 passages2)) =
  let seed = with_system_and_messages base_sys msgs (empty_input scope) in
  fold_items_exact items1 seed;
  fold_items_exact items2 seed;
  fold_passages_exact passages1 (fold_items items1 seed);
  fold_passages_exact passages2 (fold_items items2 seed)
