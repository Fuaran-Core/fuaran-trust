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

/// Formal model of the `Fuaran.Trust` product taint-label lattice (`PolicyRefs x AdHocDerived`), version-narrowed
/// and contributor-scoped declassification entitlement, and derivation-tree taint propagation
/// (`src/Fuaran.Trust/Taint.fs`):
///
///   1. `taint_lattice_laws` (`join_is_least`, `below_iff_sub`): `join` is associative and has `bottom` as two-sided
///      identity on the nose; `join` is commutative, idempotent, an upper bound, and the least upper bound under
///      `sub_label` / `below`.
///   2. `unnamed_version_clears_nothing` & `unnarrowed_is_version_blind`: a routine declaring non-empty `re_versions`
///      clears nothing when crossed at `ONone` or an unnamed version (`narrows_to` is the identity), whereas an
///      unnarrowed routine (`re_versions = []`) decides identically across all versions including `ONone`.
///   3. `multi_party_scope_conjunction`: a contributor-scoped policy (`pe_scope = OSome party`) clears only under a
///      routine naming `party` in `re_accepted_scopes` (and unknown policies never clear); along any derivation tree
///      containing no crossing entitled to clear `r`, policy `r` survives into the root output label.
///   4. `ad_hoc_monotone_propagation`: `AdHocDerived` scratch taint is never lowered by `narrows_to` or by any
///      declassification routine, and `(eval_deriv policies routines t).tl_ad_hoc == tree_has_ad_hoc t`.
module TaintFlow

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

let rec append (#a: Type0) (xs: list a) (ys: list a) : Tot (list a) (decreases xs) =
  match xs with
  | [] -> ys
  | x :: rest -> x :: append rest ys

let rec mem_text (x: text) (xs: list text) : Tot bool (decreases xs) =
  match xs with
  | [] -> false
  | y :: rest -> if y = x then true else mem_text x rest

(* ───────────────────────────────────────────────────────────────────
   1. Product taint-label lattice (`TaintLabel`)
   ─────────────────────────────────────────────────────────────────── *)

type taint_label = {
  tl_refs: list text;
  tl_ad_hoc: bool;
}

let bottom : taint_label = { tl_refs = []; tl_ad_hoc = false }

let ad_hoc_label : taint_label = { tl_refs = []; tl_ad_hoc = true }

let of_policy_ref (r: text) : Tot taint_label = { tl_refs = [r]; tl_ad_hoc = false }

let join (a: taint_label) (b: taint_label) : Tot taint_label =
  { tl_refs = append a.tl_refs b.tl_refs; tl_ad_hoc = (a.tl_ad_hoc || b.tl_ad_hoc) }

let rec join_all (ls: list taint_label) : Tot taint_label (decreases ls) =
  match ls with
  | [] -> bottom
  | l :: rest -> join l (join_all rest)

let rec sub_refs (a: list text) (b: list text) : Tot bool (decreases a) =
  match a with
  | [] -> true
  | r :: rest -> mem_text r b && sub_refs rest b

let sub_label (a: taint_label) (b: taint_label) : Tot bool =
  sub_refs a.tl_refs b.tl_refs && ((not a.tl_ad_hoc) || b.tl_ad_hoc)

let eq_label (a: taint_label) (b: taint_label) : Tot bool =
  sub_label a b && sub_label b a

let below (a: taint_label) (b: taint_label) : Tot bool =
  eq_label (join a b) b

let rec filter_not (clears: text -> bool) (rs: list text) : Tot (list text) (decreases rs) =
  match rs with
  | [] -> []
  | r :: rest ->
    if clears r then filter_not clears rest else r :: filter_not clears rest

/// F#: `TaintLabel.narrowsTo` — lowers `tl_refs` only as licensed by `clears` and never clears `tl_ad_hoc`.
let narrows_to (clears: text -> bool) (l: taint_label) : Tot taint_label =
  { tl_refs = filter_not clears l.tl_refs; tl_ad_hoc = l.tl_ad_hoc }

(* ───────────────────────────────────────────────────────────────────
   2. Policy rules, version-narrowed routines, and derivation trees
   ─────────────────────────────────────────────────────────────────── *)

type policy_entry = {
  pe_ref: text;
  pe_taint_propagating: bool;
  pe_scope: opt text;
}

type routine_entry = {
  re_op_id: text;
  re_versions: list text;
  re_accepted_scopes: list text;
}

let rec find_policy (r: text) (ps: list policy_entry) : Tot (opt policy_entry) (decreases ps) =
  match ps with
  | [] -> ONone
  | p :: rest -> if p.pe_ref = r then OSome p else find_policy r rest

let rec find_routine (op_id: text) (rs: list routine_entry) : Tot (opt routine_entry) (decreases rs) =
  match rs with
  | [] -> ONone
  | rt :: rest -> if rt.re_op_id = op_id then OSome rt else find_routine op_id rest

/// F#: `RoutineEntitlement.clears`.
let routine_clears
  (policies: list policy_entry)
  (routine: routine_entry)
  (crossed_version: opt text)
  (policy_ref: text)
  : Tot bool =
  let version_matches =
    match routine.re_versions with
    | [] -> true
    | _ :: _ ->
      match crossed_version with
      | ONone -> false
      | OSome v -> mem_text v routine.re_versions
  in
  if not version_matches then
    false
  else
    match find_policy policy_ref policies with
    | ONone -> false
    | OSome pe ->
      match pe.pe_scope with
      | ONone -> true
      | OSome party -> mem_text party routine.re_accepted_scopes

let own_source_refs (policies: list policy_entry) (opt_ref: opt text) : Tot (list text) =
  match opt_ref with
  | ONone -> []
  | OSome r ->
    match find_policy r policies with
    | ONone -> [r]
    | OSome pe -> if pe.pe_taint_propagating then [r] else []

type deriv_tree =
  | DTLeaf : own_policy: opt text -> is_ad_hoc: bool -> deriv_tree
  | DTComputed : computed: taint_label -> own_policy: opt text -> op: opt (pair text (opt text)) -> is_ad_hoc: bool -> deriv_tree
  | DTDerived : own_policy: opt text -> op: opt (pair text (opt text)) -> is_ad_hoc: bool -> inputs: list deriv_tree -> deriv_tree

let apply_node_op
  (policies: list policy_entry)
  (routines: list routine_entry)
  (op: opt (pair text (opt text)))
  (in_label: taint_label)
  : Tot taint_label =
  match op with
  | ONone -> in_label
  | OSome (Pair op_id ver_opt) ->
    match find_routine op_id routines with
    | ONone -> in_label
    | OSome routine -> narrows_to (routine_clears policies routine ver_opt) in_label

let rec eval_deriv
  (policies: list policy_entry)
  (routines: list routine_entry)
  (t: deriv_tree)
  : Tot taint_label (decreases t) =
  match t with
  | DTLeaf own_pol ad_hoc ->
    { tl_refs = own_source_refs policies own_pol; tl_ad_hoc = ad_hoc }
  | DTComputed comp own_pol op ad_hoc ->
    let narrowed = apply_node_op policies routines op comp in
    let own_lbl = { tl_refs = own_source_refs policies own_pol; tl_ad_hoc = ad_hoc } in
    join own_lbl narrowed
  | DTDerived own_pol op ad_hoc ins ->
    let in_lbl = eval_deriv_list policies routines ins in
    let narrowed = apply_node_op policies routines op in_lbl in
    let own_lbl = { tl_refs = own_source_refs policies own_pol; tl_ad_hoc = ad_hoc } in
    join own_lbl narrowed

and eval_deriv_list
  (policies: list policy_entry)
  (routines: list routine_entry)
  (ts: list deriv_tree)
  : Tot taint_label (decreases ts) =
  match ts with
  | [] -> bottom
  | head :: rest -> join (eval_deriv policies routines head) (eval_deriv_list policies routines rest)

let rec tree_has_ad_hoc (t: deriv_tree) : Tot bool (decreases t) =
  match t with
  | DTLeaf _ ad_hoc -> ad_hoc
  | DTComputed comp _ _ ad_hoc -> ad_hoc || comp.tl_ad_hoc
  | DTDerived _ _ ad_hoc ins -> ad_hoc || list_has_ad_hoc ins

and list_has_ad_hoc (ts: list deriv_tree) : Tot bool (decreases ts) =
  match ts with
  | [] -> false
  | head :: rest -> tree_has_ad_hoc head || list_has_ad_hoc rest

let op_clears_policy
  (policies: list policy_entry)
  (routines: list routine_entry)
  (op: opt (pair text (opt text)))
  (r: text)
  : Tot bool =
  match op with
  | ONone -> false
  | OSome (Pair op_id ver_opt) ->
    match find_routine op_id routines with
    | ONone -> false
    | OSome routine -> routine_clears policies routine ver_opt r

let rec tree_never_clears
  (policies: list policy_entry)
  (routines: list routine_entry)
  (r: text)
  (t: deriv_tree)
  : Tot bool (decreases t) =
  match t with
  | DTLeaf _ _ -> true
  | DTComputed _ _ op _ -> not (op_clears_policy policies routines op r)
  | DTDerived _ op _ ins ->
    (not (op_clears_policy policies routines op r)) && list_never_clears policies routines r ins

and list_never_clears
  (policies: list policy_entry)
  (routines: list routine_entry)
  (r: text)
  (ts: list deriv_tree)
  : Tot bool (decreases ts) =
  match ts with
  | [] -> true
  | head :: rest ->
    tree_never_clears policies routines r head && list_never_clears policies routines r rest

let rec tree_contributes_ref (policies: list policy_entry) (r: text) (t: deriv_tree) : Tot bool (decreases t) =
  match t with
  | DTLeaf own_pol _ -> mem_text r (own_source_refs policies own_pol)
  | DTComputed comp own_pol _ _ ->
    mem_text r (own_source_refs policies own_pol) || mem_text r comp.tl_refs
  | DTDerived own_pol _ _ ins ->
    mem_text r (own_source_refs policies own_pol) || list_contributes_ref policies r ins

and list_contributes_ref (policies: list policy_entry) (r: text) (ts: list deriv_tree) : Tot bool (decreases ts) =
  match ts with
  | [] -> false
  | head :: rest -> tree_contributes_ref policies r head || list_contributes_ref policies r rest

(* ───────────────────────────────────────────────────────────────────
   3. Lattice and membership lemmas
   ─────────────────────────────────────────────────────────────────── *)

let rec mem_append (x: text) (a b: list text)
  : Lemma (ensures mem_text x (append a b) == (mem_text x a || mem_text x b)) (decreases a)
          [SMTPat (mem_text x (append a b))] =
  match a with
  | [] -> ()
  | _ :: rest -> mem_append x rest b

let rec append_nil (a: list text) : Lemma (ensures append a [] == a) (decreases a) =
  match a with
  | [] -> ()
  | _ :: rest -> append_nil rest

let rec append_assoc (a b c: list text)
  : Lemma (ensures append (append a b) c == append a (append b c)) (decreases a) =
  match a with
  | [] -> ()
  | _ :: rest -> append_assoc rest b c

let rec sub_refs_intro
  (a b: list text)
  (h: (r: text) -> Lemma (requires mem_text r a == true) (ensures mem_text r b == true))
  : Lemma (ensures sub_refs a b == true) (decreases a) =
  match a with
  | [] -> ()
  | x :: rest ->
    h x;
    let h_rest (r: text) : Lemma (requires mem_text r rest == true) (ensures mem_text r b == true) = h r in
    sub_refs_intro rest b h_rest

let rec sub_refs_elim (a b: list text) (r: text)
  : Lemma (requires sub_refs a b == true /\ mem_text r a == true) (ensures mem_text r b == true) (decreases a) =
  match a with
  | [] -> ()
  | x :: rest -> if x = r then () else sub_refs_elim rest b r

let sub_label_refl (a: taint_label) : Lemma (ensures sub_label a a == true) =
  sub_refs_intro a.tl_refs a.tl_refs (fun _ -> ())

let sub_label_trans (a b c: taint_label)
  : Lemma (requires sub_label a b == true /\ sub_label b c == true) (ensures sub_label a c == true) =
  sub_refs_intro a.tl_refs c.tl_refs (fun r ->
    sub_refs_elim a.tl_refs b.tl_refs r;
    sub_refs_elim b.tl_refs c.tl_refs r)

let join_is_least (a b u: taint_label)
  : Lemma
      (requires sub_label a u == true /\ sub_label b u == true)
      (ensures sub_label (join a b) u == true) =
  sub_refs_intro (join a b).tl_refs u.tl_refs (fun r ->
    if mem_text r a.tl_refs then sub_refs_elim a.tl_refs u.tl_refs r
    else sub_refs_elim b.tl_refs u.tl_refs r)

let below_iff_sub (a b: taint_label)
  : Lemma (ensures below a b == sub_label a b) =
  sub_refs_intro b.tl_refs (join a b).tl_refs (fun _ -> ());
  sub_label_refl b;
  if sub_label a b then join_is_least a b b
  else (
    if below a b then (
      sub_refs_intro a.tl_refs (join a b).tl_refs (fun _ -> ());
      sub_label_trans a (join a b) b
    ) else ()
  )

/// Theorem 1: Product taint-label join-semilattice laws (`PolicyRefs x AdHocDerived`).
let taint_lattice_laws (a b c: taint_label)
  : Lemma
      (ensures
        join (join a b) c == join a (join b c) /\
        join bottom a == a /\
        join a bottom == a /\
        eq_label (join a b) (join b a) == true /\
        eq_label (join a a) a == true /\
        sub_label a (join a b) == true /\
        sub_label b (join a b) == true /\
        below a b == sub_label a b) =
  append_assoc a.tl_refs b.tl_refs c.tl_refs;
  append_nil a.tl_refs;
  sub_refs_intro (join a b).tl_refs (join b a).tl_refs (fun _ -> ());
  sub_refs_intro (join b a).tl_refs (join a b).tl_refs (fun _ -> ());
  sub_refs_intro (join a a).tl_refs a.tl_refs (fun _ -> ());
  sub_refs_intro a.tl_refs (join a a).tl_refs (fun _ -> ());
  sub_refs_intro a.tl_refs (join a b).tl_refs (fun _ -> ());
  sub_refs_intro b.tl_refs (join a b).tl_refs (fun _ -> ());
  below_iff_sub a b

(* ───────────────────────────────────────────────────────────────────
   4. Version narrowing, multi-party conjunction, and monotone AdHocDerived
   ─────────────────────────────────────────────────────────────────── *)

let rec filter_not_unnamed
  (policies: list policy_entry)
  (routine: routine_entry)
  (crossed_version: opt text)
  (rs: list text)
  : Lemma
      (requires
        Cons? routine.re_versions /\
        (crossed_version == ONone \/
         (OSome? crossed_version /\ ~(mem_text (OSome?.item crossed_version) routine.re_versions))))
      (ensures filter_not (routine_clears policies routine crossed_version) rs == rs)
      (decreases rs) =
  match rs with
  | [] -> ()
  | _ :: rest -> filter_not_unnamed policies routine crossed_version rest

let rec mem_filter_not (clears: text -> bool) (r: text) (rs: list text)
  : Lemma
      (ensures mem_text r (filter_not clears rs) == (mem_text r rs && not (clears r)))
      (decreases rs)
      [SMTPat (mem_text r (filter_not clears rs))] =
  match rs with
  | [] -> ()
  | _ :: rest -> mem_filter_not clears r rest

/// Theorem 2a: a version-narrowed routine crossed at `ONone` or an unnamed version clears nothing.
let unnamed_version_clears_nothing
  (policies: list policy_entry)
  (routine: routine_entry)
  (crossed_version: opt text)
  (l: taint_label)
  (r: text)
  : Lemma
      (requires
        Cons? routine.re_versions /\
        (crossed_version == ONone \/
         (OSome? crossed_version /\ ~(mem_text (OSome?.item crossed_version) routine.re_versions))))
      (ensures
        routine_clears policies routine crossed_version r == false /\
        narrows_to (routine_clears policies routine crossed_version) l == l) =
  filter_not_unnamed policies routine crossed_version l.tl_refs

/// Theorem 2b: an unnarrowed routine (`re_versions = []`) decides identically at every version including `ONone`.
let unnarrowed_is_version_blind
  (policies: list policy_entry)
  (routine: routine_entry)
  (v1 v2: opt text)
  (r: text)
  : Lemma
      (requires routine.re_versions == [])
      (ensures routine_clears policies routine v1 r == routine_clears policies routine v2 r) =
  ()

let rec surviving_ref_in_tree
  (policies: list policy_entry)
  (routines: list routine_entry)
  (r: text)
  (t: deriv_tree)
  : Lemma
      (requires
        tree_contributes_ref policies r t == true /\
        tree_never_clears policies routines r t == true)
      (ensures mem_text r (eval_deriv policies routines t).tl_refs == true)
      (decreases t) =
  match t with
  | DTLeaf _ _ -> ()
  | DTComputed comp own_pol op _ ->
    if mem_text r (own_source_refs policies own_pol) then ()
    else (
      match op with
      | ONone -> ()
      | OSome (Pair op_id ver_opt) ->
        match find_routine op_id routines with
        | ONone -> ()
        | OSome routine -> mem_filter_not (routine_clears policies routine ver_opt) r comp.tl_refs
    )
  | DTDerived own_pol op _ ins ->
    if mem_text r (own_source_refs policies own_pol) then ()
    else (
      surviving_ref_in_list policies routines r ins;
      match op with
      | ONone -> ()
      | OSome (Pair op_id ver_opt) ->
        match find_routine op_id routines with
        | ONone -> ()
        | OSome routine ->
          mem_filter_not (routine_clears policies routine ver_opt) r (eval_deriv_list policies routines ins).tl_refs
    )

and surviving_ref_in_list
  (policies: list policy_entry)
  (routines: list routine_entry)
  (r: text)
  (ts: list deriv_tree)
  : Lemma
      (requires
        list_contributes_ref policies r ts == true /\
        list_never_clears policies routines r ts == true)
      (ensures mem_text r (eval_deriv_list policies routines ts).tl_refs == true)
      (decreases ts) =
  match ts with
  | [] -> ()
  | head :: rest ->
    if tree_contributes_ref policies r head then surviving_ref_in_tree policies routines r head
    else surviving_ref_in_list policies routines r rest

/// Theorem 3: Multi-party contributor-scope conjunction and unknown-policy non-clearance.
let multi_party_scope_conjunction
  (policies: list policy_entry)
  (routines: list routine_entry)
  (routine: routine_entry)
  (ver: opt text)
  (r: text)
  (party: text)
  (pe: policy_entry)
  (t: deriv_tree)
  : Lemma
      (ensures
        (find_policy r policies == ONone ==> routine_clears policies routine ver r == false) /\
        ((find_policy r policies == OSome pe /\ pe.pe_scope == OSome party /\
          routine_clears policies routine ver r == true) ==>
          mem_text party routine.re_accepted_scopes == true) /\
        ((tree_contributes_ref policies r t == true /\
          tree_never_clears policies routines r t == true) ==>
          mem_text r (eval_deriv policies routines t).tl_refs == true)) =
  if tree_contributes_ref policies r t && tree_never_clears policies routines r t then
    surviving_ref_in_tree policies routines r t
  else ()

let rec ad_hoc_tree_exact
  (policies: list policy_entry)
  (routines: list routine_entry)
  (t: deriv_tree)
  : Lemma
      (ensures (eval_deriv policies routines t).tl_ad_hoc == tree_has_ad_hoc t)
      (decreases t) =
  match t with
  | DTLeaf _ _ -> ()
  | DTComputed _ _ _ _ -> ()
  | DTDerived _ _ _ ins -> ad_hoc_list_exact policies routines ins

and ad_hoc_list_exact
  (policies: list policy_entry)
  (routines: list routine_entry)
  (ts: list deriv_tree)
  : Lemma
      (ensures (eval_deriv_list policies routines ts).tl_ad_hoc == list_has_ad_hoc ts)
      (decreases ts) =
  match ts with
  | [] -> ()
  | head :: rest ->
    ad_hoc_tree_exact policies routines head;
    ad_hoc_list_exact policies routines rest

/// Theorem 4: `AdHocDerived` scratch taint propagates monotonically and is never cleared by declassification.
let ad_hoc_monotone_propagation
  (policies: list policy_entry)
  (routines: list routine_entry)
  (clears: text -> bool)
  (l1 l2: taint_label)
  (t: deriv_tree)
  : Lemma
      (ensures
        (narrows_to clears l1).tl_ad_hoc == l1.tl_ad_hoc /\
        (join l1 l2).tl_ad_hoc == (l1.tl_ad_hoc || l2.tl_ad_hoc) /\
        (eval_deriv policies routines t).tl_ad_hoc == tree_has_ad_hoc t) =
  ad_hoc_tree_exact policies routines t
