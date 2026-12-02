/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.CodecState
public import Proofs.External.WP
public import Proofs.External.String
public import Proofs.External.Option
public import Proofs.External.Iter
public import Proofs.External.Skill

@[expose] public section

/-!
# Spec theorems for the subscription filter API of `model.rs` (Z01–Z13, Z03a)

The `pub` functions of the section "SUBSCRIPTIONS" of `model.rs`: `SubscriptionFilter` (Z01 `new`,
Z02 `builder`, Z03 `intersection`, Z04 `is_subset_of`, Z05 `supported_by`),
`SubscriptionFilterBuilder` (Z06 `tools_list_changed`, Z07 `prompts_list_changed`, Z08
`resources_list_changed`, Z09 `resource_subscriptions`, Z10 `resource_subscription`, Z11 `build`)
and `SubscriptionsListenRequestParams` (Z12 `new`, Z13 `with_meta`), the private helper Z03a
`accepted_uris` that hunk S1 of translation patch 16 adds (called by Z03), the failure companions of
Z09 and Z10 and eight compositions. Statements as signed off on 2026-12-02 (decision ZS1); all
behaviours they record are recorded behaviours, none a bug (decision ZS2). The 26 top-level
statements are restated in `formal/specs/Specs/Model.lean`, Z03a in
`formal/proofs/Proofs/Internal/Model.lean`. The theorem docstrings below are the signed-off text
(the three Z09 docstrings as amended by decision ZD5c); Z03a is placed before Z03, whose proof uses
it.

Proved by unfolding the translated bodies with the external models. The flag tests
`(a == Some(true) && b == Some(true)).then_some(true)` of Z03 and Z05 and the closures of Z04 are
rewritten by `ite_ok_pair_false`, `ite_ok_false`, `then_some_true` (from
`core.bool.Bool.then_some_spec`) and the shared equations of `Proofs/External/Option.lean`
(`CoreCmpPartialEqOption.eq_some_true`, `Option.is_some_and_eq_some_true`, `Bool.then_eq`,
`OptionOption.flatten_ite_some`) and `Proofs/External/String.lean`
(`Slice.contains_string_eq`, `CloneVec.clone_string_eq`, `CoreCloneClone.clone_vec_string_eq`);
`Iterator::all` of Z04 by `Proofs.External.Skill.exists_sliceIterAll_eq_ok`. The two loops are
proved by induction: the `accepted_uris` loop over the slice iterator (`accepted_uris_loop_spec`,
with the equations `next_eq_some_of_lt`, `next_eq_none_of_le` of `Proofs/External/Iter.lean`),
and the loop of `resource_subscriptions` over the caller's iterator on the list of items it yields
(`Defs.CodecState.IterYields`; `resource_subscriptions_loop_eq_ok` for success,
`resource_subscriptions_loop_eq_fail` for a failing conversion or a full vector), each unfolded one
iteration at a time (`accepted_uris_loop_eq`, `resource_subscriptions_loop_eq`). The compositions
are proved from the spec theorems (`Proofs.External.WP.exists_ok_of_spec`), without unfolding the
bodies again.

Source: "crates/rmcp/src/model.rs", lines 2259–2457 at upstream `7caec76`: Z01 2261–2263, Z02
2266–2268, Z03 2271–2297, Z04 2300–2317, Z05 2320–2347, Z06 2359–2362, Z07 2365–2368, Z08
2371–2374, Z09 2377–2383, Z10 2386–2392, Z11 2395–2397, Z12 2445–2450, Z13 2453–2456. Z03, Z03a,
Z04 and Z09 are translated through hunks S1–S3 of translation patch 16 (linkage `patch-16`); their
lines in the patched copy (`.llbc/work/crates/rmcp/src/model.rs`) are Z03 2273–2296, Z03a
2302–2310 (patch-only), Z04 2317–2334 and Z09 2398–2408. The other targets are translated from the
unmodified source (`ORIGINAL`). The per-function lines in the theorem docstrings are upstream lines
unless marked "patched". Premises, external models and the recorded behaviours ZR1–ZR11: see
`formal/specs/Specs/Model.lean`, "Subscription filter API (Z01–Z13)".
-/

open Aeneas Aeneas.Std Result
open Defs.CodecState (IterYields)

namespace Proofs.Model.Subscriptions

open rmcp

/-- `usize::MAX` is positive (on both widths). -/
theorem usize_max_pos : 0 < Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;>
    simp only [U32.max, U64.max, U32.numBits, U64.numBits, tsub_pos_iff_lt,
      Nat.one_lt_two_pow_iff, ne_eq] <;> decide

/-- One iteration of the `accepted_uris` loop. -/
theorem accepted_uris_loop_eq (iter : core.slice.iter.Iter String) (accepted : Slice String)
    (uris : alloc.vec.Vec String) :
    model.SubscriptionFilter.accepted_uris_loop iter accepted uris =
      (do
        let r ← model.SubscriptionFilter.accepted_uris_loop.body accepted iter uris
        match r with
        | .done y => ok y
        | .cont (iter', uris') =>
          model.SubscriptionFilter.accepted_uris_loop iter' accepted uris') := by
  conv_lhs => unfold model.SubscriptionFilter.accepted_uris_loop; rw [loop]
  congr 1
  funext r
  rcases r with ⟨iter', uris'⟩ | y
  · rfl
  · rfl

/-- The `accepted_uris` loop from index `i`, with `uris` of at most `i` elements, appends the
remaining elements of `requested` that `accepted` contains. -/
theorem accepted_uris_loop_spec (requested accepted : Slice String) :
    ∀ (n i : Nat) (uris : alloc.vec.Vec String), requested.val.length - i = n →
      uris.val.length ≤ i →
      model.SubscriptionFilter.accepted_uris_loop ⟨requested, i⟩ accepted uris ⦃
        (v : alloc.vec.Vec String) =>
        v.val = uris.val ++
          (requested.val.drop i).filter (fun uri => decide (uri ∈ accepted.val)) ⦄
  | 0, i, uris, hn, _ => by
    have hge : requested.val.length ≤ i := by omega
    rw [accepted_uris_loop_eq, model.SubscriptionFilter.accepted_uris_loop.body,
      core.slice.iter.IteratorSliceIter.next_eq_none_of_le requested i hge]
    simp only [bind_ok, uncurry_apply_pair, List.drop_eq_nil_of_le hge, List.filter_nil,
      List.append_nil, WP.spec_ok]
  | n + 1, i, uris, hn, hle => by
    have hlt : i < requested.val.length := by omega
    have hrq := requested.property
    rw [accepted_uris_loop_eq, model.SubscriptionFilter.accepted_uris_loop.body,
      core.slice.iter.IteratorSliceIter.next_eq_some_of_lt requested i hlt,
      List.drop_eq_getElem_cons hlt]
    simp only [bind_ok, uncurry_apply_pair, core.slice.Slice.contains_string_eq]
    by_cases hm : requested.val[i] ∈ accepted.val
    · simp only [hm, decide_true, ↓reduceIte, List.filter_cons_of_pos, bind_ok,
        alloc.string.String.Insts.CoreCloneClone.clone,
        Proofs.External.WP.push_eq_ok uris requested.val[i] (by omega)]
      have ih := accepted_uris_loop_spec requested accepted n (i + 1)
        (alloc.vec.Vec.from (uris.val ++ [requested.val[i]])
          (by rw [List.length_append, List.length_singleton]; omega)) (by omega)
        (by rw [alloc.vec.Vec.from_val, List.length_append, List.length_singleton]; omega)
      refine WP.spec_mono ih ?_
      intro v hv
      rw [hv, alloc.vec.Vec.from_val, List.append_assoc, List.singleton_append]
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
        List.filter_cons_of_neg, not_false_eq_true]
      exact accepted_uris_loop_spec requested accepted n (i + 1) uris (by omega) (by omega)

/-- One iteration of the `resource_subscriptions` loop. -/
theorem resource_subscriptions_loop_eq {T0 T1 Clause1_IntoIter : Type}
    (iInto : core.convert.Into T0 String)
    (iIter : core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (iter : Clause1_IntoIter) (list : alloc.vec.Vec String) :
    model.SubscriptionFilterBuilder.resource_subscriptions_loop iInto iIter iter list =
      (do
        let r ← model.SubscriptionFilterBuilder.resource_subscriptions_loop.body iInto iIter
          iter list
        match r with
        | .done y => ok y
        | .cont (iter', list') =>
          model.SubscriptionFilterBuilder.resource_subscriptions_loop iInto iIter iter'
            list') := by
  conv_lhs => unfold model.SubscriptionFilterBuilder.resource_subscriptions_loop; rw [loop]
  congr 1
  funext r
  rcases r with ⟨iter', list'⟩ | y
  · rfl
  · rfl

/-- The `resource_subscriptions` loop on an iterator that yields `items`, converting to
`strings`, appends `strings` to `list` (if the result fits). -/
theorem resource_subscriptions_loop_eq_ok {T0 T1 Clause1_IntoIter : Type}
    (iInto : core.convert.Into T0 String)
    (iIter : core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter) :
    ∀ (items : List T0) (it : Clause1_IntoIter) (strings : List String)
      (list : alloc.vec.Vec String),
      Defs.CodecState.IterYields iIter.iteratorInst.next it items →
      List.Forall₂ (fun x s => iInto.into x = ok s) items strings →
      list.val.length + strings.length ≤ Usize.max →
      ∃ v, model.SubscriptionFilterBuilder.resource_subscriptions_loop iInto iIter it list =
        ok v ∧ v.val = list.val ++ strings
  | [], it, strings, list, ⟨it', h⟩, hf, _ => by
    cases hf
    refine ⟨list, ?_, (List.append_nil _).symm⟩
    rw [resource_subscriptions_loop_eq,
      model.SubscriptionFilterBuilder.resource_subscriptions_loop.body, h]
    simp only [bind_ok, uncurry_apply_pair]
  | x :: xs, it, strings, list, ⟨it', h, hy⟩, hf, hl => by
    cases hf with
    | cons hx hxs =>
      rename_i s ss
      rw [List.length_cons] at hl
      obtain ⟨v, h1, h2⟩ := resource_subscriptions_loop_eq_ok iInto iIter xs it' ss
        (alloc.vec.Vec.from (list.val ++ [s])
          (by rw [List.length_append, List.length_singleton]; omega)) hy hxs
        (by rw [alloc.vec.Vec.from_val, List.length_append, List.length_singleton]; omega)
      refine ⟨v, ?_, ?_⟩
      · rw [resource_subscriptions_loop_eq,
          model.SubscriptionFilterBuilder.resource_subscriptions_loop.body, h]
        simp only [bind_ok, uncurry_apply_pair, hx, Proofs.External.WP.push_eq_ok list s (by omega)]
        exact h1
      · rw [h2, alloc.vec.Vec.from_val, List.append_assoc, List.singleton_append]

/-- The `resource_subscriptions` loop on an iterator that yields `pre ++ x :: post`, where `pre`
converts to `pre_strings` and `list` and `pre_strings` have `k` elements together: if the
conversion of `x` fails with `e`, or it succeeds and `k = Usize.max` (so the push of `x` fails
with `maximumSizeExceeded`), the loop fails with `e`. -/
theorem resource_subscriptions_loop_eq_fail {T0 T1 Clause1_IntoIter : Type}
    (iInto : core.convert.Into T0 String)
    (iIter : core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter) (x : T0)
    (post : List T0) (e : Error) (k : Nat) (hk : k ≤ Usize.max)
    (hx : iInto.into x = fail e ∨
      (∃ s, iInto.into x = ok s) ∧ k = Usize.max ∧ e = .maximumSizeExceeded) :
    ∀ (pre : List T0) (it : Clause1_IntoIter) (pre_strings : List String)
      (list : alloc.vec.Vec String),
      Defs.CodecState.IterYields iIter.iteratorInst.next it (pre ++ x :: post) →
      List.Forall₂ (fun x s => iInto.into x = ok s) pre pre_strings →
      list.val.length + pre_strings.length = k →
      model.SubscriptionFilterBuilder.resource_subscriptions_loop iInto iIter it list = fail e
  | [], it, pre_strings, list, ⟨it', h, _⟩, hf, hl => by
    cases hf
    rw [List.length_nil, Nat.add_zero] at hl
    rw [resource_subscriptions_loop_eq,
      model.SubscriptionFilterBuilder.resource_subscriptions_loop.body, h]
    rcases hx with hx | ⟨⟨s, hs⟩, hkm, rfl⟩
    · simp only [bind_ok, uncurry_apply_pair, hx, bind_fail]
    · simp only [bind_ok, uncurry_apply_pair, hs, Proofs.External.WP.push_eq_fail list s (by omega),
        bind_fail]
  | y :: ys, it, pre_strings, list, ⟨it', h, hy⟩, hf, hl => by
    cases hf with
    | cons hy0 hys =>
      rename_i s ss
      rw [List.length_cons] at hl
      have h1 := resource_subscriptions_loop_eq_fail iInto iIter x post e k hk hx ys it' ss
        (alloc.vec.Vec.from (list.val ++ [s])
          (by rw [List.length_append, List.length_singleton]; omega)) hy hys
        (by rw [alloc.vec.Vec.from_val, List.length_append, List.length_singleton]; omega)
      rw [resource_subscriptions_loop_eq,
        model.SubscriptionFilterBuilder.resource_subscriptions_loop.body, h]
      simp only [bind_ok, uncurry_apply_pair, hy0, Proofs.External.WP.push_eq_ok list s (by omega)]
      exact h1

/-- `accepted_uris` returns the elements of `requested` that `accepted` contains, in order. -/
theorem exists_accepted_uris_eq_ok (requested accepted : Slice String) :
    ∃ v, model.SubscriptionFilter.accepted_uris requested accepted = ok v ∧
      v.val = requested.val.filter (fun uri => decide (uri ∈ accepted.val)) := by
  obtain ⟨v, hv, hval⟩ := Proofs.External.WP.exists_ok_of_spec
    (accepted_uris_loop_spec requested accepted _ 0 (alloc.vec.Vec.new String) rfl
      (by simp only [Proofs.External.WP.vec_new_val, List.length_nil, Nat.le_refl]))
  refine ⟨v, ?_, ?_⟩
  · rw [model.SubscriptionFilter.accepted_uris,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
    exact hv
  · rw [hval, Proofs.External.WP.vec_new_val, List.nil_append, List.drop_zero]

/-- `bool::then_some(b, true)`. -/
theorem then_some_true (b : Bool) :
    core.bool.Bool.then_some b true = ok (if b = true then some true else none) := by
  obtain ⟨r, hr, rfl⟩ :=
    Proofs.External.WP.exists_ok_of_spec (core.bool.Bool.then_some_spec b true)
  exact hr

/-- The `&&` of a flag test, as translated (`if b then … else false`), with the other side
returned. -/
theorem ite_ok_pair_false {α : Type} (b c : Bool) (x : α) :
    (if b = true then ok (x, c) else ok (x, false)) = ok (x, b && c) := by
  cases b <;> rfl

/-- The `&&` of a flag test, as translated (`if b then … else false`). -/
theorem ite_ok_false (b c : Bool) :
    (if b = true then ok c else ok false) = ok (b && c) := by
  cases b <;> rfl

/-- A flag computed as `if c then Some(true) else None` is `Some(true)` exactly when `c`. -/
theorem ite_eq_some_true_iff (c : Prop) [Decidable c] :
    (if c then some true else none) = some true ↔ c := by
  split
  · rename_i h
    exact iff_of_true rfl h
  · rename_i h
    exact iff_of_false (fun he => nomatch he) h

/-- The URIs of an intersection, as stated by `intersection_spec`, are in both lists. -/
theorem mem_of_map_val_eq_match {s s' o : Option (alloc.vec.Vec String)}
    (h : o.map (·.val) =
      (match s, s' with
        | some requested, some accepted =>
          let uris := requested.val.filter (fun uri => decide (uri ∈ accepted.val))
          if uris = [] then none else some uris
        | _, _ => none))
    (acc : alloc.vec.Vec String) (hacc : o = some acc) (uri : String) (hu : uri ∈ acc.val) :
    (∃ requested, s = some requested ∧ uri ∈ requested.val) ∧
      (∃ requested, s' = some requested ∧ uri ∈ requested.val) := by
  subst hacc
  rcases s with _ | req <;> rcases s' with _ | acc'
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · dsimp only [Option.map_some] at h
    split at h
    · exact nomatch h
    · rw [Option.some.injEq] at h
      rw [h, List.mem_filter, decide_eq_true_eq] at hu
      exact ⟨⟨req, rfl, hu.1⟩, ⟨acc', rfl, hu.2⟩⟩

end Proofs.Model.Subscriptions

namespace rmcp.model.SubscriptionFilter

/-! ## Z01–Z05: `SubscriptionFilter` (upstream lines 2259–2348) -/

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::new`** (Z01)

The filter with every field `None` (`Self::default()`, line 2262; the derived `Default`, line
2240, gives `None` for the four `Option` fields, lines 2247–2256). No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem new_spec :
    new ⦃ (result : model.SubscriptionFilter) =>
      result =
        { tools_list_changed := none, prompts_list_changed := none,
          resources_list_changed := none, resource_subscriptions := none } ⦄ := by
  simp only [new, Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::builder`** (Z02)

The builder holding the filter with every field `None` (`SubscriptionFilterBuilder::default()`,
line 2267; the derived `Default`, line 2351, defaults the one field `filter`, line 2354, through
the derived `Default` of `SubscriptionFilter`, line 2240). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem builder_spec :
    builder ⦃ (result : model.SubscriptionFilterBuilder) =>
      result =
        { filter :=
            { tools_list_changed := none, prompts_list_changed := none,
              resources_list_changed := none, resource_subscriptions := none } } ⦄ := by
  simp only [builder, model.SubscriptionFilterBuilder.Insts.CoreDefaultDefault.default,
    Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default,
    bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::accepted_uris`** (Z03a, private,
patch-only)

The URIs of `requested` that `accepted` contains, in `requested`'s order and with its duplicates
(patched lines 2302–2310: a loop pushing `uri.clone()` for each `uri` of `requested` with
`accepted.contains(uri)`; `<[String]>::contains` compares by string equality). It never fails: the
result has at most as many elements as `requested`, a slice. URI membership is `String` equality,
i.e. UTF-8 byte equality (a Lean `String` is a byte array with a validity proof; the model of
`PartialEq for String` is `ok (decide (a = b))`, trusted
`alloc.string.String.Insts.CoreCmpPartialEqString.eq`, `FunsExternal.lean` line 597;
`<[String]>::contains` is the library `List.anyM (eq x)`, `Aeneas/Std/SliceIter.lean` lines 42–44).
No premise. Placement: private, reached from Z03 only; `formal/proofs/Proofs/Internal/Model.lean`
(patch-16, hunk S1). -/
@[step]
theorem accepted_uris_spec (requested accepted : Slice String) :
    accepted_uris requested accepted ⦃ (result : alloc.vec.Vec String) =>
      result.val = requested.val.filter (fun uri => decide (uri ∈ accepted.val)) ⦄ := by
  obtain ⟨v, hv, hval⟩ := Proofs.Model.Subscriptions.exists_accepted_uris_eq_ok requested accepted
  rw [hv, WP.spec_ok]
  exact hval

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::intersection`** (Z03)

Each flag is `Some(true)` exactly when it is `Some(true)` in both `self` and `other`, otherwise
`None` (lines 2286–2294: `(a == Some(true) && b == Some(true)).then_some(true)`; ZR6). The URI list
(lines 2272–2284): if both lists are present, the URIs of `self`'s list that `other`'s list
contains, in `self`'s order and with `self`'s duplicates (patched line 2281, `accepted_uris`
(Z03a), patched lines 2302–2310; upstream lines 2277–2281, `filter(contains).cloned().collect()`;
ZR1), and `None` if that list is empty (line 2284; ZR2); `None` if either list is `None`
(`and_then`/`map`, lines 2275–2276). The list is stated through `Option.map (·.val)`, which
determines a `Vec`. URI membership is `String` equality, i.e. UTF-8 byte equality (a Lean `String`
is a byte array with a validity proof; the model of `PartialEq for String` is `ok (decide (a = b))`,
trusted `alloc.string.String.Insts.CoreCmpPartialEqString.eq`, `FunsExternal.lean` line 597;
`<[String]>::contains` is the library `List.anyM (eq x)`, `Aeneas/Std/SliceIter.lean` lines 42–44).
No premise. Placement: top-level, `Specs` (patch-16, hunk S1). -/
@[step]
theorem intersection_spec (self other : model.SubscriptionFilter) :
    intersection self other ⦃ (result : model.SubscriptionFilter) =>
      result.tools_list_changed =
        (if self.tools_list_changed = some true ∧ other.tools_list_changed = some true
          then some true else none) ∧
      result.prompts_list_changed =
        (if self.prompts_list_changed = some true ∧ other.prompts_list_changed = some true
          then some true else none) ∧
      result.resources_list_changed =
        (if self.resources_list_changed = some true ∧ other.resources_list_changed = some true
          then some true else none) ∧
      result.resource_subscriptions.map (·.val) =
        (match self.resource_subscriptions, other.resource_subscriptions with
          | some requested, some accepted =>
            let uris := requested.val.filter (fun uri => decide (uri ∈ accepted.val))
            if uris = [] then none else some uris
          | _, _ => none) ⦄ := by
  obtain ⟨t, p, r, s⟩ := self
  obtain ⟨t', p', r', s'⟩ := other
  simp only [intersection, core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_true, bind_ok,
    Proofs.Model.Subscriptions.ite_ok_pair_false, Proofs.Model.Subscriptions.ite_ok_false,
    uncurry_apply_pair, Proofs.Model.Subscriptions.then_some_true, core.option.Option.as_ref,
    Bool.and_eq_true, decide_eq_true_eq]
  rcases s with _ | a <;> rcases s' with _ | b
  · simp only [core.option.Option.and_then, core.option.Option.filter, bind_ok, WP.spec_ok,
      Option.map_none, and_self]
  · simp only [core.option.Option.and_then, core.option.Option.filter, bind_ok, WP.spec_ok,
      Option.map_none, and_self]
  · simp only [core.option.Option.and_then, core.option.Option.filter, bind_ok, WP.spec_ok,
      intersection.closure.Insts.CoreOpsFunctionFnOnceTupleShared2VecStringOptionVecString.call_once,
      core.option.Option.as_ref, core.option.Option.map, Option.map_none, and_self]
  · obtain ⟨v, hv, hval⟩ := Proofs.Model.Subscriptions.exists_accepted_uris_eq_ok
      (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b)
    simp only [core.option.Option.and_then, core.option.Option.filter, bind_ok,
      intersection.closure.Insts.CoreOpsFunctionFnOnceTupleShared2VecStringOptionVecString.call_once,
      core.option.Option.as_ref, core.option.Option.map,
      intersection.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared4VecStringVecString.call_once,
      hv, intersection.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2VecStringBool.call_once,
      alloc.vec.Vec.is_empty, bind_tc_ok]
    have hval' : v.val = a.val.filter (fun uri => decide (uri ∈ b.val)) := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using hval
    by_cases hne : a.val.filter (fun uri => decide (uri ∈ b.val)) = []
    · have hl : v.length = 0 := by
        rw [alloc.vec.Vec.length, hval', hne, List.length_nil]
      simp only [hl, hne, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, bind_ok, WP.spec_ok, Option.map_none, and_self]
    · have hl : ¬ v.length = 0 := by
        rw [alloc.vec.Vec.length, hval']
        exact fun h => hne (List.eq_nil_of_length_eq_zero h)
      simp only [hl, hne, decide_false, Bool.false_eq_true, not_false_eq_true, decide_true,
        ↓reduceIte, bind_ok, WP.spec_ok, Option.map_some, hval', and_self]

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::is_subset_of`** (Z04)

`true` exactly when (1) for each of the three flags, `self`'s flag is `Some(true)` only if
`other`'s is `Some(true)` (lines 2301–2307; patched 2318–2324, hunk S2: `!(accepted ==
Some(true)) || requested == Some(true)`; `None` and `Some(false)` alike, ZR6), and (2) if `self`'s
URI list is present, each of its URIs is in `other`'s list, which must then be present (lines
2308–2315: `is_none_or(|accepted| accepted.iter().all(|uri| other…is_some_and(|requested|
requested.contains(uri))))`; an absent or empty list of `self` passes, ZR5; membership only, ZR8)
(line 2316: `booleans_are_subset && resources_are_subset`). URI membership is `String` equality,
i.e. UTF-8 byte equality (a Lean `String` is a byte array with a validity proof; the model of
`PartialEq for String` is `ok (decide (a = b))`, trusted
`alloc.string.String.Insts.CoreCmpPartialEqString.eq`, `FunsExternal.lean` line 597;
`<[String]>::contains` is the library `List.anyM (eq x)`, `Aeneas/Std/SliceIter.lean` lines 42–44).
No premise. Placement: top-level, `Specs` (patch-16, hunk S2). -/
@[step]
theorem is_subset_of_spec (self other : model.SubscriptionFilter) :
    is_subset_of self other ⦃ (result : Bool) =>
      (result = true ↔
        (self.tools_list_changed = some true → other.tools_list_changed = some true) ∧
        (self.prompts_list_changed = some true → other.prompts_list_changed = some true) ∧
        (self.resources_list_changed = some true → other.resources_list_changed = some true) ∧
        ∀ accepted, self.resource_subscriptions = some accepted →
          ∀ uri ∈ accepted.val, ∃ requested, other.resource_subscriptions = some requested ∧
            uri ∈ requested.val) ⦄ := by
  obtain ⟨t, p, r, s⟩ := self
  obtain ⟨t', p', r', s'⟩ := other
  obtain ⟨n0, hn0⟩ := Proofs.External.Skill.exists_sliceIterAll_eq_ok
    is_subset_of.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairOptionBoolOptionBoolBool
    (fun pr => !decide (pr.1 = some true) || decide (pr.2 = some true)) ()
    (fun ⟨a, b⟩ => by
      simp only [
        is_subset_of.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairOptionBoolOptionBoolBool.call_mut,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_true, bind_ok, uncurry_apply_pair]
      by_cases ha : a = some true
      · simp only [ha, decide_true, ↓reduceIte, Bool.not_true, Bool.false_or]
      · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.true_or])
    [(t, t'), (p, p'), (r, r')]
  have hres : core.option.Option.is_none_or
      is_subset_of.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2VecStringBool s
      ⟨t', p', r', s'⟩ =
      ok (decide (∀ accepted, s = some accepted →
        ∀ uri ∈ accepted.val, ∃ requested, s' = some requested ∧ uri ∈ requested.val)) := by
    rcases s with _ | acc
    · simp only [core.option.Option.is_none_or, reduceCtorEq, false_imp_iff, implies_true,
        decide_true]
    · obtain ⟨n1, hn1⟩ := Proofs.External.Skill.exists_sliceIterAll_eq_ok
        is_subset_of.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared4StringBool
        (fun uri => decide (∃ requested, s' = some requested ∧ uri ∈ requested.val))
        ⟨t', p', r', s'⟩
        (fun uri => by
          rcases s' with _ | req
          · simp only [
              is_subset_of.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared4StringBool.call_mut,
              core.option.Option.as_ref, core.option.Option.is_some_and, bind_ok, reduceCtorEq,
              false_and, exists_false, decide_false]
          · simp only [
              is_subset_of.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared4StringBool.call_mut,
              core.option.Option.as_ref, core.option.Option.is_some_and, bind_ok,
              is_subset_of.closure_1.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared6VecStringBool.call_once,
              core.slice.Slice.contains_string_eq, alloc.vec.Vec.deref,
              Slice.from_val, Option.some.injEq, exists_eq_left'])
        acc.val
      simp only [core.option.Option.is_none_or,
        is_subset_of.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2VecStringBool.call_once,
        alloc.vec.Vec.deref, Slice.from_val, core.slice.Slice.iter,
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all, List.drop_zero,
        hn1, bind_ok, uncurry_apply_pair, Option.some.injEq, forall_eq', List.all_eq,
        decide_eq_true_eq]
  simp only [is_subset_of, lift, bind_ok, core.slice.Slice.iter,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all, Array.to_slice,
    Slice.from_val, Array.make_val, List.drop_zero, hn0, uncurry_apply_pair,
    core.option.Option.as_ref, hres, Proofs.Model.Subscriptions.ite_ok_false, WP.spec_ok,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, imp_iff_not_or, and_assoc]

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::supported_by`** (Z05)

Each flag is `Some(true)` exactly when `self`'s flag is `Some(true)` and the matching capability
is present with `list_changed = Some(true)`, otherwise `None` (lines 2322–2339; `tools`,
`prompts`, `resources` respectively; `x.bind (·.list_changed) = some true` says "`x` is
`Some(c)` with `c.list_changed = Some(true)`"; ZR6). The URI list is `self`'s list, unchanged
(`Clone` of `Option<Vec<String>>`), exactly when `capabilities.resources` is `Some(r)` with
`r.subscribe = Some(true)`, otherwise `None` (lines 2340–2345: `is_some_and(…subscribe ==
Some(true)).then(|| self.resource_subscriptions.clone()).flatten()`; ZR3, ZR7). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem supported_by_spec (self : model.SubscriptionFilter)
    (capabilities : model.capabilities.ServerCapabilities) :
    supported_by self capabilities ⦃ (result : model.SubscriptionFilter) =>
      result.tools_list_changed =
        (if self.tools_list_changed = some true ∧
            capabilities.tools.bind (·.list_changed) = some true
          then some true else none) ∧
      result.prompts_list_changed =
        (if self.prompts_list_changed = some true ∧
            capabilities.prompts.bind (·.list_changed) = some true
          then some true else none) ∧
      result.resources_list_changed =
        (if self.resources_list_changed = some true ∧
            capabilities.resources.bind (·.list_changed) = some true
          then some true else none) ∧
      result.resource_subscriptions =
        (if capabilities.resources.bind (·.subscribe) = some true
          then self.resource_subscriptions else none) ⦄ := by
  obtain ⟨t, p, r, s⟩ := self
  obtain ⟨c1, c2, c3, c4, cp, cr, ct⟩ := capabilities
  have h0 := fun o => core.option.Option.is_some_and_eq_some_true
    supported_by.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ToolsCapabilityBool o ()
    (·.list_changed)
    (fun x => core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_true x.list_changed)
  have h1 := fun o => core.option.Option.is_some_and_eq_some_true
    supported_by.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2PromptsCapabilityBool o ()
    (·.list_changed)
    (fun x => core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_true x.list_changed)
  have h2 := fun o => core.option.Option.is_some_and_eq_some_true
    supported_by.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ResourcesCapabilityBool o ()
    (·.list_changed)
    (fun x => core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_true x.list_changed)
  have h3 := fun o => core.option.Option.is_some_and_eq_some_true
    supported_by.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared2ResourcesCapabilityBool o ()
    (·.subscribe)
    (fun x => core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_true x.subscribe)
  have h4 := fun b => core.bool.Bool.then_eq
    supported_by.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionVecString b ⟨t, p, r, s⟩ s
    (core.option.Option.Insts.CoreCloneClone.clone_vec_string_eq s)
  simp only [supported_by, core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_true, bind_ok,
    core.option.Option.as_ref, h0, h1, h2, h3, Proofs.Model.Subscriptions.ite_ok_pair_false,
    uncurry_apply_pair, Proofs.Model.Subscriptions.then_some_true,
    h4,
    core.option.OptionOption.flatten_ite_some, Bool.and_eq_true, decide_eq_true_eq, WP.spec_ok,
    and_self]

end rmcp.model.SubscriptionFilter

namespace rmcp.model.SubscriptionFilterBuilder

/-! ## Z06–Z11: `SubscriptionFilterBuilder` (upstream lines 2357–2398) -/

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::tools_list_changed`** (Z06)

The builder with `filter.tools_list_changed := Some(true)`, every other field of the filter
unchanged (line 2360). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem tools_list_changed_spec (self : model.SubscriptionFilterBuilder) :
    tools_list_changed self ⦃ (result : model.SubscriptionFilterBuilder) =>
      result = { filter := { self.filter with tools_list_changed := some true } } ⦄ := by
  rw [tools_list_changed, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::prompts_list_changed`** (Z07)

The builder with `filter.prompts_list_changed := Some(true)`, every other field of the filter
unchanged (line 2366). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem prompts_list_changed_spec (self : model.SubscriptionFilterBuilder) :
    prompts_list_changed self ⦃ (result : model.SubscriptionFilterBuilder) =>
      result = { filter := { self.filter with prompts_list_changed := some true } } ⦄ := by
  rw [prompts_list_changed, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::resources_list_changed`** (Z08)

The builder with `filter.resources_list_changed := Some(true)`, every other field of the filter
unchanged (line 2372). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem resources_list_changed_spec (self : model.SubscriptionFilterBuilder) :
    resources_list_changed self ⦃ (result : model.SubscriptionFilterBuilder) =>
      result = { filter := { self.filter with resources_list_changed := some true } } ⦄ := by
  rw [resources_list_changed, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::resource_subscriptions`** (Z09)

The builder with `filter.resource_subscriptions := Some(strings)`, where `strings` are the items
of `uris` converted by the caller's `into()`, in iteration order, duplicates kept; any previous
list (also one built by `resource_subscription`) is replaced, and an empty iterator gives
`Some(vec![])` (line 2381: `Some(uris.into_iter().map(Into::into).collect())`; patched lines
2402–2406, hunk S3: `into_iter`, then `next` and `into` and `push` per item until `None`; ZR4, ZR9).
Every other field of the filter is unchanged.

Premises (caller code, human decision ZD2): `h_into_iter` (`uris.into_iter()` returns `it`),
`h_yields` (`it` yields `items` then `None`, `Defs.CodecState.IterYields`), `h_into` (each item
converts to the string at the same position). List size: `h_len` (`strings.length ≤ Usize.max`;
the Lean `Vec::push` bound, exactly the success condition of the pushes; every Rust value meets
it); the companions `resource_subscriptions_fail_into_iter`, `_fail_into`, `_fail_size` state the
failing cases.

Rust-level condition (human decisions ZD5, ZD5a, ZD5b and ZD5c, 2026-12-02), **not** a hypothesis
of this theorem: the theorem holds for the patched code (hunk S3) without it; the condition only
says when it also describes upstream, whose `collect` (line 2381), unlike hunk S3, calls the
iterator's `size_hint` (rust-src `nightly-2026-11-25` `alloc/src/vec/spec_from_iter_nested.rs`
lines 18–43 and 46–63, `alloc/src/vec/mod.rs` line 4345) and may consume it through
`fold`/`try_fold`. The condition: the caller's iterator is finite; its `size_hint` returns,
without side effect or panic, with a lower bound not exceeding the number of items still to be
yielded; and (ZD5b, amended by ZD5c) no impl, written outside the standard library, of an
unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`, `TrustedRandomAccess`,
`TrustedRandomAccessNoCoerce`, `TrustedStep`) applies to the caller's iterator or anything it is
built from (the std impls, e.g. of `vec::IntoIter`, `array::IntoIter`, `Map`, `Take`, are
allowed): std adapters such as `Map`, `Take`, `Zip` and `Range<A: TrustedStep>` inherit these
impls (`core/src/iter/traits/marker.rs` lines 116–118, `core/src/iter/range.rs` line 1350), and
the in-place `TrustedRandomAccess` path uses `size` and `__iterator_get_unchecked`
(`alloc/src/vec/in_place_collect.rs` lines 389–413).
Exception: a finite length whose `Vec<String>` would exceed `isize::MAX` bytes, announced by
`size_hint` (e.g. `repeat_n("a", usize::MAX)`), makes both forms fail, at different points
(upstream with "capacity overflow" before any item, `TrustedLen` path, or after the first item,
general path, `spec_from_iter_nested.rs` lines 24–30; the loop when memory runs out); capacity and
allocation are not modelled. Under ZD5c the specialised paths are reached only through std
iterators: a std `TrustedLen` iterator (e.g. `vec::IntoIter`, `array::IntoIter`, under `Map` or
`Take`; `fold`, exact `size_hint`), or a std `InPlaceIterable` chain (e.g. `vec::IntoIter`,
`binary_heap::IntoIter`, under `Filter`, `Take`, `Skip`, `Enumerate`, `Zip`) whose source item
type has the alignment of `String` and at least its size (in-place path, which does not allocate
from `size_hint`, `try_fold`, or for a `TrustedRandomAccessNoCoerce` chain such as
`vec::IntoIter<T0>` with `T0: Copy` `__iterator_get_unchecked` over `0..len`;
`alloc/src/vec/in_place_collect.rs` lines 168–190, 249–337, 375–386, 389–413). There the items
are those of `next`, in order, and the caller's `into` is called once per item, in order, so the
agreement holds there too.
Placement: top-level, `Specs` (patch-16, hunk S3). -/
@[step]
theorem resource_subscriptions_spec {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : model.SubscriptionFilterBuilder) (uris : T1)
    (it : Clause1_IntoIter) (items : List T0) (strings : List String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter uris = ok it)
    (h_yields : IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it items)
    (h_into :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) items strings)
    (h_len : strings.length ≤ Usize.max) :
    resource_subscriptions coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self
      uris ⦃ (result : model.SubscriptionFilterBuilder) =>
      ∃ v : alloc.vec.Vec String,
        result = { filter := { self.filter with resource_subscriptions := some v } } ∧
        v.val = strings ⦄ := by
  obtain ⟨v, hv, hval⟩ := Proofs.Model.Subscriptions.resource_subscriptions_loop_eq_ok
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst items it strings
    (alloc.vec.Vec.new String) h_yields h_into
    (by rw [Proofs.External.WP.vec_new_val, List.length_nil, Nat.zero_add]; exact h_len)
  rw [resource_subscriptions, h_into_iter, bind_ok, hv, bind_ok, WP.spec_ok]
  exact ⟨v, rfl, by rw [hval, Proofs.External.WP.vec_new_val, List.nil_append]⟩

/-- **Z09, failing `into_iter`**: if the caller's `uris.into_iter()` fails with `e`,
`resource_subscriptions` fails with `e` (line 2381; patched line 2403, the `for` loop's
`into_iter`, called first). Placement: top-level, `Specs`. -/
theorem resource_subscriptions_fail_into_iter {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : model.SubscriptionFilterBuilder) (uris : T1) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter uris = fail e) :
    resource_subscriptions coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self
      uris = fail e := by
  rw [resource_subscriptions, h_into_iter, bind_fail]

/-- **Z09, failing `into`**: if the iterator yields `pre ++ x :: post` (then `None`), the items
of `pre` convert to `pre_strings`, at most `Usize.max` of them, and the conversion of `x` fails
with `e`, then `resource_subscriptions` fails with `e`: the items are converted in order, each
before it is pushed (patched lines 2403–2405), so no item after `x` is converted. The iterator
premise covers the whole list, also the items after `x`, which Rust never requests
(unconditional caller-code premises, as for R15, lead decision 2026-11-25; a failing or diverging
`next` there is not covered).

Rust-level condition (human decisions ZD5, ZD5a, ZD5b and ZD5c, 2026-12-02), **not** a hypothesis
of this theorem: the theorem holds for the patched code (hunk S3) without it; the condition only
says when it also describes upstream, whose `collect` (line 2381), unlike hunk S3, calls the
iterator's `size_hint` (rust-src `nightly-2026-11-25` `alloc/src/vec/spec_from_iter_nested.rs`
lines 18–43 and 46–63, `alloc/src/vec/mod.rs` line 4345) and may consume it through
`fold`/`try_fold`. The condition: the caller's iterator is finite; its `size_hint` returns,
without side effect or panic, with a lower bound not exceeding the number of items still to be
yielded; and (ZD5b, amended by ZD5c) no impl, written outside the standard library, of an
unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`, `TrustedRandomAccess`,
`TrustedRandomAccessNoCoerce`, `TrustedStep`) applies to the caller's iterator or anything it is
built from (the std impls, e.g. of `vec::IntoIter`, `array::IntoIter`, `Map`, `Take`, are
allowed): std adapters such as `Map`, `Take`, `Zip` and `Range<A: TrustedStep>` inherit these
impls (`core/src/iter/traits/marker.rs` lines 116–118, `core/src/iter/range.rs` line 1350), and
the in-place `TrustedRandomAccess` path uses `size` and `__iterator_get_unchecked`
(`alloc/src/vec/in_place_collect.rs` lines 389–413).
Exception: a finite length whose `Vec<String>` would exceed `isize::MAX` bytes, announced by
`size_hint` (e.g. `repeat_n("a", usize::MAX)`), makes both forms fail, at different points
(upstream with "capacity overflow" before any item, `TrustedLen` path, or after the first item,
general path, `spec_from_iter_nested.rs` lines 24–30; the loop when memory runs out); capacity and
allocation are not modelled. Under ZD5c the specialised paths are reached only through std
iterators: a std `TrustedLen` iterator (e.g. `vec::IntoIter`, `array::IntoIter`, under `Map` or
`Take`; `fold`, exact `size_hint`), or a std `InPlaceIterable` chain (e.g. `vec::IntoIter`,
`binary_heap::IntoIter`, under `Filter`, `Take`, `Skip`, `Enumerate`, `Zip`) whose source item
type has the alignment of `String` and at least its size (in-place path, which does not allocate
from `size_hint`, `try_fold`, or for a `TrustedRandomAccessNoCoerce` chain such as
`vec::IntoIter<T0>` with `T0: Copy` `__iterator_get_unchecked` over `0..len`;
`alloc/src/vec/in_place_collect.rs` lines 168–190, 249–337, 375–386, 389–413). There the items
are those of `next`, in order, and the caller's `into` is called once per item, in order, so the
agreement holds there too.
Placement: top-level, `Specs`. -/
theorem resource_subscriptions_fail_into {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : model.SubscriptionFilterBuilder) (uris : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter uris = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length ≤ Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = fail e) :
    resource_subscriptions coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self
      uris = fail e := by
  rw [resource_subscriptions, h_into_iter, bind_ok,
    Proofs.Model.Subscriptions.resource_subscriptions_loop_eq_fail coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst x post e pre_strings.length h_len (Or.inl h_into_x)
      pre it pre_strings (alloc.vec.Vec.new String) h_yields h_into_pre
      (by rw [Proofs.External.WP.vec_new_val, List.length_nil, Nat.zero_add]),
    bind_fail]

/-- **Z09, too many items (Lean only)**: if the iterator yields `pre ++ x :: post` (then `None`),
the items of `pre` convert to `pre_strings` with exactly `Usize.max` elements, and `x` converts,
then the push of `x` fails with `maximumSizeExceeded` (the Aeneas `Vec::push` bound; patched line
2404). No Rust iterator yields that many strings into a `Vec` (capacity overflow comes first, not
modelled). The iterator premise covers the whole list, also the items after `x`
(unconditional caller-code premises, as for R15, lead decision 2026-11-25).

Rust-level condition (human decisions ZD5, ZD5a, ZD5b and ZD5c, 2026-12-02), **not** a hypothesis
of this theorem: the theorem holds for the patched code (hunk S3) without it; the condition only
says when it also describes upstream, whose `collect` (line 2381), unlike hunk S3, calls the
iterator's `size_hint` (rust-src `nightly-2026-11-25` `alloc/src/vec/spec_from_iter_nested.rs`
lines 18–43 and 46–63, `alloc/src/vec/mod.rs` line 4345) and may consume it through
`fold`/`try_fold`. The condition: the caller's iterator is finite; its `size_hint` returns,
without side effect or panic, with a lower bound not exceeding the number of items still to be
yielded; and (ZD5b, amended by ZD5c) no impl, written outside the standard library, of an
unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`, `TrustedRandomAccess`,
`TrustedRandomAccessNoCoerce`, `TrustedStep`) applies to the caller's iterator or anything it is
built from (the std impls, e.g. of `vec::IntoIter`, `array::IntoIter`, `Map`, `Take`, are
allowed): std adapters such as `Map`, `Take`, `Zip` and `Range<A: TrustedStep>` inherit these
impls (`core/src/iter/traits/marker.rs` lines 116–118, `core/src/iter/range.rs` line 1350), and
the in-place `TrustedRandomAccess` path uses `size` and `__iterator_get_unchecked`
(`alloc/src/vec/in_place_collect.rs` lines 389–413).
Exception: a finite length whose `Vec<String>` would exceed `isize::MAX` bytes, announced by
`size_hint` (e.g. `repeat_n("a", usize::MAX)`), makes both forms fail, at different points
(upstream with "capacity overflow" before any item, `TrustedLen` path, or after the first item,
general path, `spec_from_iter_nested.rs` lines 24–30; the loop when memory runs out); capacity and
allocation are not modelled. Under ZD5c the specialised paths are reached only through std
iterators: a std `TrustedLen` iterator (e.g. `vec::IntoIter`, `array::IntoIter`, under `Map` or
`Take`; `fold`, exact `size_hint`), or a std `InPlaceIterable` chain (e.g. `vec::IntoIter`,
`binary_heap::IntoIter`, under `Filter`, `Take`, `Skip`, `Enumerate`, `Zip`) whose source item
type has the alignment of `String` and at least its size (in-place path, which does not allocate
from `size_hint`, `try_fold`, or for a `TrustedRandomAccessNoCoerce` chain such as
`vec::IntoIter<T0>` with `T0: Copy` `__iterator_get_unchecked` over `0..len`;
`alloc/src/vec/in_place_collect.rs` lines 168–190, 249–337, 375–386, 389–413). There the items
are those of `next`, in order, and the caller's `into` is called once per item, in order, so the
agreement holds there too.
Placement: top-level, `Specs`. -/
theorem resource_subscriptions_fail_size {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : model.SubscriptionFilterBuilder) (uris : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (s : String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter uris = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length = Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = ok s) :
    resource_subscriptions coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self
      uris = fail .maximumSizeExceeded := by
  rw [resource_subscriptions, h_into_iter, bind_ok,
    Proofs.Model.Subscriptions.resource_subscriptions_loop_eq_fail coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst x post .maximumSizeExceeded pre_strings.length
      (Nat.le_of_eq h_len) (Or.inr ⟨⟨s, h_into_x⟩, h_len, rfl⟩)
      pre it pre_strings (alloc.vec.Vec.new String) h_yields h_into_pre
      (by rw [Proofs.External.WP.vec_new_val, List.length_nil, Nat.zero_add]),
    bind_fail]

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::resource_subscription`** (Z10)

The builder whose URI list is the previous list (an absent list read as empty,
`get_or_insert_default`, line 2389) with `uri.into()` appended (`push`, line 2390), as
`Some(…)`; duplicates kept (ZR9); every other field of the filter unchanged. Order: the list is
created first (line 2389), then `uri` is converted, then pushed.

Premises: caller code (`h_into`: `uri.into()` returns `uri_string`), list size (`h_len`: an
existing list has fewer than `Usize.max` URIs; the Lean `Vec::push` bound, exactly the success
condition; every Rust value meets it). Companions `resource_subscription_fail_into`, `_fail_size`.
Placement: top-level, `Specs`. -/
@[step]
theorem resource_subscription_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.SubscriptionFilterBuilder) (uri : T0) (uri_string : String)
    (h_into : coreconvertIntoT0StringInst.into uri = ok uri_string)
    (h_len : ∀ v, self.filter.resource_subscriptions = some v → v.val.length < Usize.max) :
    resource_subscription coreconvertIntoT0StringInst self uri ⦃
      (result : model.SubscriptionFilterBuilder) =>
      ∃ v : alloc.vec.Vec String,
        result = { filter := { self.filter with resource_subscriptions := some v } } ∧
        v.val =
          (match self.filter.resource_subscriptions with
            | none => []
            | some old => old.val) ++ [uri_string] ⦄ := by
  obtain ⟨⟨t, p, r, s⟩⟩ := self
  rcases s with _ | old
  · have h0 : (alloc.vec.Vec.new String).val.length < Usize.max := by
      rw [Proofs.External.WP.vec_new_val, List.length_nil]
      exact Proofs.Model.Subscriptions.usize_max_pos
    simp only [resource_subscription, core.option.Option.get_or_insert_default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      bind_ok, uncurry_apply_pair, h_into,
      Proofs.External.WP.push_eq_ok (alloc.vec.Vec.new String) uri_string h0, WP.spec_ok]
    exact ⟨_, rfl, by rw [alloc.vec.Vec.from_val, Proofs.External.WP.vec_new_val]⟩
  · simp only [resource_subscription, core.option.Option.get_or_insert_default, bind_ok,
      uncurry_apply_pair, h_into,
      Proofs.External.WP.push_eq_ok old uri_string (h_len old rfl), WP.spec_ok]
    exact ⟨_, rfl, alloc.vec.Vec.from_val _ _⟩

/-- **Z10, failing conversion**: if the caller's `uri.into()` fails with `e`,
`resource_subscription` fails with `e` (line 2390; `get_or_insert_default` before it cannot fail
in the model). No other premise. Placement: top-level, `Specs`. -/
theorem resource_subscription_fail_into {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.SubscriptionFilterBuilder) (uri : T0) (e : Error)
    (h_into : coreconvertIntoT0StringInst.into uri = fail e) :
    resource_subscription coreconvertIntoT0StringInst self uri = fail e := by
  obtain ⟨⟨t, p, r, s⟩⟩ := self
  rcases s with _ | old
  · simp only [resource_subscription, core.option.Option.get_or_insert_default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      bind_ok, uncurry_apply_pair, h_into, bind_fail]
  · simp only [resource_subscription, core.option.Option.get_or_insert_default, bind_ok,
      uncurry_apply_pair, h_into, bind_fail]

/-- **Z10, full list (Lean only)**: if the list already has `Usize.max` URIs and `uri` converts,
the push fails with `maximumSizeExceeded` (the Aeneas `Vec::push` bound, line 2390). No Rust
`Vec<String>` has that many elements. With `resource_subscription_spec` and
`resource_subscription_fail_into` this covers every input whose conversion returns. Placement:
top-level, `Specs`. -/
theorem resource_subscription_fail_size {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.SubscriptionFilterBuilder) (uri : T0) (uri_string : String)
    (v : alloc.vec.Vec String)
    (h_list : self.filter.resource_subscriptions = some v)
    (h_len : v.val.length = Usize.max)
    (h_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    resource_subscription coreconvertIntoT0StringInst self uri = fail .maximumSizeExceeded := by
  obtain ⟨⟨t, p, r, s⟩⟩ := self
  cases h_list
  simp only [resource_subscription, core.option.Option.get_or_insert_default, bind_ok,
    uncurry_apply_pair, h_into,
    Proofs.External.WP.push_eq_fail v uri_string (by rw [h_len]; exact Nat.lt_irrefl _),
    bind_fail]

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::build`** (Z11)

The stored filter, unchanged (line 2396). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem build_spec (self : model.SubscriptionFilterBuilder) :
    build self ⦃ (result : model.SubscriptionFilter) =>
      result = self.filter ⦄ := by
  rw [build, WP.spec_ok]

end rmcp.model.SubscriptionFilterBuilder

namespace rmcp.model.SubscriptionsListenRequestParams

/-! ## Z12, Z13: `SubscriptionsListenRequestParams` (upstream lines 2443–2457) -/

/-- **Spec theorem for `rmcp::model::SubscriptionsListenRequestParams::new`** (Z12)

`{meta: None, notifications}`, the filter unchanged (lines 2446–2449; ZR10). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (notifications : model.SubscriptionFilter) :
    new notifications ⦃ (result : model.SubscriptionsListenRequestParams) =>
      result = { «meta» := none, notifications } ⦄ := by
  rw [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SubscriptionsListenRequestParams::with_meta`** (Z13)

`meta := Some(meta)`, replacing a previous value, `notifications` unchanged (line 2454). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.SubscriptionsListenRequestParams)
    («meta» : model.meta.RequestMetaObject) :
    with_meta self «meta» ⦃ (result : model.SubscriptionsListenRequestParams) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  rw [with_meta, WP.spec_ok]

end rmcp.model.SubscriptionsListenRequestParams

namespace rmcp.model.SubscriptionFilter

/-! ## Compositions (all of top-level functions; `Specs`) -/

/-- **`builder().build()` is `new()`** (Z11 ∘ Z02 against Z01): the same `Result`, the filter
with every field `None` (lines 2262, 2267, 2396; both through the derived `Default`, lines 2240,
2351). No premise. -/
theorem builder_build_eq_new :
    (do let b ← builder; SubscriptionFilterBuilder.build b) = new := by
  simp only [builder, model.SubscriptionFilterBuilder.Insts.CoreDefaultDefault.default, new,
    SubscriptionFilterBuilder.build, Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, bind_ok]

/-- **`is_subset_of` is reflexive** (Z04): `a.is_subset_of(&a)` is `true` for every filter `a`
(each `Some(true)` flag of `a` is one of `a`; each URI of `a`'s list is in `a`'s list). No
premise. -/
theorem is_subset_of_refl (a : model.SubscriptionFilter) :
    is_subset_of a a = ok true := by
  obtain ⟨x, hx, hix⟩ := Proofs.External.WP.exists_ok_of_spec (is_subset_of_spec a a)
  rw [hx, hix.2 ⟨id, id, id, fun acc h uri hu => ⟨acc, h, hu⟩⟩]

/-- **`is_subset_of` is transitive** (Z04): if `a.is_subset_of(&b)` and `b.is_subset_of(&c)` are
`true`, so is `a.is_subset_of(&c)`. Premise: the two successful calls (the statement covers only
those; `is_subset_of_spec` shows that every call succeeds). -/
theorem is_subset_of_trans (a b c : model.SubscriptionFilter)
    (h_ab : is_subset_of a b = ok true) (h_bc : is_subset_of b c = ok true) :
    is_subset_of a c = ok true := by
  obtain ⟨x, hx, hix⟩ := Proofs.External.WP.exists_ok_of_spec (is_subset_of_spec a b)
  obtain ⟨y, hy, hiy⟩ := Proofs.External.WP.exists_ok_of_spec (is_subset_of_spec b c)
  obtain ⟨z, hz, hiz⟩ := Proofs.External.WP.exists_ok_of_spec (is_subset_of_spec a c)
  rw [hx, ok.injEq] at h_ab
  rw [hy, ok.injEq] at h_bc
  obtain ⟨ht1, hp1, hr1, hs1⟩ := hix.1 h_ab
  obtain ⟨ht2, hp2, hr2, hs2⟩ := hiy.1 h_bc
  rw [hz, hiz.2 ⟨ht2 ∘ ht1, hp2 ∘ hp1, hr2 ∘ hr1, fun acc h uri hu => ?_⟩]
  obtain ⟨req, hreq, hu'⟩ := hs1 acc h uri hu
  exact hs2 req hreq uri hu'

/-- **The intersection is a subset of its left argument** (Z04 ∘ Z03): for all filters `a`, `b`,
`a.intersection(&b).is_subset_of(&a)` is `true`, also for `Some(false)` flags and empty lists
(ZR2, ZR6). No premise. -/
theorem intersection_is_subset_of_left (a b : model.SubscriptionFilter) :
    (do let r ← intersection a b; is_subset_of r a) = ok true := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := Proofs.External.WP.exists_ok_of_spec (intersection_spec a b)
  obtain ⟨z, hz, hiz⟩ := Proofs.External.WP.exists_ok_of_spec (is_subset_of_spec r a)
  rw [hr, bind_ok, hz, hiz.2]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun acc hacc uri hu =>
    (Proofs.Model.Subscriptions.mem_of_map_val_eq_match h4 acc hacc uri hu).1⟩
  · rw [h1, Proofs.Model.Subscriptions.ite_eq_some_true_iff] at h
    exact h.1
  · rw [h2, Proofs.Model.Subscriptions.ite_eq_some_true_iff] at h
    exact h.1
  · rw [h3, Proofs.Model.Subscriptions.ite_eq_some_true_iff] at h
    exact h.1

/-- **The intersection is a subset of its right argument** (Z04 ∘ Z03): for all filters `a`, `b`,
`a.intersection(&b).is_subset_of(&b)` is `true` (although the URI list follows `a`'s order and
multiplicity, ZR1, ZR8). No premise. -/
theorem intersection_is_subset_of_right (a b : model.SubscriptionFilter) :
    (do let r ← intersection a b; is_subset_of r b) = ok true := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := Proofs.External.WP.exists_ok_of_spec (intersection_spec a b)
  obtain ⟨z, hz, hiz⟩ := Proofs.External.WP.exists_ok_of_spec (is_subset_of_spec r b)
  rw [hr, bind_ok, hz, hiz.2]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun acc hacc uri hu =>
    (Proofs.Model.Subscriptions.mem_of_map_val_eq_match h4 acc hacc uri hu).2⟩
  · rw [h1, Proofs.Model.Subscriptions.ite_eq_some_true_iff] at h
    exact h.2
  · rw [h2, Proofs.Model.Subscriptions.ite_eq_some_true_iff] at h
    exact h.2
  · rw [h3, Proofs.Model.Subscriptions.ite_eq_some_true_iff] at h
    exact h.2

/-- **`supported_by` gives a subset** (Z04 ∘ Z05): for every filter `a` and capabilities `c`,
`a.supported_by(&c).is_subset_of(&a)` is `true`. No premise. -/
theorem supported_by_is_subset_of (a : model.SubscriptionFilter)
    (capabilities : model.capabilities.ServerCapabilities) :
    (do let r ← supported_by a capabilities; is_subset_of r a) = ok true := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ :=
    Proofs.External.WP.exists_ok_of_spec (supported_by_spec a capabilities)
  obtain ⟨z, hz, hiz⟩ := Proofs.External.WP.exists_ok_of_spec (is_subset_of_spec r a)
  rw [hr, bind_ok, hz, hiz.2]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun acc hacc uri hu => ⟨acc, ?_, hu⟩⟩
  · rw [h1, Proofs.Model.Subscriptions.ite_eq_some_true_iff] at h
    exact h.1
  · rw [h2, Proofs.Model.Subscriptions.ite_eq_some_true_iff] at h
    exact h.1
  · rw [h3, Proofs.Model.Subscriptions.ite_eq_some_true_iff] at h
    exact h.1
  · rw [h4] at hacc
    split at hacc
    · exact hacc
    · exact nomatch hacc

/-- **`supported_by` is idempotent** (Z05 ∘ Z05): `a.supported_by(&c).supported_by(&c)` is
`a.supported_by(&c)`, the same `Result`, for every filter `a` and capabilities `c`. No
premise. -/
theorem supported_by_supported_by (a : model.SubscriptionFilter)
    (capabilities : model.capabilities.ServerCapabilities) :
    (do let r ← supported_by a capabilities; supported_by r capabilities) =
      supported_by a capabilities := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ :=
    Proofs.External.WP.exists_ok_of_spec (supported_by_spec a capabilities)
  obtain ⟨r', hr', h1', h2', h3', h4'⟩ :=
    Proofs.External.WP.exists_ok_of_spec (supported_by_spec r capabilities)
  rw [hr, bind_ok, hr']
  obtain ⟨t, p, rl, s⟩ := r
  obtain ⟨t', p', rl', s'⟩ := r'
  dsimp only at h1 h2 h3 h4 h1' h2' h3' h4'
  simp only [h1, h2, h3, h4, Proofs.Model.Subscriptions.ite_eq_some_true_iff, and_assoc,
    and_self] at h1' h2' h3' h4'
  subst h1' h2' h3' h4' h1 h2 h3 h4
  by_cases hs : capabilities.resources.bind (·.subscribe) = some true
  · simp only [hs, ↓reduceIte]
  · simp only [hs, ↓reduceIte]

/-- **The `subscriptions/listen` pipeline accepts only requested and advertised categories**
(Z03, Z04, Z05): with `advertised = requested.supported_by(&capabilities)`, `handler_accepted =
requested.intersection(&candidate)` and `accepted = handler_accepted.intersection(&advertised)`
(the computation of `handler/server.rs` lines 189–191), both `accepted.is_subset_of(&requested)`
(the client's check, `service/client.rs` line 1349) and `accepted.is_subset_of(&advertised)` are
`true`, for every `requested`, `candidate` (the handler's `accepted_subscription_filter` result)
and `capabilities`. It does not cover the serialization of `accepted` between server and client.
No premise. -/
theorem listen_accepted_is_subset_of (requested candidate : model.SubscriptionFilter)
    (capabilities : model.capabilities.ServerCapabilities) :
    (do
      let advertised ← supported_by requested capabilities
      let handler_accepted ← intersection requested candidate
      let accepted ← intersection handler_accepted advertised
      let to_requested ← is_subset_of accepted requested
      let to_advertised ← is_subset_of accepted advertised
      ok (to_requested, to_advertised)) = ok (true, true) := by
  obtain ⟨adv, hadv, -⟩ :=
    Proofs.External.WP.exists_ok_of_spec (supported_by_spec requested capabilities)
  obtain ⟨ha, hha, -⟩ :=
    Proofs.External.WP.exists_ok_of_spec (intersection_spec requested candidate)
  obtain ⟨acc, hacc, -⟩ := Proofs.External.WP.exists_ok_of_spec (intersection_spec ha adv)
  have h1 := intersection_is_subset_of_left ha adv
  rw [hacc, bind_ok] at h1
  have h2 := intersection_is_subset_of_left requested candidate
  rw [hha, bind_ok] at h2
  have h3 := intersection_is_subset_of_right ha adv
  rw [hacc, bind_ok] at h3
  rw [hadv, bind_ok, hha, bind_ok, hacc, bind_ok, is_subset_of_trans acc ha requested h1 h2,
    bind_ok, h3, bind_ok]

end rmcp.model.SubscriptionFilter
