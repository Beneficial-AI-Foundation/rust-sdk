/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.FunsExternal
public import Proofs.External.Iter
public import Proofs.External.String
public import Proofs.External.WP
-- module system: `next_eq_none`/`next_eq_some` unfold `IteratorIntoIter.next`, not exposed by
-- Aeneas
import all Aeneas.Std.Alloc.Vec.IntoIter

@[expose] public section

/-!
# Equation lemmas for vector iterators, `Iterator::any`, `Vec::retain` and `?` on `Result`

Rewrite lemmas, for loop proofs, about functions of the Aeneas library and the models of
`formal/trusted/Rmcp/FunsExternal.lean`, general in the element type: `vec::IntoIter::next` on
an exhausted iterator and on one with items `x :: l` (`Aeneas/Std/Alloc/Vec/IntoIter.lean`); the
default `Iterator::any` over a `vec::IntoIter` with a closure that keeps its state and computes a
function of the item (the reviewed model `core.iter.traits.iterator.Iterator.any.default`);
collecting a slice iterator into a `Vec` (`alloc.vec.FromIteratorVec.iterToList`); the decisions
and the kept elements of the model of `Vec::retain` (`ExtModel.retainDecisions`,
`ExtModel.keptElements`) for such a closure; `FromResidual::from_residual` of `Result` on an
`Err` with the identity `From`; and the success case of the `String` deref model as an equation.
Added with the sampling API of `model.rs` (O01–O45, `Proofs/Model/Sampling.lean`); `<[T]>::first`
of a vector's deref (`core.slice.Slice.first_vec_deref`) with the tool-call API (D01–D11,
`Proofs/Model/ToolCall.lean`).
-/

open Aeneas Aeneas.Std Result

/-- `vec::IntoIter::next` on an exhausted iterator returns `None` and the iterator unchanged. -/
theorem alloc.vec.into_iter.IteratorIntoIter.next_eq_none {T : Type}
    (it : alloc.vec.into_iter.IntoIter T) (h : (it : alloc.vec.Vec T).val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i h'; simp_all

/-- `vec::IntoIter::next` on an iterator with items `x :: l` returns `x` and an iterator with
items `l`. -/
theorem alloc.vec.into_iter.IteratorIntoIter.next_eq_some {T : Type}
    (it : alloc.vec.into_iter.IntoIter T) (x : T) (l : List T)
    (h : (it : alloc.vec.Vec T).val = x :: l) :
    ∃ it' : alloc.vec.into_iter.IntoIter T,
      alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, it') ∧
        (it' : alloc.vec.Vec T).val = l := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i h'; simp_all
  · rename_i hd tl h'
    rw [h] at h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h'
    exact ⟨_, rfl, alloc.vec.Vec.from_val _ _⟩

/-- The default `Iterator::any` on a `vec::IntoIter` with items `l`, for a closure whose call
returns `g x` on each item `x`, returns `l.any g`. -/
theorem core.iter.traits.iterator.Iterator.any.default_eq_ok {T F : Type}
    (inst : core.ops.function.FnMut F T Bool) (g : T → Bool)
    (hg : ∀ f x, ∃ f', inst.call_mut f x = ok (g x, f')) :
    ∀ (l : List T) (it : alloc.vec.into_iter.IntoIter T) (f : F),
      (it : alloc.vec.Vec T).val = l →
      ∃ it', core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorVecIntoIter T) inst it f = ok (l.any g, it')
  | [], it, f, h => by
    refine ⟨it, ?_⟩
    unfold core.iter.traits.iterator.Iterator.any.default
    rw [loop]
    simp [alloc.vec.into_iter.IteratorIntoIter.next_eq_none it h]
  | x :: l, it, f, h => by
    obtain ⟨it1, h1, h1v⟩ := alloc.vec.into_iter.IteratorIntoIter.next_eq_some it x l h
    obtain ⟨f1, hf1⟩ := hg f x
    unfold core.iter.traits.iterator.Iterator.any.default
    rw [loop]
    cases hgx : g x
    · obtain ⟨it2, h2⟩ := default_eq_ok inst g hg l it1 f1 h1v
      refine ⟨it2, ?_⟩
      simp [h1, hf1, hgx]
      exact h2
    · exact ⟨it1, by simp [h1, hf1, hgx]⟩

/-- Collecting a slice iterator at index `i` onto the reversed accumulator `acc` gives
`acc.reverse` followed by the elements of the slice from index `i`. -/
theorem alloc.vec.FromIteratorVec.iterToList_sliceIter {T : Type} (s : Slice T) :
    ∀ (n i : Nat) (acc : List T), s.val.length - i = n →
      alloc.vec.FromIteratorVec.iterToList (core.iter.traits.iterator.IteratorSliceIter T)
        (⟨s, i⟩ : core.slice.iter.Iter T) acc = ok (acc.reverse ++ s.val.drop i)
  | 0, i, acc, hn => by
    have hge : s.val.length ≤ i := by omega
    rw [alloc.vec.FromIteratorVec.iterToList]
    simp [core.slice.iter.IteratorSliceIter.next_eq_none_of_le s i hge,
      List.drop_eq_nil_of_le hge]
  | n + 1, i, acc, hn => by
    have hlt : i < s.val.length := by omega
    rw [alloc.vec.FromIteratorVec.iterToList]
    have hnext : (core.iter.traits.iterator.IteratorSliceIter T).next ⟨s, i⟩ =
        ok (some s.val[i], ⟨s, i + 1⟩) :=
      core.slice.iter.IteratorSliceIter.next_eq_some_of_lt s i hlt
    rw [hnext, bind_ok]
    show alloc.vec.FromIteratorVec.iterToList _ _ _ = _
    rw [iterToList_sliceIter s n (i + 1) _ (by omega), List.drop_eq_getElem_cons hlt]
    simp

/-- The decisions of the `Vec::retain` model for a closure that keeps its state `f` and decides
`p x` on each element `x` are `l.map p`. -/
theorem ExtModel.retainDecisions_eq_map {T F : Type} (inst : core.ops.function.FnMut F T Bool)
    (f : F) (p : T → Bool) (hp : ∀ x, inst.call_mut f x = ok (p x, f)) :
    ∀ l : List T, ExtModel.retainDecisions inst l f = ok (l.map p)
  | [] => rfl
  | x :: l => by
    rw [ExtModel.retainDecisions, hp, bind_ok]
    simp [retainDecisions_eq_map inst f p hp l]

/-- The elements kept on the decisions `l.map p` are `l.filter p`. -/
theorem ExtModel.keptElements_map {T : Type} (p : T → Bool) :
    ∀ l : List T, ExtModel.keptElements l (l.map p) = l.filter p
  | [] => rfl
  | x :: l => by
    have ih := keptElements_map p l
    unfold ExtModel.keptElements at ih ⊢
    cases hx : p x <;> simp [hx, ih]

/-- `?` on `Err e` with the identity `From` returns `Err e`. -/
theorem core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_err {T E : Type}
    (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = Aeneas.Std.Result.ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- The `String` deref model succeeds on a string of at most `usize::MAX` UTF-8 bytes, with its
bytes (an equation form of `deref_spec`). -/
theorem alloc.string.String.Insts.CoreOpsDerefDerefStr.exists_deref_eq_ok {s : String}
    (h : s.utf8ByteSize ≤ Usize.max) :
    ∃ t : Str, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok t ∧
      t.val = ExtModel.utf8 s :=
  Proofs.External.WP.exists_ok_of_spec
    (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec s h)

/-- `<[T]>::first` of the deref of a `Vec` is the head of the vector's list. Added with the
tool-call API of `model.rs` (D07 `CallToolResult::into_typed`, `Proofs/Model/ToolCall.lean`). -/
theorem core.slice.Slice.first_vec_deref {T : Type} (v : alloc.vec.Vec T) :
    core.slice.Slice.first (alloc.vec.Vec.deref v) = ok v.val.head? := by
  unfold core.slice.Slice.first alloc.vec.Vec.deref
  rw [Slice.from_val]
  cases v.val <;> rfl
