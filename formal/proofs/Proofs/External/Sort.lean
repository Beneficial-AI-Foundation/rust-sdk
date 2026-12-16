/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.FunsExternal
public import Proofs.External.ElicitationSchema
public import Proofs.External.Skill

@[expose] public section

/-!
# Laws of the model of `slice::sort_by`

`ExtModel.sortBy`, the insertion sort by which `formal/trusted/Rmcp/FunsExternal.lean` models
`<[T]>::sort_by`, with a comparator closure that keeps its state and compares a byte key of the
elements by `ExtModel.bytesCmp`: the result is a permutation of the input, sorted by that key
(`exists_sortBy_eq_ok`; `exists_sortByInsert_eq_ok` is the insertion step). Generic in the element
type, the key and the closure. The order laws of `ExtModel.bytesLt` are those of
`Proofs.External.Skill` (`bytesLt_asymm`, `bytesLt_eq_false_trans`) and
`Proofs.External.ElicitationSchema` (`bytesCmp_eq_lt_iff`). Used by the `list_all` proofs of
`ToolRouter` and `PromptRouter` (`Proofs.Handler.Server.Router.{Tool, Prompt}`); moved from the
latter on 2026-12-16, not restated.
-/

open Aeneas Aeneas.Std Result
open Proofs.External.ElicitationSchema (bytesCmp_eq_lt_iff)
open Proofs.External.Skill (bytesLt_asymm bytesLt_eq_false_trans)

namespace Proofs.External.Sort

variable {T F : Type} (inst : core.ops.function.FnMut F (T × T) Ordering) (c : F)
  (key : T → List U8) (p : T → Prop)
  (hcmp : ∀ a b, p a → p b → inst.call_mut c (a, b) = ok (ExtModel.bytesCmp (key a) (key b), c))

include hcmp

/-- `ExtModel.sortByInsert` with a comparator that compares the byte key `key` (on elements
satisfying `p`: some comparators need a premise, as `NameFits` for that of `ToolRouter`) inserts
into a sorted list. -/
theorem exists_sortByInsert_eq_ok (x : T) (hx : p x) : ∀ l : List T, (∀ t ∈ l, p t) →
    l.Pairwise (fun a b => ExtModel.bytesLt (key b) (key a) = false) →
    ∃ r, ExtModel.sortByInsert inst c x l = ok (r, c) ∧ r.Perm (x :: l) ∧
      r.Pairwise fun a b => ExtModel.bytesLt (key b) (key a) = false
  | [], _, _ => ⟨[x], rfl, List.Perm.refl _, List.pairwise_singleton _ _⟩
  | y :: l, hl, hs => by
    have hs' := List.pairwise_cons.1 hs
    simp only [ExtModel.sortByInsert, hcmp y x (hl y List.mem_cons_self) hx, bind_ok,
      uncurry_apply_pair]
    by_cases hlt : ExtModel.bytesLt (key y) (key x) = true
    · obtain ⟨r, hr, hp, hpw⟩ := exists_sortByInsert_eq_ok x hx l
        (fun t ht => hl t (List.mem_cons_of_mem _ ht)) hs'.2
      rw [(bytesCmp_eq_lt_iff _ _).2 hlt]
      refine ⟨y :: r, by simp only [hr, bind_ok, uncurry_apply_pair],
        (hp.cons y).trans (List.Perm.swap x y l), List.pairwise_cons.2 ⟨fun z hz => ?_, hpw⟩⟩
      rcases List.mem_cons.1 (hp.subset hz) with rfl | hz
      · exact bytesLt_asymm hlt
      · exact hs'.1 z hz
    · have hge := Bool.eq_false_iff.2 hlt
      refine ⟨x :: y :: l, ?_, List.Perm.refl _, List.pairwise_cons.2 ⟨fun z hz => ?_, hs⟩⟩
      · cases hc : ExtModel.bytesCmp (key y) (key x) with
        | lt => exact absurd ((bytesCmp_eq_lt_iff _ _).1 hc) hlt
        | eq | gt => rfl
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hge
        · exact bytesLt_eq_false_trans (hs'.1 z hz) hge

/-- `ExtModel.sortBy` with a comparator that compares the byte key `key` (on elements satisfying
`p`): a permutation sorted by that key. -/
theorem exists_sortBy_eq_ok : ∀ l : List T, (∀ t ∈ l, p t) →
    ∃ r, ExtModel.sortBy inst c l = ok (r, c) ∧ r.Perm l ∧
      r.Pairwise fun a b => ExtModel.bytesLt (key b) (key a) = false
  | [], _ => ⟨[], rfl, List.Perm.refl _, List.Pairwise.nil⟩
  | x :: l, hl => by
    obtain ⟨s, hs, hp, hpw⟩ := exists_sortBy_eq_ok l fun t ht => hl t (List.mem_cons_of_mem _ ht)
    obtain ⟨r, hr, hp', hpw'⟩ := exists_sortByInsert_eq_ok inst c key p hcmp x
      (hl x List.mem_cons_self) s (fun t ht => hl t (List.mem_cons_of_mem _ (hp.subset ht))) hpw
    exact ⟨r, by simp only [ExtModel.sortBy, hs, bind_ok, uncurry_apply_pair, hr],
      hp'.trans (hp.cons x), hpw'⟩

end Proofs.External.Sort
