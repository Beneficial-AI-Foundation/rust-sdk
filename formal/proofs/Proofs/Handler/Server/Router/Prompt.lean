/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.External.String
public import Proofs.External.Std
public import Proofs.External.Skill
public import Proofs.External.ElicitationSchema
public import Proofs.Model.Initialization
public import Proofs.Handler.Server.Router.Tool

@[expose] public section

/-!
# Spec theorems for `handler/server/router/prompt.rs` (PRR01–PRR12)

The 15 statements of the `PromptRouter` cycle (`PromptRoute::name`, the identity `IntoPromptRoute`
of `PromptRoute` and the registration API of `PromptRouter<S>`, with the order-free companions of
`merge`, `Add` and `AddAssign`), signed off by the spec owner (Hoang Le Truong) on 2026-12-16 with
their theorem docstrings (decision PRRD8; the draft `formal/specs/Drafts/PromptRouter.lean` at
`2cb8d8d`, removed at incorporation), copied from it byte for byte (checked mechanically). PRR01,
PRR02, PRR05, PRR06 and PRR12 are `ORIGINAL`, the others `patch-26`. The 12 top-level statements are
restated in `formal/specs/Specs/Handler/Server/Router/Prompt.lean`, whose module docstring is the
one their docstrings refer to, the 3 internal ones (PRR03, PRR04 and its companion) in
`formal/proofs/Proofs/Internal/Handler/Server/Router/Prompt.lean`. Definitions:
`Defs.PromptRouter` (`formal/specs/Defs/PromptRouter.lean`). A bare line number is a line of
`crates/rmcp/src/handler/server/router/prompt.rs` at upstream `7caec76`; "patched" lines are those
of the copy with translation patches 01–26, the `Source:` lines of `Rmcp/Funs.lean`.

Proved by unfolding the translated bodies over the external models. The laws of `HashMap::{insert,
contains_key, remove}` on maps with `Cow<'static, str>` keys (`insert_cow_eq`,
`contains_key_cow_eq`, `remove_cow_eq`) are generic in the value type; they rest on the
association-list laws of `Proofs.External.Std` and on the `Cow` lemmas `deref_eq`, `cow_eq_eq`,
`find_str` and `isSome_find?_map` of `Proofs.Handler.Server.Router.Tool`. `add_route_eq` gives
`add_route` as a permutation of `insertRoute`, which keeps the keys fitting and distinct
(`insertRoute_fit`, `insertRoute_nodup`: the invariants a caller needs to chain `add_route` calls)
and does not change `keyFor` (`keyFor_of_perm_insertRoute`). The loop of `merge` is handled once, by
induction on the other router's routes (`merge_loop_eq`): its result satisfies `IsMergeOf`; with
distinct route names in the other router this fixes the entries up to order
(`perm_mergeEntries_of_isMergeOf`), which gives the exact statement. `list_all` by the insertion
sort model with a comparator that compares a byte key (`sortBy_eq_of_key`). The loop steps and the
`bytesLt` order laws are those of `Proofs.External.ElicitationSchema` and `Proofs.External.Skill`,
the order on names is that of `Proofs.Model.Initialization`.
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` and `service.…` in the statements; theorems named in full
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)
open Defs.ToolRouter (nameBytes)
open Defs.PromptRouter

/-! ## Laws of the external models used below

Generic in the value type of the map and in the sorted type: `insert_cow_eq`, `contains_key_cow_eq`
and `remove_cow_eq` (`HashMap<Cow<'static, str>, V>`), `sortBy_eq_of_key` (`slice::sort_by` with a
comparator that compares a byte key). -/

namespace Proofs.Handler.Server.Router.Prompt

open Defs.ToolRouter (NameFits)
open Proofs.Handler.Server.Router.Tool
  (CowStr strToOwned deref_eq cow_eq_eq find_str isSome_find?_map)
open rmcp.handler.server.router.prompt.PromptRouter.list_all.closure.Insts

/-- `HashMap::insert` on a map with `Cow<'static, str>` keys of distinct texts: up to order, the
entry of an equal key dropped and the value stored under the stored key of that text, if any, else
under the new key. -/
theorem insert_cow_eq {V : Type} (m : std.collections.hash.map.HashMap CowStr V
      std.hash.random.RandomState alloc.alloc.Global) (k : CowStr) (v : V) (hk : NameFits k)
    (hfit : ∀ e ∈ m.entries, NameFits e.1) (hd : (m.entries.map fun e => nameBytes e.1).Nodup) :
    ∃ o E, std.collections.hash.map.HashMap.insert
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k v =
        ok (o, { m with entries := E }) ∧
      E.Perm (m.entries.filter (fun e => nameBytes e.1 ≠ nameBytes k) ++
        [(((m.entries.find? fun e => nameBytes e.1 = nameBytes k).map Prod.fst).getD k, v)]) := by
  have heq : ∀ e ∈ m.entries,
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned).partialEqInst.eq k e.1 =
        ok (decide (nameBytes e.1 = nameBytes k)) := fun e he => by
    rw [cow_eq_eq _ _ hk (hfit e he)]
    simp only [eq_comm]
  simp only [std.collections.hash.map.HashMap.insert]
  cases hf : m.entries.find? (fun e => decide (nameBytes e.1 = nameBytes k)) with
  | none =>
    have hall := List.find?_eq_none.1 hf
    rw [Proofs.External.HashMap.insertEntries_none _ _ _
      (fun c => decide (nameBytes c = nameBytes k)) _ heq (fun e he => by
        simpa only [decide_eq_false_iff_not, decide_eq_true_eq] using hall e he)]
    refine ⟨_, m.entries ++ [(k, v)], by simp only [bind_ok]; rfl, ?_⟩
    rw [List.filter_eq_self.2 (fun e he => by
      simpa only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        decide_eq_true_eq] using hall e he)]
    rfl
  | some e =>
    obtain ⟨hp, pre, post, hsplit, hpre⟩ := List.find?_eq_some_iff_append.1 hf
    obtain ⟨key, old⟩ := e
    have hkey : nameBytes key = nameBytes k := by simpa only [decide_eq_true_eq] using hp
    rw [hsplit] at heq hd ⊢
    rw [Proofs.External.HashMap.insertEntries_some _ _ _
      (fun c => decide (nameBytes c = nameBytes k)) key old post pre heq
      (fun e he => by
        simpa only [decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true] using hpre e he)
      hp]
    refine ⟨_, pre ++ (key, v) :: post, by simp only [bind_ok]; rfl, ?_⟩
    rw [← Proofs.External.List.eraseP_eq_filter (fun e : CowStr × V => nameBytes e.1) _ _ hd,
      List.eraseP_append_right _ (fun e he => by
        simpa only [decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not] using hpre e he),
      List.eraseP_cons_of_pos (by exact hp)]
    exact List.perm_middle.trans (List.perm_append_singleton _ _).symm

/-- `HashMap::contains_key` with a `str` query on a map with `Cow<'static, str>` keys: whether the
query is the text of a key. -/
theorem contains_key_cow_eq {V : Type} (m : std.collections.hash.map.HashMap CowStr V
      std.hash.random.RandomState alloc.alloc.Global) (k : Str)
    (hfit : ∀ e ∈ m.entries, NameFits e.1) :
    std.collections.hash.map.HashMap.contains_key
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreHashHash
      Str.Insts.CoreCmpEq m k = ok (decide (k.val ∈ m.entries.map fun e => nameBytes e.1)) := by
  simp only [std.collections.hash.map.HashMap.contains_key, find_str _ k hfit, bind_ok,
    isSome_find?_map]

/-- `HashMap::remove` with a `str` query on a map with `Cow<'static, str>` keys of distinct texts:
the entries without the key of that text. -/
theorem remove_cow_eq {V : Type} (m : std.collections.hash.map.HashMap CowStr V
      std.hash.random.RandomState alloc.alloc.Global) (k : Str)
    (hfit : ∀ e ∈ m.entries, NameFits e.1) (hd : (m.entries.map fun e => nameBytes e.1).Nodup) :
    ∃ o, std.collections.hash.map.HashMap.remove
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreHashHash
      Str.Insts.CoreCmpEq m k =
        ok (o, { m with entries := m.entries.filter fun e => nameBytes e.1 ≠ k.val }) := by
  have hr := Proofs.External.HashMap.removeFirst_eq
    (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreCmpEq k
    (fun c => decide (nameBytes c = k.val)) m.entries (fun e he => by
      obtain ⟨s, hs, hv⟩ := deref_eq e.1 (hfit e he)
      exact ⟨s, hs, by simp only [Str.Insts.CoreCmpPartialEqStr.eq, hv, eq_comm]⟩)
  rw [Proofs.External.List.eraseP_eq_filter (fun e : CowStr × V => nameBytes e.1) _ _ hd] at hr
  simp only [std.collections.hash.map.HashMap.remove, hr, bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl⟩

section sort

open Proofs.External.ElicitationSchema (bytesCmp_eq_lt_iff)
open Proofs.External.Skill (bytesLt_asymm bytesLt_eq_false_trans)

variable {T F : Type} (inst : core.ops.function.FnMut F (T × T) Ordering) (c : F)
  (key : T → List U8) (p : T → Prop)
  (hcmp : ∀ a b, p a → p b → inst.call_mut c (a, b) = ok (ExtModel.bytesCmp (key a) (key b), c))

include hcmp

/-- `ExtModel.sortByInsert` with a comparator that compares the byte key `key` (on elements
satisfying `p`: some comparators need a premise, as `NameFits` for that of `ToolRouter`) inserts
into a sorted list. -/
theorem sortByInsert_eq_of_key (x : T) (hx : p x) : ∀ l : List T, (∀ t ∈ l, p t) →
    l.Pairwise (fun a b => ExtModel.bytesLt (key b) (key a) = false) →
    ∃ r, ExtModel.sortByInsert inst c x l = ok (r, c) ∧ r.Perm (x :: l) ∧
      r.Pairwise fun a b => ExtModel.bytesLt (key b) (key a) = false
  | [], _, _ => ⟨[x], rfl, List.Perm.refl _, List.pairwise_singleton _ _⟩
  | y :: l, hl, hs => by
    have hs' := List.pairwise_cons.1 hs
    simp only [ExtModel.sortByInsert, hcmp y x (hl y List.mem_cons_self) hx, bind_ok,
      uncurry_apply_pair]
    by_cases hlt : ExtModel.bytesLt (key y) (key x) = true
    · obtain ⟨r, hr, hp, hpw⟩ := sortByInsert_eq_of_key x hx l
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
theorem sortBy_eq_of_key : ∀ l : List T, (∀ t ∈ l, p t) →
    ∃ r, ExtModel.sortBy inst c l = ok (r, c) ∧ r.Perm l ∧
      r.Pairwise fun a b => ExtModel.bytesLt (key b) (key a) = false
  | [], _ => ⟨[], rfl, List.Perm.refl _, List.Pairwise.nil⟩
  | x :: l, hl => by
    obtain ⟨s, hs, hp, hpw⟩ := sortBy_eq_of_key l fun t ht => hl t (List.mem_cons_of_mem _ ht)
    obtain ⟨r, hr, hp', hpw'⟩ := sortByInsert_eq_of_key inst c key p hcmp x
      (hl x List.mem_cons_self) s (fun t ht => hl t (List.mem_cons_of_mem _ (hp.subset ht))) hpw
    exact ⟨r, by simp only [ExtModel.sortBy, hs, bind_ok, uncurry_apply_pair, hr],
      hp'.trans (hp.cons x), hpw'⟩

end sort

/-- The comparator of `list_all` compares the names by their bytes. -/
theorem call_mut_eq {S : Type} (inst : service.MaybeSend S) (a b : model.prompt.Prompt) :
    CoreOpsFunctionFnMutPairShared1PromptShared2PromptOrdering.call_mut inst () (a, b) =
      ok (ExtModel.bytesCmp (utf8Bytes a.name) (utf8Bytes b.name), ()) := by
  simp only [CoreOpsFunctionFnMutPairShared1PromptShared2PromptOrdering.call_mut,
    uncurry_apply_pair, alloc.string.String.Insts.CoreCmpOrd.cmp, bind_ok]
  rfl

/-! ## `add_route` and `merge` -/

variable {S : Type}

/-- A route of the prompt map. -/
abbrev Route (S : Type) := handler.server.router.prompt.PromptRoute S

theorem nameBytes_keyFor (l : List (CowStr × Route S)) (n : String) :
    nameBytes (keyFor l n) = utf8Bytes n := by
  unfold keyFor
  cases hf : l.find? (fun e => decide (nameBytes e.1 = utf8Bytes n)) with
  | none => rfl
  | some e =>
    simpa only [Option.map_some, Option.getD_some, decide_eq_true_eq] using List.find?_some hf

/-- The key of an entry is the one `keyFor` finds for its text, if the keys are distinct. -/
theorem keyFor_eq_of_mem {l : List (CowStr × Route S)} (hd : (l.map fun e => nameBytes e.1).Nodup)
    {e : CowStr × Route S} (he : e ∈ l) {n : String} (hn : nameBytes e.1 = utf8Bytes n) :
    keyFor l n = e.1 := by
  unfold keyFor
  cases hf : l.find? (fun e => decide (nameBytes e.1 = utf8Bytes n)) with
  | none => exact absurd (decide_eq_true hn) (List.find?_eq_none.1 hf e he)
  | some e' =>
    have hn' : nameBytes e'.1 = utf8Bytes n := by
      simpa only [decide_eq_true_eq] using List.find?_some hf
    rw [List.inj_on_of_nodup_map hd he (List.mem_of_find?_eq_some hf) (hn.trans hn'.symm)]
    rfl

/-- A name that is the text of no key is stored as an owned key. -/
theorem keyFor_eq_owned {l : List (CowStr × Route S)} {n : String}
    (h : ∀ e ∈ l, nameBytes e.1 ≠ utf8Bytes n) : keyFor l n = .Owned n := by
  unfold keyFor
  rw [List.find?_eq_none.2 fun e he => by simpa only [decide_eq_true_eq, ne_eq] using h e he]
  rfl

theorem mem_insertRoute {E : List (CowStr × Route S)} {r : Route S} {e : CowStr × Route S} :
    e ∈ insertRoute E r ↔ (e ∈ E ∧ nameBytes e.1 ≠ utf8Bytes (routeName r)) ∨
      e = (keyFor E (routeName r), r) := by
  simp only [insertRoute, List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_singleton]

theorem mem_map_insertRoute {E : List (CowStr × Route S)} {r : Route S} {b : List U8} :
    b ∈ (insertRoute E r).map (fun e => nameBytes e.1) ↔
      b ∈ E.map (fun e => nameBytes e.1) ∨ b = utf8Bytes (routeName r) := by
  simp only [List.mem_map, mem_insertRoute]
  constructor
  · rintro ⟨e, ⟨he, -⟩ | rfl, rfl⟩
    · exact .inl ⟨e, he, rfl⟩
    · exact .inr (nameBytes_keyFor _ _)
  · rintro (⟨e, he, rfl⟩ | rfl)
    · by_cases h : nameBytes e.1 = utf8Bytes (routeName r)
      · exact ⟨_, .inr rfl, (nameBytes_keyFor _ _).trans h.symm⟩
      · exact ⟨e, .inl ⟨he, h⟩, rfl⟩
    · exact ⟨_, .inr rfl, nameBytes_keyFor _ _⟩

theorem insertRoute_nodup {E : List (CowStr × Route S)} (r : Route S)
    (hd : (E.map fun e => nameBytes e.1).Nodup) :
    ((insertRoute E r).map fun e => nameBytes e.1).Nodup := by
  rw [insertRoute, List.map_append, List.nodup_append]
  refine ⟨hd.sublist (List.filter_sublist.map _), List.nodup_singleton _, ?_⟩
  intro a ha b hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_singleton.1 hb]
  exact ne_of_ne_of_eq (of_decide_eq_true (List.mem_filter.1 he).2) (nameBytes_keyFor _ _).symm

theorem insertRoute_fit {E : List (CowStr × Route S)} {r : Route S}
    (hf : ∀ e ∈ E, NameFits e.1) (hn : UsizeFits (routeName r)) :
    ∀ e ∈ insertRoute E r, NameFits e.1 := by
  intro e he
  rcases mem_insertRoute.1 he with he | rfl
  · exact hf e he.1
  · unfold keyFor
    cases h : E.find? (fun e => decide (nameBytes e.1 = utf8Bytes (routeName r))) with
    | none => rintro s ⟨⟩; exact hn
    | some e' => exact hf e' (List.mem_of_find?_eq_some h)

/-- Adding a route does not change the key under which a name is stored. -/
theorem keyFor_of_perm_insertRoute {E E' : List (CowStr × Route S)} {r : Route S}
    (hp : E'.Perm (insertRoute E r)) (hd : (E.map fun e => nameBytes e.1).Nodup) (n : String) :
    keyFor E' n = keyFor E n := by
  have hd' := (hp.map fun e => nameBytes e.1).nodup_iff.2 (insertRoute_nodup r hd)
  by_cases hr : utf8Bytes n = utf8Bytes (routeName r)
  · obtain rfl := Proofs.External.Utf8.utf8_injective hr
    exact keyFor_eq_of_mem hd' (hp.symm.subset (mem_insertRoute.2 (.inr rfl)))
      (nameBytes_keyFor _ _)
  · by_cases h : ∃ e ∈ E, nameBytes e.1 = utf8Bytes n
    · obtain ⟨e, he, hn⟩ := h
      rw [keyFor_eq_of_mem hd he hn, keyFor_eq_of_mem hd'
        (hp.symm.subset (mem_insertRoute.2 (.inl ⟨he, hn ▸ hr⟩))) hn]
    · rw [keyFor_eq_owned fun e he h' => h ⟨e, he, h'⟩, keyFor_eq_owned]
      intro e he h'
      rcases mem_insertRoute.1 (hp.subset he) with he | rfl
      · exact h ⟨e, he.1, h'⟩
      · exact hr (h'.symm.trans (nameBytes_keyFor _ _))

theorem add_route_eq (inst : service.MaybeSend S)
    (self : handler.server.router.prompt.PromptRouter S) (item : Route S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self) (h_name : UsizeFits (routeName item)) :
    ∃ E, handler.server.router.prompt.PromptRouter.add_route inst self item =
        ok { map := { self.map with entries := E } } ∧
      E.Perm (insertRoute self.map.entries item) := by
  obtain ⟨o, E, hE, hp⟩ := insert_cow_eq self.map (.Owned (routeName item)) item
    (by rintro s ⟨⟩; exact h_name) h_keys_fit h_keys
  refine ⟨E, ?_, hp⟩
  have hname : (ExtModel.promptAttr item).name = routeName item := rfl
  simp only [handler.server.router.prompt.PromptRouter.add_route,
    handler.server.router.prompt.prim.prompt_attr, bind_ok, hname,
    alloc.string.String.Insts.CoreCloneClone.clone, core.convert.IntoFrom.into,
    alloc.borrow.CowAStrString.Insts.CoreConvertFromString.from, hE, uncurry_apply_pair]

/-- The loop of `merge` adds the remaining routes `os` of the iterator to the map `m`. -/
theorem merge_loop_eq (inst : service.MaybeSend S) : ∀ (os : List (CowStr × Route S))
    (iter : std.collections.hash.map.IntoValues CowStr (Route S) alloc.alloc.Global)
    (m : std.collections.hash.map.HashMap CowStr (Route S) std.hash.random.RandomState
      alloc.alloc.Global), iter.values = os.map Prod.snd →
    KeysFit { map := m } → KeysDistinct { map := m } → (∀ o ∈ os, UsizeFits (routeName o.2)) →
    ∃ E, handler.server.router.prompt.PromptRouter.merge_loop inst iter m =
        ok { m with entries := E } ∧
      IsMergeOf { map := m } { map := { m with entries := os } } { map := { m with entries := E } }
  | [], iter, m, hiter, _, hd, _ => by
    refine ⟨m.entries, ?_, hd, by
      simp only [keyBytes, List.mem_map, Prod.exists, exists_and_right, routeNames, List.map_nil,
        List.not_mem_nil, or_false, implies_true],
      fun e he => .inl ⟨he, by
        simp only [routeNames, List.map_nil, List.not_mem_nil, not_false_eq_true]⟩, rfl⟩
    rw [handler.server.router.prompt.PromptRouter.merge_loop]
    apply Proofs.External.ElicitationSchema.loop_eq_of_done
    simp only [handler.server.router.prompt.PromptRouter.merge_loop.body,
      std.collections.hash.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next, hiter,
      List.map_nil, bind_ok, uncurry_apply_pair]
  | x :: os, iter, m, hiter, hfit, hd, hn => by
    have hx := hn x List.mem_cons_self
    obtain ⟨E₁, hE₁, hp⟩ := add_route_eq inst { map := m } x.2 hfit hd hx
    obtain ⟨E, hE, hnd, hkeys, hent, -⟩ := merge_loop_eq inst os
      { iter with values := os.map Prod.snd } { m with entries := E₁ } rfl
      (fun e he => insertRoute_fit hfit hx e (hp.subset he))
      ((hp.map _).nodup_iff.2 (insertRoute_nodup x.2 hd))
      (fun o ho => hn o (List.mem_cons_of_mem _ ho))
    refine ⟨E, ?_, hnd, fun b => ?_, fun e he => ?_, rfl⟩
    · rw [handler.server.router.prompt.PromptRouter.merge_loop] at hE ⊢
      rw [Proofs.External.ElicitationSchema.loop_eq_of_cont _ _
        ({ iter with values := os.map Prod.snd }, { m with entries := E₁ })]
      · exact hE
      · simp only [handler.server.router.prompt.PromptRouter.merge_loop.body,
          std.collections.hash.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next, hiter,
          List.map_cons, bind_ok, uncurry_apply_pair, hE₁]
    · refine (hkeys b).trans ?_
      change b ∈ E₁.map _ ∨ b ∈ os.map _ ↔ b ∈ m.entries.map _ ∨ b ∈ (x :: os).map _
      rw [(hp.map _).mem_iff, mem_map_insertRoute, List.map_cons, List.mem_cons, or_assoc]
    · rcases hent e he with ⟨he₁, hno⟩ | ⟨hk, o, ho, hoe⟩
      · rcases mem_insertRoute.1 (hp.subset he₁) with ⟨hem, hne⟩ | rfl
        · exact .inl ⟨hem, List.not_mem_cons_of_ne_of_not_mem hne hno⟩
        · exact .inr ⟨rfl, x, List.mem_cons_self, rfl⟩
      · exact .inr ⟨hk.trans (keyFor_of_perm_insertRoute hp hd _), o, List.mem_cons_of_mem _ ho,
          hoe⟩

theorem merge_eq (inst : service.MaybeSend S)
    (self other : handler.server.router.prompt.PromptRouter S) (h_keys_fit : KeysFit self)
    (h_keys : KeysDistinct self) (h_names_fit : RouteNamesFit other) :
    ∃ E, handler.server.router.prompt.PromptRouter.merge inst self other =
        ok { map := { self.map with entries := E } } ∧
      IsMergeOf self other { map := { self.map with entries := E } } := by
  obtain ⟨E, hE, h⟩ := merge_loop_eq inst other.map.entries
    { alloc := other.map.alloc, values := other.map.entries.map Prod.snd } self.map rfl h_keys_fit
    h_keys h_names_fit
  refine ⟨E, ?_, h⟩
  simp only [handler.server.router.prompt.PromptRouter.merge,
    std.collections.hash.map.HashMap.into_values, bind_ok, hE]

/-- In a merge, the name of a route of `other` is the key of an entry that holds such a route. -/
theorem exists_mem_of_isMergeOf {self other result : handler.server.router.prompt.PromptRouter S}
    (h : IsMergeOf self other result) {b : List U8} (hb : b ∈ routeNames other) :
    ∃ e ∈ result.map.entries, nameBytes e.1 = b ∧
      e.1 = keyFor self.map.entries (routeName e.2) ∧ ∃ o ∈ other.map.entries, o.2 = e.2 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((h.2.1 b).2 (.inr hb))
  exact ⟨e, he, rfl, (h.2.2.1 e he).resolve_left fun h' => h'.2 hb⟩

/-- In a merge into a router with distinct keys, every entry of self whose key is the name of no
route of `other` stays. -/
theorem mem_of_isMergeOf {self other result : handler.server.router.prompt.PromptRouter S}
    (h : IsMergeOf self other result) (h_keys : KeysDistinct self) {e : CowStr × Route S}
    (he : e ∈ self.map.entries) (hno : nameBytes e.1 ∉ routeNames other) :
    e ∈ result.map.entries := by
  obtain ⟨-, hkeys, hent, -⟩ := h
  obtain ⟨e', he', heq⟩ := List.mem_map.1 ((hkeys _).2 (.inl (List.mem_map_of_mem he)))
  rcases hent e' he' with ⟨hs, -⟩ | ⟨hk, o, ho, hoe⟩
  · rwa [← List.inj_on_of_nodup_map h_keys hs he heq]
  · refine absurd (List.mem_map.2 ⟨o, ho, ?_⟩) hno
    rw [hoe, ← nameBytes_keyFor self.map.entries, ← hk, heq]

/-- With distinct route names in `other`, the entries of a merge are `mergeEntries` up to order. -/
theorem perm_mergeEntries_of_isMergeOf
    {self other result : handler.server.router.prompt.PromptRouter S}
    (h : IsMergeOf self other result) (h_keys : KeysDistinct self)
    (h_names : RouteNamesDistinct other) :
    result.map.entries.Perm (mergeEntries self.map.entries other.map.entries) := by
  have hnd : (mergeEntries self.map.entries other.map.entries).Nodup := by
    refine List.nodup_append.2 ⟨(List.Nodup.of_map _ h_keys).filter _,
      List.Nodup.of_map (fun e => nameBytes e.1) ?_, ?_⟩
    · rw [List.map_map]
      simp only [Function.comp_def, nameBytes_keyFor]
      exact h_names
    · rintro a ha _ hb rfl
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb
      have := (List.mem_filter.1 ha).2
      rw [nameBytes_keyFor, decide_eq_true_eq] at this
      exact this (List.mem_map_of_mem ho)
  refine (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ h.1) hnd).2 fun e => ?_
  simp only [mergeEntries, List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro he
    rcases h.2.2.1 e he with he | ⟨hk, o, ho, hoe⟩
    · exact .inl he
    · exact .inr (List.mem_map.2 ⟨o, ho, by rw [hoe, ← hk]⟩)
  · rintro (⟨he, hno⟩ | he)
    · exact mem_of_isMergeOf h h_keys he hno
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
      obtain ⟨e, he, hb, hk, o', ho', hoe⟩ := exists_mem_of_isMergeOf h (List.mem_map_of_mem ho)
      obtain rfl : o' = o := List.inj_on_of_nodup_map h_names ho' ho
        (by rw [← hb, hk, nameBytes_keyFor, hoe])
      rwa [hoe, ← hk]

end Proofs.Handler.Server.Router.Prompt

open Proofs.Handler.Server.Router.Prompt

namespace rmcp.handler.server.router.prompt

/-! ## PRR10: `PromptRoute::name` (lines 64–66; patched 82–84) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRoute::name`** (PRR10)

The text of the route's name: the UTF-8 bytes of `&self.attr.name` (line 65; patched
`&prim::prompt_attr(self).name`, line 83, hunk A, with `prim::prompt_attr` the field read
`&route.attr`, lines 14–16), dereferenced from `String` to `&str`. It is the `attr.name`, not the
`title`, and not necessarily the key under which a router stores the route (O2).

Premise: the name fits a slice (`UsizeFits`, the bound of the model of `String::as_bytes`; every
Rust `String` has at most `isize::MAX` bytes). Linkage `patch-26`: a statement about the copy with
translation patch 26. Placement: top-level (no target calls it; `add_route` reads `attr` itself).
Restated as `Theorems.prompt.PromptRoute.name`. -/
@[step]
theorem PromptRoute.name_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : handler.server.router.prompt.PromptRoute S) (h_fits : UsizeFits (routeName self)) :
    PromptRoute.name serviceMaybeSendInst self ⦃ (result : Str) =>
      result.val = utf8Bytes (routeName self) ⦄ := by
  rw [PromptRoute.name, handler.server.router.prompt.prim.prompt_attr, bind_ok]
  exact alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec _ h_fits

/-! ## PRR12: the identity `IntoPromptRoute` of `PromptRoute` (lines 85–92, `fn` 89–91; patched
103–110, `fn` 107–109) -/

/-- **Spec theorem for `<PromptRoute<S> as IntoPromptRoute<S, ()>>::into_prompt_route`** (PRR12)

The route itself, unchanged: `self` (line 90), the handler `get` and the whole `attr` included. So a
`PromptRoute` handed to `with_route` is registered as it is (it meets the premise `h_into` of PRR11
with `item` the route). No premise: the function moves its argument and cannot fail. Linkage
`ORIGINAL`. Placement: top-level (`with_route` calls the method of its type parameter `R`, line 154,
not this impl). Restated under the full name of the function in the namespace
`Theorems.prompt` (`Theorems.prompt.PromptRoute.Insts.….into_prompt_route`). -/
@[step]
theorem PromptRoute.Insts.RmcpHandlerServerRouterPromptIntoPromptRouteSTuple.into_prompt_route_spec
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : handler.server.router.prompt.PromptRoute S) :
    PromptRoute.Insts.RmcpHandlerServerRouterPromptIntoPromptRouteSTuple.into_prompt_route
      serviceMaybeSendInst self ⦃ (result : handler.server.router.prompt.PromptRoute S) =>
      result = self ⦄ := by
  exact (WP.spec_ok _).2 rfl

/-! ## PRR02: `Default for PromptRouter` (lines 115–121, `fn` 116–120; patched 133–139, `fn`
134–138) -/

/-- **Spec theorem for `<PromptRouter<S> as Default>::default`** (PRR02)

The router with no route (`HashMap::new()`, line 118). Nothing is stated about the `hash_builder` of
the map (the opaque `ExtModel.randomState`, whose review rule forbids it). No premise. Exception
(N), not a premise (as TRR02, TRRD11 (4)): `RandomState::new` panics if the operating system's
random source fails; the model of `HashMap::new` never fails. Linkage `ORIGINAL`. Placement:
top-level (`new` builds its map itself, line 146, and does not call it). Restated as
`Theorems.prompt.PromptRouter.Insts.CoreDefaultDefault.default`. -/
@[step]
theorem PromptRouter.Insts.CoreDefaultDefault.default_spec (S : Type) :
    PromptRouter.Insts.CoreDefaultDefault.default S ⦃ (result : PromptRouter S) =>
      result.map.entries = [] ⦄ := by
  simp only [PromptRouter.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVRandomStateGlobal.new, bind_ok, WP.spec_ok]

/-! ## PRR01: `PromptRouter::new` (lines 144–148; patched 162–166) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::new`** (PRR01)

The router with no route (`HashMap::new()`, line 146), as PRR02; nothing about the `hash_builder`,
and nothing relates the maps of two calls (rule of `ExtModel.randomState`). No premise. Exception
(N), not a premise, as PRR02. Linkage `ORIGINAL`. Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.new`. -/
@[step]
theorem PromptRouter.new_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S) :
    PromptRouter.new serviceMaybeSendInst ⦃ (result : PromptRouter S) =>
      result.map.entries = [] ⦄ := by
  exact PromptRouter.Insts.CoreDefaultDefault.default_spec S

/-! ## PRR11: `PromptRouter::with_route` (lines 150–156; patched 168–174) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::with_route`** (PRR11)

With `item` the route that the caller's conversion returns (`route.into_prompt_route()`, line 154):
the router with `item` added as by `add_route` (PRR03): up to order the entries `insertRoute
self.map.entries item`, the map's `hash_builder` and allocator unchanged. The conversion runs first,
once, and only `item` is registered: its `attr.name` decides the key, whatever `route` was. The
statement names no intermediate function.

Recorded: O1 as PRR03 (a route of an equal key is replaced silently; no name is validated): in a
chain of `with_route` calls the last route of a name wins. Agent-safety note as PRR03.

How the trait method enters: the generated function takes the `IntoPromptRoute` impl of `R` as a
record (`IntoPromptRouteInst`), whose method is an unknown function; the premise `h_into` says that
its call on `route` returns `item`. That excludes a conversion that panics or does not return (Rust
then registers nothing). It holds with `item = route` for the identity impl (PRR12); for the impls
of `(P, H)` (lines 73–83) and of the `#[prompt]` adapter (98–106), which are not targets, it is an
assumption about them. Premises: caller code (`h_into`, the form of TRR07 and TRR10); the keys and
the name of `item` fit (`KeysFit self`, `UsizeFits (routeName item)`) and the keys are pairwise
distinct (`KeysDistinct self`), as PRR03. Exception (I), not a premise (as TRR07, TRRD13 (1)): a
conversion with side effects outside its argument, or whose result depends on anything else.
Exception (P) and the drop of the replaced route's `Prompt`, not covered, as PRR03. Linkage
`patch-26`: a statement about the copy with translation patch 26. Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.with_route`. -/
@[step]
theorem PromptRouter.with_route_spec {S R A : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (IntoPromptRouteInst : handler.server.router.prompt.IntoPromptRoute R S A)
    (self : PromptRouter S) (route : R) (item : handler.server.router.prompt.PromptRoute S)
    (h_into : IntoPromptRouteInst.into_prompt_route route = ok item)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_name : UsizeFits (routeName item)) :
    PromptRouter.with_route serviceMaybeSendInst IntoPromptRouteInst self route
      ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (insertRoute self.map.entries item) ∧
        result = { map := { self.map with entries } } ⦄ := by
  obtain ⟨E, hE, hp⟩ := add_route_eq serviceMaybeSendInst self item h_keys_fit h_keys h_name
  rw [PromptRouter.with_route, h_into, bind_ok, hE, WP.spec_ok]
  exact ⟨E, hp, rfl⟩

/-! ## PRR03: `PromptRouter::add_route` (lines 158–160; patched 176–179) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::add_route`** (PRR03)

The route stored under its `attr.name` (`self.map.insert(item.attr.name.clone().into(), item)`, line
159; patched `prim::prompt_attr(&item).name.clone().into()`, lines 177–178, hunk A): the entries
are, up to order, `insertRoute self.map.entries item`: the entry whose key has the text of the name,
if any, is replaced by the route under the stored key (`HashMap::insert` keeps it; the replaced
route is dropped), otherwise the route is added under the name as an owned key. Every other entry is
unchanged, also one whose route has the same `attr.name` under another key (O2). The map's
`hash_builder` and allocator are unchanged.

Recorded: O1: the replacement is silent (no error, no log, no return value), and no name is
validated or warned about (unlike `ToolRouter::add_route`, tool.rs 436–440): an empty, over-long or
look-alike name is registered, and `list_all` lists it as it is. O6: no
`notifications/prompts/list_changed` is sent. Agent-safety note: a prompt registered later under the
name of an earlier one takes its place silently, so an agent or user who selects a known prompt name
can get another template, and a client that holds the prompt list is not told.

Premises: the keys and the new name fit (`KeysFit self`, `UsizeFits (routeName item)`; every
comparison derefs both names) and the keys are pairwise distinct (`KeysDistinct self`, the `HashMap`
invariant; the model replaces only the first equal key). Exception (P), not a premise: the replaced
route is dropped (line 159), which runs the `Drop` of its handler closure (caller code) and may
panic. Not covered, as in the module docstring: the drop of the replaced route's `Prompt`, recursive
through the `serde_json` values of its `_meta`, which may overflow the stack on a deeply nested
value. Linkage `patch-26`: a statement about the copy with translation patch 26. Placement: internal
(intermediate: `merge`, line 164, and `with_route`, line 154, call it). Restated as
`Theorems.prompt.PromptRouter.add_route`. -/
@[step]
theorem PromptRouter.add_route_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : PromptRouter S) (item : handler.server.router.prompt.PromptRoute S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_name : UsizeFits (routeName item)) :
    PromptRouter.add_route serviceMaybeSendInst self item ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (insertRoute self.map.entries item) ∧
        result = { map := { self.map with entries } } ⦄ := by
  obtain ⟨E, hE, hp⟩ := add_route_eq serviceMaybeSendInst self item h_keys_fit h_keys h_name
  rw [hE, WP.spec_ok]
  exact ⟨E, hp, rfl⟩

/-! ## PRR04: `PromptRouter::merge` (lines 162–166; patched 181–185) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::merge`** (PRR04)

Each route of `other` (`other.map.into_values()`, line 163) added by `add_route` (line 164): up to
order the entries are `mergeEntries self.map.entries other.map.entries`, self's entries whose key is
the name of no route of `other`, then each route of `other` under its `attr.name` (self's stored key
of that text, if any; the route it replaces is the one stored under that key, whose own `attr.name`
may differ, O2). The map's `hash_builder` and allocator are self's.

Recorded: O11 and O1: for a name in both routers `other`'s route wins, silently. O2 (re-keying): a
route of `other` stored under a key other than its name ends up under its name, also when self is
empty. O6: no `notifications/prompts/list_changed`. Agent-safety note: a router merged in later
silently shadows self's prompts of the same names, also through routes it stores under other keys,
and connected clients are not told.

Premises: self's keys fit and are pairwise distinct (`KeysFit self`, `KeysDistinct self`); the route
names of `other` fit (`RouteNamesFit other`) and are pairwise distinct (`RouteNamesDistinct other`):
the order exclusion of the `into_values` model (Rust's order is the unspecified table order; with
two routes of one name the surviving one depends on it, O3; see `merge_spec_unordered` for that
case). Nothing is needed of `other`'s keys, which the function does not read. Exception (P), not a
premise: the replaced routes are dropped, which runs caller `Drop` impls that may panic. Not
covered, as PRR03: the drop of the replaced routes' `Prompt`s, which may overflow the stack on a
deeply nested value. Linkage `patch-26`: a statement about the copy with translation patch 26.
Placement: internal (intermediate: `Add::add` and `AddAssign::add_assign` call it, lines 205, 215).
Restated as `Theorems.prompt.PromptRouter.merge`. -/
@[step]
theorem PromptRouter.merge_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self other : PromptRouter S) (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other) :
    PromptRouter.merge serviceMaybeSendInst self other ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        result = { map := { self.map with entries } } ⦄ := by
  obtain ⟨E, hE, h⟩ := merge_eq serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit
  rw [hE, WP.spec_ok]
  exact ⟨E, perm_mergeEntries_of_isMergeOf h h_keys h_names, rfl⟩

/-- **Order-free companion of PRR04 for `PromptRouter::merge`** (PRR04)

Without the premise `RouteNamesDistinct other` (two routes of `other` may carry one name, O3), what
does not depend on the order of `into_values` (line 163): the keys of the result are pairwise
distinct and their texts are those of self's keys and of `other`'s route names; each entry is either
an entry of self whose key is the name of no route of `other`, or a route of `other` stored under
self's key of the text of its `attr.name`, if any, or else under that name as an owned key
(`keyFor`, O2); with several routes of `other` of one name, one of them is stored under it, which
one is not stated. The map's `hash_builder` is self's. All of it is `IsMergeOf self other result`,
the definition shared with the companions of PRR08 and PRR09, so that the three cannot drift; it
fixes the key of an entry with a route of `other` whole, unlike the TRR04 companion (TRRD12 (2)).
Agent-safety note as PRR04; in the case this companion adds, which of `other`'s prompts of one name
is served can differ between runs. Premises as PRR04 without `RouteNamesDistinct other`; exception
(P) and the drop of the replaced routes' `Prompt`s, not covered, as PRR04. Linkage `patch-26`: a
statement about the copy with translation patch 26. Placement: internal (names an intermediate
function). Restated as `Theorems.prompt.PromptRouter.merge_unordered`. -/
theorem PromptRouter.merge_spec_unordered {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self other : PromptRouter S) (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) :
    PromptRouter.merge serviceMaybeSendInst self other ⦃ (result : PromptRouter S) =>
      IsMergeOf self other result ⦄ := by
  obtain ⟨E, hE, h⟩ := merge_eq serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit
  rw [hE, WP.spec_ok]
  exact h

/-! ## PRR05: `PromptRouter::remove_route` (lines 168–170; patched 187–189) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::remove_route`** (PRR05)

The entry whose key has the text `name` removed, if any (`self.map.remove(name)`, line 169; the
removed route is dropped): up to order the other entries. The map's `hash_builder` and allocator are
unchanged.

Recorded: O2: the key is matched, not the route's `attr.name`: removing a listed name leaves its
route in place if that is stored under another key, and removes the route stored under that name, if
there is one, whatever its `attr.name`. O5: the match is exact (bytes, no trimming, no case
folding), and removing a name that is no key leaves the router as it was, without any report. O6: no
`notifications/prompts/list_changed`. Agent-safety note: a prompt that a host believes removed can
still be listed, and served under its key (O2, O5); if another route is stored under the removed
name, that one is gone instead (O2); and a client that listed a removed prompt is not told.

Premises: the keys fit and are pairwise distinct (`KeysFit self`, `KeysDistinct self`; the model
removes only the first equal key). Exception (P), not a premise: the removed route is dropped (line
169), which runs the `Drop` of its handler closure (caller code) and may panic. Not covered, as in
the module docstring: the drop of the removed route's `Prompt`, recursive through its `serde_json`
values, which may overflow the stack on a deeply nested value. Linkage `ORIGINAL`. Placement:
top-level. Restated as `Theorems.prompt.PromptRouter.remove_route`. -/
@[step]
theorem PromptRouter.remove_route_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : PromptRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_keys : KeysDistinct self) :
    PromptRouter.remove_route serviceMaybeSendInst self «name» ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (self.map.entries.filter fun e => nameBytes e.1 ≠ «name».val) ∧
        result = { map := { self.map with entries } } ⦄ := by
  obtain ⟨o, ho⟩ := remove_cow_eq self.map «name» h_keys_fit h_keys
  simp only [PromptRouter.remove_route, ho, bind_ok, uncurry_apply_pair, WP.spec_ok]
  exact ⟨_, List.Perm.refl _, rfl⟩

/-! ## PRR06: `PromptRouter::has_route` (lines 172–174; patched 191–193) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::has_route`** (PRR06)

`true` exactly when `name` is a key of the map (`self.map.contains_key(name)`, line 173; texts
compared byte for byte, with no normalisation, O5). The key is checked, not the route's `attr.name`
(O2): a route stored under another key is found by its key, not by the name that `list_all` lists,
and `true` for a listed name can be about another route, stored under that name. Agent-safety note:
`Router` answers `prompts/get` from this router only when this check succeeds (`router.rs` line
127), so under O2 a listed prompt name may not reach its route, while its key, which need not be
listed, does.

Premise: the keys fit (`KeysFit self`). `KeysDistinct` is not needed: the result does not depend on
which of several equal keys is found. Linkage `ORIGINAL`. Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.has_route`. -/
@[step]
theorem PromptRouter.has_route_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : PromptRouter S) («name» : Str) (h_keys_fit : KeysFit self) :
    PromptRouter.has_route serviceMaybeSendInst self «name» ⦃ (result : Bool) =>
      result = decide («name».val ∈ keyBytes self) ⦄ := by
  rw [PromptRouter.has_route, contains_key_cow_eq self.map «name» h_keys_fit, WP.spec_ok]
  rfl

/-! ## PRR07: `PromptRouter::list_all` (lines 191–195; patched 210–214) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::list_all`** (PRR07)

The prompts `allPrompts self` (line 192; patched `prim::all_prompts`, line 211, hunk L): the whole
`attr` of the route of every entry, once per entry, nothing filtered, sorted by name
(`prompts.sort_by(|a, b| a.name.cmp(&b.name))`, line 193, patched 212): a permutation of them in
which no prompt's name is greater than that of a later prompt (Rust's `Ord for String`, the
lexicographic order of the UTF-8 bytes, O4: `""` first, upper case before lower case). In Lean,
`a ≤ b` on `List U8` is Mathlib's lexicographic order (`List.LE'`), so `a ≤ b ↔ ¬ b < a`, with `<`
the strict lexicographic order of the bytes by value; it holds exactly when `ExtModel.bytesCmp b a ≠
.lt`, the model of `Ord for String`. The relative order of prompts with equal names is not stated
(rule "`HashSet` order").

Recorded: O2, O3: the listed names are the `attr.name`s, not the keys, and the order is by them;
routes of equal `attr.name` under different keys (possible only through the public field `map`) are
all listed, so a name can appear more than once, in a relative order that follows the hash table in
Rust and may change between runs. O1: the names are listed as stored, not validated. Agent-safety
note: a listed name is not necessarily a key that `has_route` and `get_prompt` (line 180) look up,
so a client asking for an advertised prompt can get an error or another route's prompt.

Each listed prompt is a clone of the route's `attr` (line 192); the clone is equal to it (derived
`Clone`, `model/prompt.rs` line 10); a stack overflow while cloning a deeply nested `_meta` is not
modelled (module docstring). Premise: at most `usize::MAX` entries (the size convention of the
models of `all_prompts` and `sort_by`; every Rust `Vec` meets it). No premise on the names: `Ord for
String` compares them without a bound. `KeysDistinct` is not needed. Linkage `patch-26`: a statement
about the copy with translation patch 26. Placement: top-level (`get_prompt`, line 184, is not a
target). Restated as `Theorems.prompt.PromptRouter.list_all`. -/
@[step]
theorem PromptRouter.list_all_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : PromptRouter S) (h_len : self.map.entries.length ≤ Usize.max) :
    PromptRouter.list_all serviceMaybeSendInst self
      ⦃ (result : alloc.vec.Vec model.prompt.Prompt) =>
      result.val.Perm (allPrompts self) ∧
      result.val.Pairwise (fun a b => utf8Bytes a.name ≤ utf8Bytes b.name) ⦄ := by
  have hlen : (allPrompts self).length ≤ Usize.max := by rwa [allPrompts, List.length_map]
  have hall : handler.server.router.prompt.prim.all_prompts self.map =
      ok (alloc.vec.Vec.from (allPrompts self) hlen) := dite_eq_left hlen
  obtain ⟨r, hr, hp, hpw⟩ := sortBy_eq_of_key
    (PromptRouter.list_all.closure.Insts.CoreOpsFunctionFnMutPairShared1PromptShared2PromptOrdering
      serviceMaybeSendInst) () (fun p => utf8Bytes p.name) (fun _ => True)
    (fun a b _ _ => call_mut_eq serviceMaybeSendInst a b) (allPrompts self) fun _ _ => trivial
  have hr' : r.length ≤ Usize.max := hp.length_eq ▸ hlen
  have hval : ((alloc.vec.Vec.from (allPrompts self) hlen).slice : List model.prompt.Prompt) =
      allPrompts self := alloc.vec.Vec.from_val ..
  simp only [PromptRouter.list_all, hall, bind_ok, lift, uncurry_apply_pair,
    alloc.vec.Vec.deref_mut, alloc.slice.Slice.sort_by, hval, hr, hr', ↓reduceDIte, WP.spec_ok]
  rw [show (({ slice := Slice.from r hr' } : alloc.vec.Vec model.prompt.Prompt) :
    List model.prompt.Prompt) = r from alloc.vec.Vec.from_val ..]
  refine ⟨hp, hpw.imp fun {a b} hab => ?_⟩
  have := Proofs.Model.Initialization.decide_le_eq_not_bytesLt (utf8Bytes a.name) (utf8Bytes b.name)
  rw [hab] at this
  exact of_decide_eq_true this

/-! ## PRR08: `Add for PromptRouter` (lines 198–208, `fn add` 204–207; patched 217–227, `fn add`
223–226) -/

/-- **Spec theorem for `<PromptRouter<S> as Add>::add`** (PRR08)

As PRR04 (`self.merge(other); self`, lines 205–206): up to order the entries `mergeEntries
self.map.entries other.map.entries`; the map's `hash_builder` and allocator are self's (the left
operand's). The statement names no intermediate function.

Recorded: O11 and O1: for a name in both operands the right operand's route wins, silently, so `a +
b` and `b + a` can differ; O2 (the right operand's routes are re-keyed by `attr.name`, the left
operand's are not); O6. Agent-safety note: the right operand's prompts silently shadow the left
operand's of the same names, and no client is told.

Premises as PRR04 (including the order exclusion `RouteNamesDistinct other`; for the case it
excludes see `add_spec_unordered`). Exception (P) and the drop of the replaced routes' `Prompt`s,
not covered, as PRR04. Linkage `patch-26`: a statement about the copy with translation patch 26.
Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add`. -/
@[step]
theorem PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add_spec {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : PromptRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other) :
    PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add serviceMaybeSendInst self other
      ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        result = { map := { self.map with entries } } ⦄ := by
  exact PromptRouter.merge_spec serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit
    h_names

/-- **Order-free companion of PRR08 for `<PromptRouter<S> as Add>::add`** (PRR08)

As the PRR04 companion `merge_spec_unordered` (`self.merge(other); self`, lines 205–206), without
the premise `RouteNamesDistinct other`: `IsMergeOf self other result`, what does not depend on the
order of the right operand's routes (two of them may carry one name, O3; which one is stored under
it is not stated). The stored keys are fixed whole, as in the PRR04 companion. Recorded and
agent-safety note as PRR08. Premises as PRR04 without `RouteNamesDistinct other`; exception (P) and
the drop of the replaced routes' `Prompt`s, not covered, as PRR04. Linkage `patch-26`: a statement
about the copy with translation patch 26. Placement: top-level. Restated as PRR08, with the
name `…CoreOpsArithAddPromptRouterPromptRouter.add_unordered`. -/
theorem PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add_spec_unordered {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : PromptRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) :
    PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add serviceMaybeSendInst self other
      ⦃ (result : PromptRouter S) =>
      IsMergeOf self other result ⦄ := by
  exact PromptRouter.merge_spec_unordered serviceMaybeSendInst self other h_keys_fit h_keys
    h_names_fit

/-! ## PRR09: `AddAssign for PromptRouter` (lines 210–217, `fn add_assign` 214–216; patched
229–236, `fn add_assign` 233–235) -/

/-- **Spec theorem for `<PromptRouter<S> as AddAssign>::add_assign`** (PRR09)

As PRR04 (`self.merge(other)`, line 215; the `&mut self` is threaded as the result): the same
post-state as PRR08. Recorded (O1, O2, O6, O11) and agent-safety note as PRR08. Premises as PRR04
(for the case `RouteNamesDistinct other` excludes see `add_assign_spec_unordered`). Exception (P)
and the drop of the replaced routes' `Prompt`s, not covered, as PRR04. Linkage `patch-26`: a
statement about the copy with translation patch 26. Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign`. -/
@[step]
theorem PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_spec {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : PromptRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other) :
    PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign serviceMaybeSendInst self other
      ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        result = { map := { self.map with entries } } ⦄ := by
  exact PromptRouter.merge_spec serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit
    h_names

/-- **Order-free companion of PRR09 for `<PromptRouter<S> as AddAssign>::add_assign`** (PRR09)

As the PRR04 companion `merge_spec_unordered` (`self.merge(other)`, line 215), without the premise
`RouteNamesDistinct other`: `IsMergeOf self other result`, which fixes the stored keys whole, as in
the PRR04 companion. Recorded and agent-safety note as PRR09. Premises as PRR04 without
`RouteNamesDistinct other`; exception (P) and the drop of the replaced routes' `Prompt`s, not
covered, as PRR04. Linkage `patch-26`: a statement about the copy with translation patch 26.
Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_unordered`. -/
theorem PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_spec_unordered {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : PromptRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) :
    PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign serviceMaybeSendInst self other
      ⦃ (result : PromptRouter S) =>
      IsMergeOf self other result ⦄ := by
  exact PromptRouter.merge_spec_unordered serviceMaybeSendInst self other h_keys_fit h_keys
    h_names_fit

end rmcp.handler.server.router.prompt
