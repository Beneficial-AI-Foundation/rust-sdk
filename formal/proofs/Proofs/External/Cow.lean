/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs.ToolRouter
public import Rmcp.Funs
public import Proofs.External.Skill
public import Proofs.External.Std
public import Proofs.External.String
public import Proofs.External.WP

@[expose] public section

/-!
# Laws of `Cow<'static, str>` and of the hash maps and sets keyed by it

Rewrite lemmas about the models of `formal/trusted/Rmcp/FunsExternal.lean` at the type
`Cow<'static, str>` (`CowStr`), in terms of the text `Defs.ToolRouter.nameBytes` of a value:

* `Deref`, `PartialEq` and `Clone` of a `Cow` (`exists_deref_eq_ok`, through
  `alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref_str_spec`; `cow_eq_eq`; `clone_eq`), and the
  bridges from two other names of the text (`cowStrBytes_eq`, `cowStrUtf8_eq`);
* the lookup `ExtModel.HashMap.find` with a `str` and with a `Cow` query as a `List.find?` by text
  (`find_str_eq`, `find_cow_eq`), and the membership tests (`isSome_map_find?`, `any_nameBytes`);
* `HashMap::{insert, contains_key, remove}` on a map with `Cow<'static, str>` keys, generic in the
  value type (`exists_insert_eq_ok`, `contains_key_str_eq`, `contains_key_cow_eq`,
  `exists_remove_eq_ok`), and `HashSet::{contains, insert, remove}` on a set of them
  (`set_contains_str_eq`, `set_contains_cow_eq`, `set_insert_eq`, `set_remove_eq`), through the
  generic association-list laws of `Proofs.External.Std`.

Each premise `NameFits` is the bound under which the `Deref` model of an owned `String` does not
fail; each `Nodup` premise is the invariant of a Rust `HashMap` or `HashSet`, which the model's
entry list does not carry. Used by the proofs of `ToolRouter` and `PromptRouter`
(`Proofs.Handler.Server.Router.{Tool, Prompt}`), from which these laws were moved or generalised on
2026-12-16 (`cowStrUtf8_eq` is new); none is restated.
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs.ToolRouter (nameBytes NameFits insertName)
open Proofs.External.WP (exists_ok_of_spec)

namespace Proofs.External.Cow

/-! ## `Deref`, `PartialEq`, `Clone` and lookups -/

/-- `Cow<'static, str>`: the key type of the routers' maps and of the set of disabled names. -/
abbrev CowStr := alloc.borrow.Cow Str String
/-- `ToOwned<String> for str`, the instance of every `Cow` model call. -/
abbrev strToOwned := Str.Insts.AllocBorrowToOwnedString

/-- `Proofs.External.Skill.cowStrBytes`, the text in the postcondition of `deref_str_spec`. -/
theorem cowStrBytes_eq (c : CowStr) : Proofs.External.Skill.cowStrBytes c = nameBytes c := by
  cases c <;> rfl

/-- `ExtModel.cowStrUtf8`, the text the `router::tool::prim` models compare. -/
theorem cowStrUtf8_eq (c : CowStr) : ExtModel.cowStrUtf8 c = nameBytes c := by
  cases c <;> rfl

/-- `Deref for Cow` as an equation, with the text of the result. -/
theorem exists_deref_eq_ok (c : CowStr) (h : NameFits c) :
    ∃ s : Str, alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref strToOwned c = ok s ∧
      s.val = nameBytes c := by
  obtain ⟨s, hs, hv⟩ := exists_ok_of_spec
    (alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref_str_spec c (fun o ho => h o ho))
  exact ⟨s, hs, hv.trans (cowStrBytes_eq c)⟩

/-- `PartialEq for Cow` decides the equality of the texts. -/
theorem cow_eq_eq (a b : CowStr) (ha : NameFits a) (hb : NameFits b) :
    (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned).partialEqInst.eq a b =
      ok (decide (nameBytes a = nameBytes b)) := by
  obtain ⟨sa, hsa, hva⟩ := exists_deref_eq_ok a ha
  obtain ⟨sb, hsb, hvb⟩ := exists_deref_eq_ok b hb
  simp only [alloc.borrow.Cow.Insts.CoreCmpPartialEqCow.eq, hsa, hsb, bind_ok,
    Str.Insts.CoreCmpPartialEqStr.eq, hva, hvb]

/-- `find` with a `str` key through `Borrow for Cow`. -/
theorem find_str_eq {V : Type} (entries : List (CowStr × V)) (k : Str)
    (h : ∀ e ∈ entries, NameFits e.1) :
    ExtModel.HashMap.find (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreCmpEq k
      entries = ok ((entries.find? fun e => decide (nameBytes e.1 = k.val)).map Prod.snd) := by
  refine Proofs.External.HashMap.find_eq_of_exists _ _ _ (fun c => decide (nameBytes c = k.val))
    entries ?_
  intro e he
  obtain ⟨s, hs, hv⟩ := exists_deref_eq_ok e.1 (h e he)
  refine ⟨s, hs, ?_⟩
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, hv, eq_comm]

/-- `find` with a `Cow` key through the blanket `Borrow`. -/
theorem find_cow_eq {V : Type} (entries : List (CowStr × V)) (k : CowStr) (hk : NameFits k)
    (h : ∀ e ∈ entries, NameFits e.1) :
    ExtModel.HashMap.find (core.borrow.Borrow.Blanket CowStr)
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned) k
      entries = ok ((entries.find? fun e => decide (nameBytes e.1 = nameBytes k)).map
        Prod.snd) := by
  refine Proofs.External.HashMap.find_eq _ _ _ id (fun c => decide (nameBytes c = nameBytes k))
    entries (fun e _ => (WP.spec_ok e.1).2 rfl) ?_
  intro e he
  rw [id, cow_eq_eq k e.1 hk (h e he), WP.spec_ok]
  simp only [eq_comm]

/-- A lookup by text succeeds exactly when the text is that of a key. -/
theorem isSome_map_find? {V : Type} (entries : List (CowStr × V)) (b : List U8) :
    ((entries.find? fun e => decide (nameBytes e.1 = b)).map Prod.snd).isSome =
      decide (b ∈ entries.map fun e => nameBytes e.1) := by
  rw [Bool.eq_iff_iff]
  simp only [Option.isSome_map, List.find?_isSome, decide_eq_true_eq, List.mem_map]

/-- `Clone for Cow` returns an equal value. -/
theorem clone_eq (c : CowStr) (h : NameFits c) :
    alloc.borrow.Cow.Insts.CoreCloneClone.clone strToOwned c = ok c := by
  cases c with
  | Borrowed b => rfl
  | Owned o =>
    obtain ⟨s, hs, hv⟩ := exists_deref_eq_ok (.Owned o) h
    have hs' : alloc.string.String.Insts.CoreBorrowBorrowStr.borrow o = ok s := hs
    have hv' : s.val = ExtModel.utf8 o := hv
    simp only [alloc.borrow.Cow.Insts.CoreCloneClone.clone, hs', bind_ok,
      Str.Insts.AllocBorrowToOwnedString.to_owned, hv', Proofs.External.Utf8.strOfBytes?_utf8]

/-! ## `HashMap` with `Cow<'static, str>` keys -/

/-- `HashMap::insert` on a map with `Cow<'static, str>` keys of distinct texts: up to order, the
entry of an equal key dropped and the value stored under the stored key of that text, if any, else
under the new key. -/
theorem exists_insert_eq_ok {V : Type} (m : std.collections.hash.map.HashMap CowStr V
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
theorem contains_key_str_eq {V : Type} (m : std.collections.hash.map.HashMap CowStr V
      std.hash.random.RandomState alloc.alloc.Global) (k : Str)
    (hfit : ∀ e ∈ m.entries, NameFits e.1) :
    std.collections.hash.map.HashMap.contains_key
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreHashHash
      Str.Insts.CoreCmpEq m k = ok (decide (k.val ∈ m.entries.map fun e => nameBytes e.1)) := by
  simp only [std.collections.hash.map.HashMap.contains_key, find_str_eq _ k hfit, bind_ok,
    isSome_map_find?]

/-- `HashMap::contains_key` with a `Cow` query on a map with `Cow<'static, str>` keys: whether the
text of the query is that of a key. -/
theorem contains_key_cow_eq {V : Type} (m : std.collections.hash.map.HashMap CowStr V
      std.hash.random.RandomState alloc.alloc.Global) (k : CowStr) (hk : NameFits k)
    (hfit : ∀ e ∈ m.entries, NameFits e.1) :
    std.collections.hash.map.HashMap.contains_key
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket CowStr)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned) m k =
      ok (decide (nameBytes k ∈ m.entries.map fun e => nameBytes e.1)) := by
  simp only [std.collections.hash.map.HashMap.contains_key, find_cow_eq _ k hk hfit, bind_ok,
    isSome_map_find?]

/-- `HashMap::remove` with a `str` query on a map with `Cow<'static, str>` keys of distinct texts:
the entries without the key of that text. -/
theorem exists_remove_eq_ok {V : Type} (m : std.collections.hash.map.HashMap CowStr V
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
      obtain ⟨s, hs, hv⟩ := exists_deref_eq_ok e.1 (hfit e he)
      exact ⟨s, hs, by simp only [Str.Insts.CoreCmpPartialEqStr.eq, hv, eq_comm]⟩)
  rw [Proofs.External.List.eraseP_eq_filter (fun e : CowStr × V => nameBytes e.1) _ _ hd] at hr
  simp only [std.collections.hash.map.HashMap.remove, hr, bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl⟩

/-! ## `HashSet` of `Cow<'static, str>` -/

/-- A membership test by text, as the `HashSet` models compute it. -/
theorem any_nameBytes (l : List CowStr) (b : List U8) :
    (l.any fun d => decide (nameBytes d = b)) = decide (b ∈ l.map nameBytes) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]

/-- `HashSet::contains` with a `str` query on a set of `Cow<'static, str>`: whether the query is the
text of an element. -/
theorem set_contains_str_eq (hs : std.collections.hash.set.HashSet CowStr
      std.hash.random.RandomState alloc.alloc.Global) (k : Str)
    (h : ∀ d ∈ hs.elements, NameFits d) :
    std.collections.hash.set.HashSet.contains
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreHashHash
      Str.Insts.CoreCmpEq hs k = ok (decide (k.val ∈ hs.elements.map nameBytes)) := by
  have hf : ∀ e ∈ hs.elements.map (fun x => (x, ())), NameFits e.1 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact h x hx
  simp only [std.collections.hash.set.HashSet.contains, find_str_eq _ k hf, bind_ok,
    isSome_map_find?, List.map_map]
  rfl

/-- `HashSet::contains` with a `Cow` query on a set of `Cow<'static, str>`: whether the text of the
query is that of an element. -/
theorem set_contains_cow_eq (hs : std.collections.hash.set.HashSet CowStr
      std.hash.random.RandomState alloc.alloc.Global) (k : CowStr) (hk : NameFits k)
    (h : ∀ d ∈ hs.elements, NameFits d) :
    std.collections.hash.set.HashSet.contains
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket CowStr)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned) hs k =
      ok (decide (nameBytes k ∈ hs.elements.map nameBytes)) := by
  have hf : ∀ e ∈ hs.elements.map (fun x => (x, ())), NameFits e.1 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact h x hx
  simp only [std.collections.hash.set.HashSet.contains, find_cow_eq _ k hk hf, bind_ok,
    isSome_map_find?, List.map_map]
  rfl

/-- `HashSet::insert` on a set of `Cow<'static, str>`: whether the text is new, and the elements
`insertName` (a stored element of equal text is kept). -/
theorem set_insert_eq (hs : std.collections.hash.set.HashSet CowStr std.hash.random.RandomState
      alloc.alloc.Global) (n : CowStr) (hn : NameFits n) (h : ∀ d ∈ hs.elements, NameFits d) :
    std.collections.hash.set.HashSet.insert
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher hs n =
      ok (decide (nameBytes n ∉ hs.elements.map nameBytes),
        { hs with elements := insertName hs.elements n }) := by
  have hl := Proofs.External.HashMap.listContainsEq_eq
    (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned) n
    (fun d => decide (nameBytes d = nameBytes n)) hs.elements
    (fun x hx => by rw [cow_eq_eq n x hn (h x hx)]; simp only [eq_comm])
  rw [any_nameBytes] at hl
  simp only [std.collections.hash.set.HashSet.insert, hl, bind_ok, insertName]
  by_cases hm : nameBytes n ∈ hs.elements.map nameBytes
  · simp only [hm, decide_true, ↓reduceIte, not_true_eq_false, decide_false]
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, decide_true]

/-- `HashSet::remove` with a `str` query on a set of `Cow<'static, str>` of distinct texts: whether
the query is the text of an element, and the elements without that text. -/
theorem set_remove_eq (hs : std.collections.hash.set.HashSet CowStr std.hash.random.RandomState
      alloc.alloc.Global) (k : Str) (h : ∀ d ∈ hs.elements, NameFits d)
    (hd : (hs.elements.map nameBytes).Nodup) :
    std.collections.hash.set.HashSet.remove
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreHashHash
      Str.Insts.CoreCmpEq hs k =
      ok (decide (k.val ∈ hs.elements.map nameBytes),
        { hs with elements := hs.elements.filter fun d => nameBytes d ≠ k.val }) := by
  have hr := Proofs.External.HashMap.removeFirst_eq
    (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned)
    Str.Insts.CoreCmpEq k
    (fun c => decide (nameBytes c = k.val)) (hs.elements.map fun x => (x, ()))
    (fun e he => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      obtain ⟨s, hs', hv⟩ := exists_deref_eq_ok x (h x hx)
      refine ⟨s, hs', ?_⟩
      simp only [Str.Insts.CoreCmpPartialEqStr.eq, hv, eq_comm])
  have h1 : ((List.find? (fun e => decide (nameBytes e.1 = k.val))
      (hs.elements.map fun x => (x, ()))).map Prod.snd).isSome =
      decide (k.val ∈ hs.elements.map nameBytes) := by
    rw [isSome_map_find?, List.map_map]; rfl
  have h2 : (hs.elements.map fun x => (x, ())).eraseP (fun e => decide (nameBytes e.1 = k.val)) =
      (hs.elements.map fun x => (x, ())).filter (fun e => decide (nameBytes e.1 ≠ k.val)) :=
    Proofs.External.List.eraseP_eq_filter (fun e : CowStr × Unit => nameBytes e.1) k.val _
      (by rw [List.map_map]; exact hd)
  have h3 : ((hs.elements.map fun x => (x, ())).filter
      (fun e => decide (nameBytes e.1 ≠ k.val))).map Prod.fst =
      hs.elements.filter fun d => nameBytes d ≠ k.val := by
    rw [List.filter_map, List.map_map]
    exact List.map_id _
  simp only [std.collections.hash.set.HashSet.remove, hr, bind_ok, uncurry_apply_pair, h2, h1, h3]

end Proofs.External.Cow
