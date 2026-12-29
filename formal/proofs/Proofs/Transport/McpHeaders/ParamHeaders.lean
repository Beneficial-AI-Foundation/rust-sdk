/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Bytes
public import Defs.Meta
public import Defs.Sampling
public import Defs.Skill
public import Proofs.Defs.ParamHeaders
public import Proofs.External.Base64Std
public import Proofs.External.Meta
public import Proofs.External.MetadataResolver
public import Proofs.External.Vec
public import Proofs.Model.Meta.Common

@[expose] public section

/-!
# Spec theorems for the x-mcp-header annotation checks of `mcp_headers.rs` (PA01–PA10, PAC1–PAC5)

The 15 statements about the ten functions `extract_name` (PA08), `primitive_to_string` (PA09),
`property_annotations` (PA02), `collect_property_annotations` (PA03), `param_header_annotations`
(PA04), `value_at` (PA10), `validate_param_header_annotations` (PA01), `has_off_chain_annotation`
(PA05), `schema_map_has_off_chain_annotation` (PA06) and `subschema_has_off_chain_annotation` (PA07)
of `crates/rmcp/src/transport/common/mcp_headers.rs` and their companions PAC1–PAC5, drafted by AI
(Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-28 and signed off by the spec owner (Hoang
Le Truong) on 2026-12-28 with their theorem docstrings (decision PAD18; the draft
`formal/specs/Drafts/ParamHeaders.lean` at `c186c76`, sha256
`908ec21a4399d21448cfdaf4c9917535ad9a382f5fc61352ba7033b5043d49f8`, removed at incorporation), from
which the statements and their docstrings are copied byte for byte (checked mechanically). The
prover of a statement was not its drafter. All 15 are internal and restated in
`formal/proofs/Proofs/Internal/Transport/Common/McpHeaders.lean`, whose section on PA01–PA10 gives
the targets, the line convention, the translated configuration, what the results are relative to,
the premises, the exceptions and the observations. The definitions are in
`formal/proofs/Proofs/Defs/ParamHeaders.lean`. Linkage: `patch-30` for all ten (hunks N, G, P, C,
H, V, A and O, with the functions of the module `prim`, whose models are exact).

Source: "crates/rmcp/src/transport/common/mcp_headers.rs", lines 34–46 (PA08), 49–56 (PA09),
112–116 (PA02), 118–138 (PA03), 141–149 (PA04), 152–154 (PA10), 163–200 (PA01), 207–218 (PA05),
222–227 (PA06) and 230–238 (PA07) at upstream `7caec76`; patched 34–53, 65–77, 131–135, 137–151,
187–194, 213–216, 237–251, 288–292, 319–326 and 345–355.

**Proofs.** By unfolding the translated bodies over the exact models, with one equation per
translated function: under the size premises each function returns `ok` of the value of its
definition. The ten `partial_fixpoint` definitions (PA03 with `collect_property_entries`,
`push_param_header_annotations`, `value_at_keys`, PA05–PA07 and the three loops of hunk O) are
unfolded through their equation lemmas, by recursion on the keys, entries, annotations or items
left; the loop of PA01 through its body. PA10 rests on `value_at_eq` and `keysWalk_eq_valueAt` (PAC1
and PAC2 on `value_at_eq` and `keysWalk_append`); PA05–PA07 on the mutual equations
`subschema_has_off_chain_annotation_eq`, `entries_have_off_chain_annotation_eq`,
`schema_map_has_off_chain_annotation_eq`, `schemas_have_off_chain_annotation_eq` and
`items_have_off_chain_annotation_eq`, and PAC3 on `offChainInSchema_eq_true_iff`, both directions of
the scan relation; PA02 and PA03 on the collections `collectsTo_collect_property_annotations_some`
and `collectsTo_collect_property_entries`; PA04 on `push_param_header_annotations_eq`; PA01 on
`check_annotation_eq` (the set `seen` holds the lower-cased headers of the earlier annotations,
`mem_iff_any_lowerHeader`) and `validate_param_header_annotations_loop_eq`, and PAC4 on
`validationResult_eq_ok_iff`; PAC5 is about the definitions alone
(`map_filterMap_headerPair_eq_map_lowerHeader`). The helper lemmas are private to this file.

A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and that
its result satisfies `P`. The statements are in Rust source order, the companions PAC1–PAC5 last.
-/

open Aeneas Aeneas.Std Result
open rmcp

set_option autoImplicit false

open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)
open Defs.Meta (JsonObject KeysFit)
open Defs.ParamHeaders
open serde_json.value (Value)

namespace Proofs.Transport.McpHeaders.ParamHeaders

open ExtModel Proofs.External.Utf8
open Aeneas.Data.ListN (ListN)
open rmcp.transport.common.mcp_headers (PropertyAnnotation)

/-! ### Values inside a value -/

/-- A value is inside the entries exactly when it is a subvalue of the value of one of them. -/
private theorem mem_entryValues {es : List (String × Value)} {x : Value} :
    x ∈ entryValues es ↔ ∃ e ∈ es, x ∈ subvalues e.2 := by
  induction es with
  | nil => simp [entryValues]
  | cons e rest ih =>
    obtain ⟨k, v⟩ := e
    simp only [entryValues, List.cons_append, List.mem_cons, List.mem_append, ih, subvalues,
      or_and_right, exists_or, exists_eq_left, or_assoc]

/-- A value is inside the items of an array exactly when it is a subvalue of one of them. -/
private theorem mem_itemValues {n : Nat} {items : ListN Value n} {x : Value} :
    x ∈ itemValues items ↔ ∃ w ∈ items.toList, x ∈ subvalues w := by
  induction items with
  | nil => simp [itemValues, ListN.toList]
  | cons v vs ih =>
    simp only [itemValues, List.cons_append, List.mem_cons, List.mem_append, ih, subvalues,
      ListN.toList, or_and_right, exists_or, exists_eq_left, or_assoc]

mutual
/-- The values inside a value that is inside `v` are inside `v`. -/
private theorem innerValues_subset_of_mem :
    ∀ (v w : Value), w ∈ innerValues v → innerValues w ⊆ innerValues v
  | .Array ⟨⟨_, items, _⟩⟩, w, h => by
    rw [innerValues] at h ⊢
    exact innerValues_subset_itemValues_of_mem items w h
  | .Object ⟨entries⟩, w, h => by
    rw [innerValues] at h ⊢
    exact innerValues_subset_entryValues_of_mem entries w h
  | .Null, w, h => by simp [innerValues] at h
  | .Bool _, w, h => by simp [innerValues] at h
  | .Number _, w, h => by simp [innerValues] at h
  | .String _, w, h => by simp [innerValues] at h

/-- The values inside a value that is inside the items are inside the items. -/
private theorem innerValues_subset_itemValues_of_mem : ∀ {n : Nat} (items : ListN Value n)
    (w : Value),
    w ∈ itemValues items → innerValues w ⊆ itemValues items
  | _, .nil, w, h => by simp [itemValues] at h
  | _, .cons v vs, w, h => by
    rw [itemValues] at h ⊢
    intro u hu
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hu)
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (innerValues_subset_of_mem v w h hu))
    · exact List.mem_append_right _ (innerValues_subset_itemValues_of_mem vs w h hu)

/-- The values inside a value that is inside the entries are inside the entries. -/
private theorem innerValues_subset_entryValues_of_mem : ∀ (es : List (String × Value)) (w : Value),
    w ∈ entryValues es → innerValues w ⊆ entryValues es
  | [], w, h => by simp [entryValues] at h
  | (_, v) :: rest, w, h => by
    rw [entryValues] at h ⊢
    intro u hu
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hu)
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (innerValues_subset_of_mem v w h hu))
    · exact List.mem_append_right _ (innerValues_subset_entryValues_of_mem rest w h hu)
end

/-- The subvalues of a subvalue of `v` are subvalues of `v`. -/
private theorem subvalues_subset_of_mem {v w : Value} (h : w ∈ subvalues v) :
    subvalues w ⊆ subvalues v := by
  rcases List.mem_cons.1 h with rfl | h
  · exact List.Subset.refl _
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons_of_mem _ (innerValues_subset_of_mem v w h hu)

/-- The value of an entry of an object is a subvalue of the object. -/
private theorem mem_subvalues_of_mem_entries {m : JsonObject} {e : String × Value}
    (h : e ∈ m.entries) :
    e.2 ∈ subvalues (.Object m) := by
  obtain ⟨es⟩ := m
  exact List.mem_cons_of_mem _ (by
    rw [innerValues]; exact mem_entryValues.2 ⟨e, h, List.mem_cons_self⟩)

/-- An item of an array is a subvalue of the array. -/
private theorem mem_subvalues_of_mem_items {a : alloc.vec.Vec Value} {w : Value} (h : w ∈ a.val) :
    w ∈ subvalues (.Array a) := by
  obtain ⟨⟨n, items, hb⟩⟩ := a
  exact List.mem_cons_of_mem _ (by
    rw [innerValues]; exact mem_itemValues.2 ⟨w, h, List.mem_cons_self⟩)

/-- The value that `member` finds is a subvalue. -/
private theorem mem_subvalues_of_member_eq_some {v w : Value} {k : List U8}
    (h : member v k = some w) :
    w ∈ subvalues v := by
  cases v with
  | Object m =>
    simp only [member, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact mem_subvalues_of_mem_entries (List.mem_of_find?_eq_some he)
  | _ => simp [member] at h

/-- The keys premise (K) holds for every subvalue. -/
private theorem KeysFitIn.mono {v w : Value} (h : KeysFitIn v) (hw : w ∈ subvalues v) :
    KeysFitIn w :=
  fun m hm => h m (subvalues_subset_of_mem hw hm)

/-- The texts premise (T) holds for every subvalue. -/
private theorem TextsFitIn.mono {v w : Value} (h : TextsFitIn v) (hw : w ∈ subvalues v) :
    TextsFitIn w :=
  ⟨KeysFitIn.mono h.1 hw, fun s hs => h.2 s (subvalues_subset_of_mem hw hs)⟩

/-- The keys premise (K) of an object gives `KeysFit` of its map. -/
private theorem KeysFitIn.keysFit {m : JsonObject} (h : KeysFitIn (.Object m)) : KeysFit m :=
  h m List.mem_cons_self

/-- The keys premise (K) of a value: if it is an object, its map satisfies `KeysFit`, the premise
of the model of `Map::get`. -/
private theorem keysFit_of_keysFitIn {v : Value} (h : KeysFitIn v) :
    ∀ m, v = .Object m → KeysFit m := by
  rintro m rfl
  exact KeysFitIn.keysFit h

/-! ### `value_get` -/

/-- `value_get` (hunk G) is `member`, by exact bytes, when the keys of an object fit. -/
private theorem value_get_eq (v : Value) (key : Str) (h : ∀ m, v = .Object m → KeysFit m) :
    transport.common.mcp_headers.value_get v key = ok (member v key.val) := by
  cases v with
  | Object m =>
    simp only [transport.common.mcp_headers.value_get, serde_json.value.Value.as_object, bind_ok,
      serde_json.map.MapStringValue.get, Proofs.External.Meta.find_str key m.entries (h m rfl)]
    rfl
  | _ => simp only [transport.common.mcp_headers.value_get, serde_json.value.Value.as_object,
      bind_ok, member]

/-- The bytes of a string literal `toStr s` are `Defs.utf8Bytes s`
(`Proofs.External.Utf8.toStr_val`, in the form of the definitions). -/
private theorem toStr_val_eq (s : String) (h : s.toByteArray.size ≤ U32.max) :
    (toStr s h).val = utf8Bytes s :=
  toStr_val s h

/-! ### PA10 `value_at` -/

/-- The lookup of `value_at_keys`, over a list of keys. -/
private def keysWalk : Value → List Str → Result (Option Value)
  | v, [] => ok (some v)
  | v, k :: ks => do
    let o ← transport.common.mcp_headers.value_get v k
    match o with
    | none => ok none
    | some w => keysWalk w ks

/-- The loop `value_at_keys` (hunk V) from position `i` of the slice is `keysWalk` of the keys
from `i` on, by recursion on the number of keys left. -/
private theorem value_at_keys_eq (s : Slice Str) :
    ∀ (n i : Nat) (v : Value), s.val.length - i = n →
      transport.common.mcp_headers.value_at_keys v ⟨s, i⟩ = keysWalk v (s.val.drop i)
  | 0, i, v, hn => by
    have hge : s.val.length ≤ i := by omega
    rw [transport.common.mcp_headers.value_at_keys.eq_1,
      core.slice.iter.IteratorSliceIter.next_eq_none_of_le s i hge, bind_ok,
      List.drop_eq_nil_of_le hge]
    rfl
  | n + 1, i, v, hn => by
    have hlt : i < s.val.length := by omega
    rw [transport.common.mcp_headers.value_at_keys.eq_1,
      core.slice.iter.IteratorSliceIter.next_eq_some_of_lt s i hlt, bind_ok,
      List.drop_eq_getElem_cons hlt, keysWalk]
    have ih : ∀ w, transport.common.mcp_headers.value_at_keys w ⟨s, i + 1⟩ =
        keysWalk w (s.val.drop (i + 1)) := fun w => value_at_keys_eq s n (i + 1) w (by omega)
    simp only [uncurry_apply_pair, ih]
    congr 1

/-- `value_at` is `keysWalk` of the keys of the path. -/
private theorem value_at_eq (arguments : Value) (path : Slice Str) :
    transport.common.mcp_headers.value_at arguments path = keysWalk arguments path.val := by
  rw [transport.common.mcp_headers.value_at, core.slice.Slice.iter, bind_ok,
    value_at_keys_eq path _ 0 arguments rfl, List.drop_zero]

/-- Under (K), `keysWalk` returns `ok` of `valueAt` of the key bytes. -/
private theorem keysWalk_eq_valueAt : ∀ (l : List Str) (v : Value), KeysFitIn v →
    keysWalk v l = ok (valueAt v (l.map (·.val)))
  | [], v, _ => rfl
  | k :: ks, v, h => by
    rw [keysWalk, value_get_eq v k (keysFit_of_keysFitIn h), bind_ok, List.map_cons, valueAt]
    cases hm : member v k.val with
    | none => rfl
    | some w =>
      exact keysWalk_eq_valueAt ks w (KeysFitIn.mono h (mem_subvalues_of_member_eq_some hm))

/-- `keysWalk` of `l₁ ++ l₂` walks `l₁`, then `l₂` from its result. -/
private theorem keysWalk_append : ∀ (l₁ l₂ : List Str) (v : Value),
    keysWalk v (l₁ ++ l₂) =
      (do
        let r ← keysWalk v l₁
        match r with
        | none => ok none
        | some w => keysWalk w l₂)
  | [], l₂, v => by rw [List.nil_append, keysWalk, bind_ok]
  | k :: ks, l₂, v => by
    rw [List.cons_append, keysWalk, keysWalk, Std.bind_assoc]
    congr 1
    funext o
    cases o with
    | none => rw [bind_ok]
    | some w => exact keysWalk_append ks l₂ w

/-! ### Strings -/

/-- `Defs.utf8Bytes` is injective (`Proofs.External.Utf8.utf8_injective`), as an `iff`. -/
private theorem utf8Bytes_inj {s t : String} : utf8Bytes s = utf8Bytes t ↔ s = t :=
  ⟨utf8_injective, fun h => h ▸ rfl⟩

/-- `Value::as_str` of a string that fits: `Some` of a `Str` with its bytes. -/
private theorem exists_as_str_eq_ok (s : String) (h : UsizeFits s) :
    ∃ t : Str, serde_json.value.Value.as_str (.String s) = ok (some t) ∧ t.val = utf8Bytes s := by
  obtain ⟨r, hr, t, rfl, ht⟩ := Proofs.External.WP.exists_ok_of_spec
    (Proofs.External.Meta.serde_json.value.Value.as_str_string_spec s h)
  exact ⟨t, hr, ht⟩

/-- `Value::as_str` of a value that is not a string: `None`. -/
private theorem as_str_eq_none_of_not_string (v : Value) (h : ∀ s, v ≠ .String s) :
    serde_json.value.Value.as_str v = ok none :=
  Proofs.External.Meta.serde_json.value.Value.as_str_eq_none v h

/-! ### PA08 -/

/-- A translated `if c { true } else { false }` is `ok` of `c`. -/
private theorem ite_decide_ok_false (a : Prop) [Decidable a] :
    (if decide a = true then ok true else ok false : Result Bool) = ok (decide a) := by
  by_cases ha : a <;> simp [ha]

/-- A translated `if c { true } else { d }` is `ok` of `c ∨ d`. -/
private theorem ite_decide_ok_decide (a b : Prop) [Decidable a] [Decidable b] :
    (if decide a = true then ok true else ok (decide b) : Result Bool) = ok (decide (a ∨ b)) := by
  by_cases ha : a <;> simp [ha]

/-- A computation equal to `ok y` meets every postcondition that `y` satisfies. -/
private theorem spec_of_eq_ok {α : Type} {x : Result α} {y : α} {P : α → Prop} (h : x = ok y)
    (hp : P y) : x ⦃ r => P r ⦄ := by
  rw [h, WP.spec_ok]
  exact hp

/-- The `?` operator on `Some v` continues with `v`. -/
private theorem branch_some {T : Type} (v : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v) =
      ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

/-! ### PA05–PA07 -/

/-- `String::as_str` of a key that fits: a `Str` with its bytes. -/
private theorem exists_as_str_key_eq_ok (key : String) (h : UsizeFits key) :
    ∃ s : Str, alloc.string.String.as_str key = ok s ∧ s.val = utf8Bytes key :=
  Proofs.External.WP.exists_ok_of_spec (alloc.string.String.as_str_spec key h)

/-- `==` of a `Str` holding the bytes of `key` with a literal: whether `key` is the literal. -/
private theorem eq_toStr_eq {s : Str} {key : String} (hs : s.val = utf8Bytes key) (lit : String)
    (h : lit.toByteArray.size ≤ U32.max) :
    Str.Insts.CoreCmpPartialEqStr.eq s (toStr lit h) = ok (decide (key = lit)) := by
  rw [Str.Insts.CoreCmpPartialEqStr.eq_eq, hs, toStr_val_eq]
  simp only [utf8Bytes_inj]

/-- A translated `if c { true } else { r }` on Booleans is `ok (c || r)`. -/
private theorem ite_ok_true_ok (c r : Bool) :
    (if c = true then ok true else ok r : Result Bool) = ok (c || r) := by
  cases c <;> rfl

/-- The keys premise (K) of an object: the key of each entry fits and (K) holds for its value. -/
private theorem entries_keysFit {entries : List (String × Value)}
    (h : KeysFitIn (.Object ⟨entries⟩)) :
    ∀ e ∈ entries, UsizeFits e.1 ∧ KeysFitIn e.2 :=
  fun e he => ⟨KeysFitIn.keysFit h e he,
    KeysFitIn.mono h (mem_subvalues_of_mem_entries (m := ⟨entries⟩) he)⟩

mutual
/-- PA07 as an equation: under (K), `subschema_has_off_chain_annotation` returns
`offChainInValue`. -/
private theorem subschema_has_off_chain_annotation_eq :
    ∀ (v : Value) (onChain : Bool), KeysFitIn v →
    transport.common.mcp_headers.subschema_has_off_chain_annotation v onChain =
      ok (offChainInValue onChain v)
  | .Object ⟨entries⟩, onChain, h => by
    rw [transport.common.mcp_headers.subschema_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, bind_ok,
      transport.common.mcp_headers.has_off_chain_annotation.eq_1,
      serde_json.map.MapStringValue.iter]
    rw [offChainInValue]
    exact entries_have_off_chain_annotation_eq entries onChain (entries_keysFit h)
  | .Array ⟨⟨n, items, hb⟩⟩, onChain, h => by
    rw [transport.common.mcp_headers.subschema_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, serde_json.value.Value.as_array, bind_ok,
      core.slice.Slice.iter]
    rw [offChainInValue]
    exact items_have_off_chain_annotation_eq items _ 0
        (by rw [List.drop_zero, alloc.vec.Vec.deref, Slice.from_val]; rfl)
      (fun w hw =>
      KeysFitIn.mono h (mem_subvalues_of_mem_items (a := ⟨⟨n, items, hb⟩⟩) hw))
  | .Null, onChain, _ => by
    rw [transport.common.mcp_headers.subschema_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, serde_json.value.Value.as_array, bind_ok,
      offChainInValue]
  | .Bool _, onChain, _ => by
    rw [transport.common.mcp_headers.subschema_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, serde_json.value.Value.as_array, bind_ok,
      offChainInValue]
  | .Number _, onChain, _ => by
    rw [transport.common.mcp_headers.subschema_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, serde_json.value.Value.as_array, bind_ok,
      offChainInValue]
  | .String _, onChain, _ => by
    rw [transport.common.mcp_headers.subschema_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, serde_json.value.Value.as_array, bind_ok,
      offChainInValue]

/-- The loop over the entries of a schema (hunk O, `entries_have_off_chain_annotation`) returns
`offChainInEntries`, when each key fits and (K) holds for each value. -/
private theorem entries_have_off_chain_annotation_eq : ∀ (entries : List (String × Value))
    (onChain : Bool),
    (∀ e ∈ entries, UsizeFits e.1 ∧ KeysFitIn e.2) →
    transport.common.mcp_headers.entries_have_off_chain_annotation ⟨entries⟩ onChain =
      ok (offChainInEntries onChain entries)
  | [], onChain, _ => by
    rw [transport.common.mcp_headers.entries_have_off_chain_annotation.eq_1]
    simp only [
        serde_json.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAStringSharedAValue.next,
      bind_ok, uncurry_apply_pair, offChainInEntries]
  | (key, value) :: rest, onChain, h => by
    have hk := h (key, value) List.mem_cons_self
    obtain ⟨s, hs, hsv⟩ := exists_as_str_key_eq_ok key hk.1
    have hmap : ∀ b, transport.common.mcp_headers.schema_map_has_off_chain_annotation value b =
        ok (offChainInMap b value) := fun b => schema_map_has_off_chain_annotation_eq value b hk.2
    have hsub := subschema_has_off_chain_annotation_eq value false hk.2
    have hrest := entries_have_off_chain_annotation_eq rest onChain
        (fun e he => h e (List.mem_cons_of_mem _ he))
    rw [transport.common.mcp_headers.entries_have_off_chain_annotation.eq_1]
    simp only [
        serde_json.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAStringSharedAValue.next,
      bind_ok, uncurry_apply_pair, hs, eq_toStr_eq hsv, hmap, hsub, offChainInEntries]
    by_cases h0 : key = "x-mcp-header"
    · subst h0
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, ite_ok_true_ok]
      cases onChain <;> rfl
    by_cases h1 : key = "properties"
    · subst h1
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, ite_ok_true_ok]
    by_cases h2 : key = "$defs"
    · subst h2
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, ite_ok_true_ok]
    by_cases h3 : key = "definitions"
    · subst h3
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, or_true, ite_ok_true_ok]
    by_cases h4 : key = "dependencies"
    · subst h4
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, or_true, ite_ok_true_ok]
    by_cases h5 : key = "dependentSchemas"
    · subst h5
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, or_true, ite_ok_true_ok]
    by_cases h6 : key = "patternProperties"
    · subst h6
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, or_true, ite_ok_true_ok]
    by_cases h7 : key = "default"
    · subst h7
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, Bool.false_or]
    by_cases h8 : key = "const"
    · subst h8
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, or_true, Bool.false_or]
    by_cases h9 : key = "enum"
    · subst h9
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, or_true, Bool.false_or]
    by_cases h10 : key = "examples"
    · subst h10
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, or_true, Bool.false_or]
    by_cases h11 : key = "dependentRequired"
    · subst h11
      simp only [String.reduceEq, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, or_true, Bool.false_or]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, decide_false, ite_false,
        Bool.false_eq_true, bind_ok, uncurry_apply_pair, hrest, keyClass, List.mem_cons,
        List.not_mem_nil, or_false, ite_ok_true_ok]

/-- PA06 as an equation: under (K), `schema_map_has_off_chain_annotation` returns
`offChainInMap`. -/
private theorem schema_map_has_off_chain_annotation_eq :
    ∀ (v : Value) (onChain : Bool), KeysFitIn v →
    transport.common.mcp_headers.schema_map_has_off_chain_annotation v onChain =
      ok (offChainInMap onChain v)
  | .Object ⟨entries⟩, onChain, h => by
    rw [transport.common.mcp_headers.schema_map_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, bind_ok, serde_json.map.MapStringValue.values]
    rw [offChainInMap]
    exact schemas_have_off_chain_annotation_eq entries onChain
        (fun e he => (entries_keysFit h e he).2)
  | .Array _, onChain, _ => by
    rw [transport.common.mcp_headers.schema_map_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, bind_ok, offChainInMap]
  | .Null, onChain, _ => by
    rw [transport.common.mcp_headers.schema_map_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, bind_ok, offChainInMap]
  | .Bool _, onChain, _ => by
    rw [transport.common.mcp_headers.schema_map_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, bind_ok, offChainInMap]
  | .Number _, onChain, _ => by
    rw [transport.common.mcp_headers.schema_map_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, bind_ok, offChainInMap]
  | .String _, onChain, _ => by
    rw [transport.common.mcp_headers.schema_map_has_off_chain_annotation.eq_1]
    simp only [serde_json.value.Value.as_object, bind_ok, offChainInMap]

/-- The loop over the values of a schema map (hunk O, `schemas_have_off_chain_annotation`)
returns `offChainInMapValues`, when (K) holds for each value. -/
private theorem schemas_have_off_chain_annotation_eq : ∀ (entries : List (String × Value))
    (onChain : Bool),
    (∀ e ∈ entries, KeysFitIn e.2) →
    transport.common.mcp_headers.schemas_have_off_chain_annotation ⟨entries.map Prod.snd⟩ onChain =
      ok (offChainInMapValues onChain entries)
  | [], onChain, _ => by
    rw [transport.common.mcp_headers.schemas_have_off_chain_annotation.eq_1]
    simp only [List.map_nil,
      serde_json.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAValue.next, bind_ok,
      uncurry_apply_pair, offChainInMapValues]
  | (k, v) :: rest, onChain, h => by
    have hsub := subschema_has_off_chain_annotation_eq v onChain (h (k, v) List.mem_cons_self)
    have hrest := schemas_have_off_chain_annotation_eq rest onChain
        (fun e he => h e (List.mem_cons_of_mem _ he))
    rw [transport.common.mcp_headers.schemas_have_off_chain_annotation.eq_1]
    simp only [List.map_cons,
      serde_json.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAValue.next, bind_ok,
      uncurry_apply_pair, hsub, hrest, offChainInMapValues, ite_ok_true_ok]

/-- The loop over the items of an array from position `i` (hunk O,
`items_have_off_chain_annotation`) returns `offChainInItems` of the items left, when (K) holds
for each. -/
private theorem items_have_off_chain_annotation_eq : ∀ {n : Nat} (items : ListN Value n)
    (s : Slice Value) (i : Nat),
    s.val.drop i = items.toList → (∀ w ∈ items.toList, KeysFitIn w) →
    transport.common.mcp_headers.items_have_off_chain_annotation ⟨s, i⟩ =
      ok (offChainInItems items)
  | _, .nil, s, i, hd, _ => by
    have hge : s.val.length ≤ i := by
      have := congrArg List.length hd
      simp only [List.length_drop, ListN.toList, List.length_nil] at this
      omega
    rw [transport.common.mcp_headers.items_have_off_chain_annotation.eq_1,
      core.slice.iter.IteratorSliceIter.next_eq_none_of_le s i hge, bind_ok]
    simp only [uncurry_apply_pair, offChainInItems]
  | _, .cons v vs, s, i, hd, h => by
    have hlt : i < s.val.length := by
      have := congrArg List.length hd
      simp only [List.length_drop, ListN.toList, List.length_cons] at this
      omega
    rw [List.drop_eq_getElem_cons hlt] at hd
    simp only [ListN.toList, List.cons.injEq] at hd
    have hsub := subschema_has_off_chain_annotation_eq v false (h v (by simp [ListN.toList]))
    have hrest := items_have_off_chain_annotation_eq vs s (i + 1) hd.2
        (fun w hw => h w (by simp [ListN.toList, hw]))
    rw [transport.common.mcp_headers.items_have_off_chain_annotation.eq_1,
      core.slice.iter.IteratorSliceIter.next_eq_some_of_lt s i hlt, bind_ok]
    simp only [uncurry_apply_pair, hd.1, hsub, bind_ok, hrest, offChainInItems, ite_ok_true_ok]
end

/-! ### PAC3 -/

/-- A key is classed as the annotation exactly when it is `x-mcp-header`. -/
private theorem keyClass_eq_annotation_iff (key : String) : keyClass key = .annotation ↔
    key = "x-mcp-header" := by
  unfold keyClass
  split_ifs <;> simp_all

/-- If one entry alone makes `offChainInEntries` true, so does every list of entries that holds
it. -/
private theorem offChainInEntries_eq_true_of_mem {f : Bool} {e : String × Value} :
    ∀ {es : List (String × Value)}, e ∈ es → offChainInEntries f [e] = true →
      offChainInEntries f es = true
  | [], he, _ => absurd he List.not_mem_nil
  | e' :: rest, he, h => by
    obtain ⟨k, w⟩ := e
    obtain ⟨k', w'⟩ := e'
    rcases List.mem_cons.1 he with he | he
    · rw [← he]
      rw [offChainInEntries, offChainInEntries, Bool.or_false] at h
      rw [offChainInEntries, h, Bool.true_or]
    · rw [offChainInEntries, offChainInEntries_eq_true_of_mem he h, Bool.or_true]

/-- If the value of one entry has an off-chain annotation, `offChainInMapValues` of every list
that holds the entry is true. -/
private theorem offChainInMapValues_eq_true_of_mem {f : Bool} {e : String × Value} :
    ∀ {es : List (String × Value)}, e ∈ es → offChainInValue f e.2 = true →
      offChainInMapValues f es = true
  | [], he, _ => absurd he List.not_mem_nil
  | e' :: rest, he, h => by
    obtain ⟨k', w'⟩ := e'
    rcases List.mem_cons.1 he with rfl | he
    · rw [offChainInMapValues, h, Bool.true_or]
    · rw [offChainInMapValues, offChainInMapValues_eq_true_of_mem he h, Bool.or_true]

/-- If one item has an off-chain annotation (with the chain flag cleared), so do the items. -/
private theorem offChainInItems_eq_true_of_mem {w : Value} :
    ∀ {n : Nat} {l : ListN Value n}, w ∈ l.toList → offChainInValue false w = true →
      offChainInItems l = true
  | _, .nil, hw, _ => by simp [ListN.toList] at hw
  | _, .cons v vs, hw, h => by
    simp only [ListN.toList, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rw [offChainInItems, h, Bool.true_or]
    · rw [offChainInItems, offChainInItems_eq_true_of_mem hw h, Bool.or_true]

/-- `offChainInValue` of an object is `offChainInEntries` of its entries. -/
private theorem offChainInValue_object (f : Bool) (m : JsonObject) :
    offChainInValue f (.Object m) = offChainInEntries f m.entries := by
  obtain ⟨es⟩ := m
  rw [offChainInValue]

/-- If the scan reaches, with the chain flag cleared, an object with the key `x-mcp-header`, then
`offChainInValue` is true. -/
private theorem offChainInValue_eq_true_of_scanReaches {f : Bool} {v : Value} {g : Bool} {u : Value}
    (h : ScanReaches f v g u) (hg : g = false)
    (hu : ∃ m : JsonObject, u = .Object m ∧ ∃ e ∈ m.entries, e.1 = "x-mcp-header") :
    offChainInValue f v = true := by
  induction h with
  | refl onChain v =>
    obtain ⟨m, rfl, e, he, hk⟩ := hu
    subst hg
    rw [offChainInValue_object]
    refine offChainInEntries_eq_true_of_mem he ?_
    obtain ⟨k, w⟩ := e
    simp only at hk
    subst hk
    simp only [offChainInEntries, keyClass, ite_true, Bool.not_false, Bool.or_false]
  | step hstep _ ih =>
    have ihw := ih hg hu
    cases hstep with
    | properties hkey hentry hmember =>
      rw [offChainInValue_object]
      refine offChainInEntries_eq_true_of_mem hentry ?_
      simp only [offChainInEntries, hkey, offChainInMap, Bool.or_false]
      exact offChainInMapValues_eq_true_of_mem hmember ihw
    | schemaMap hkey hentry hmember =>
      rw [offChainInValue_object]
      refine offChainInEntries_eq_true_of_mem hentry ?_
      simp only [offChainInEntries, hkey, offChainInMap, Bool.or_false]
      exact offChainInMapValues_eq_true_of_mem hmember ihw
    | subschema hkey hentry =>
      rw [offChainInValue_object]
      refine offChainInEntries_eq_true_of_mem hentry ?_
      simp only [offChainInEntries, hkey, Bool.or_false]
      exact ihw
    | item hitem =>
      rename_i items _
      obtain ⟨⟨n, l, hb⟩⟩ := items
      rw [offChainInValue]
      exact offChainInItems_eq_true_of_mem hitem ihw

/-- The scan finds an annotation below `v`: some object it reaches with the flag cleared has the
key `x-mcp-header`. -/
private def ScanFinds (f : Bool) (v : Value) : Prop :=
  ∃ m : JsonObject, ScanReaches f v false (.Object m) ∧ ∃ e ∈ m.entries, e.1 = "x-mcp-header"

/-- A step of the scan before a value where the scan finds an annotation. -/
private theorem ScanFinds.step {f g : Bool} {v w : Value} (hs : ScanStep f v g w)
    (h : ScanFinds g w) :
    ScanFinds f v := by
  obtain ⟨m, hr, he⟩ := h
  exact ⟨m, .step hs hr, he⟩

mutual
/-- If `offChainInValue` is true, the scan reaches, with the chain flag cleared, an object with
the key `x-mcp-header`. -/
private theorem scanFinds_of_offChainInValue_eq_true :
    ∀ (v : Value) (f : Bool), offChainInValue f v = true → ScanFinds f v
  | .Object ⟨es⟩, f, h => by
    rw [offChainInValue] at h
    exact scanFinds_of_offChainInEntries_eq_true ⟨es⟩ es (fun _ he => he) f h
  | .Array ⟨⟨n, l, hb⟩⟩, f, h => by
    rw [offChainInValue] at h
    exact scanFinds_of_offChainInItems_eq_true ⟨⟨n, l, hb⟩⟩ l (fun _ hw => hw) f h
  | .Null, f, h => by simp [offChainInValue] at h
  | .Bool _, f, h => by simp [offChainInValue] at h
  | .Number _, f, h => by simp [offChainInValue] at h
  | .String _, f, h => by simp [offChainInValue] at h

/-- The same for entries of an object `m`: if `offChainInEntries` of some of its entries is true,
the scan from `m` finds an annotation. -/
private theorem scanFinds_of_offChainInEntries_eq_true (m : JsonObject) :
    ∀ (es : List (String × Value)),
    (∀ e ∈ es, e ∈ m.entries) → ∀ f : Bool, offChainInEntries f es = true → ScanFinds f (.Object m)
  | [], _, f, h => by simp [offChainInEntries] at h
  | (key, value) :: rest, hsub, f, h => by
    have hmem : (key, value) ∈ m.entries := hsub _ List.mem_cons_self
    rw [offChainInEntries, Bool.or_eq_true] at h
    rcases h with h | h
    · cases hk : keyClass key with
      | annotation =>
        rw [hk] at h
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
        subst h
        exact ⟨m, .refl _ _, (key, value), hmem, (keyClass_eq_annotation_iff key).1 hk⟩
      | properties =>
        rw [hk] at h
        obtain ⟨mes, rfl, p, hp, hf⟩ := scanFinds_of_offChainInMap_eq_true value f h
        exact ScanFinds.step (.properties (map := ⟨mes⟩) hk hmem hp) hf
      | schemaMap =>
        rw [hk] at h
        obtain ⟨mes, rfl, p, hp, hf⟩ := scanFinds_of_offChainInMap_eq_true value false h
        exact ScanFinds.step (.schemaMap (map := ⟨mes⟩) hk hmem hp) hf
      | instanceData =>
        rw [hk] at h
        exact absurd h Bool.false_ne_true
      | subschema =>
        rw [hk] at h
        exact ScanFinds.step (.subschema hk hmem)
            (scanFinds_of_offChainInValue_eq_true value false h)
    · exact scanFinds_of_offChainInEntries_eq_true m rest
        (fun e he => hsub e (List.mem_cons_of_mem _ he))
        f h

/-- The same for a schema map: if `offChainInMap` is true, the map is an object and the scan
finds an annotation from the value of one of its entries. -/
private theorem scanFinds_of_offChainInMap_eq_true :
    ∀ (v : Value) (f : Bool), offChainInMap f v = true →
    ∃ mes : List (String × Value), v = .Object ⟨mes⟩ ∧ ∃ p ∈ mes, ScanFinds f p.2
  | .Object ⟨mes⟩, f, h => by
    rw [offChainInMap] at h
    exact ⟨mes, rfl, scanFinds_of_offChainInMapValues_eq_true mes f h⟩
  | .Array _, f, h => by simp [offChainInMap] at h
  | .Null, f, h => by simp [offChainInMap] at h
  | .Bool _, f, h => by simp [offChainInMap] at h
  | .Number _, f, h => by simp [offChainInMap] at h
  | .String _, f, h => by simp [offChainInMap] at h

/-- The same for the values of a schema map: the scan finds an annotation from one of them. -/
private theorem scanFinds_of_offChainInMapValues_eq_true : ∀ (mes : List (String × Value))
    (f : Bool),
    offChainInMapValues f mes = true → ∃ p ∈ mes, ScanFinds f p.2
  | [], f, h => by simp [offChainInMapValues] at h
  | (k, w) :: rest, f, h => by
    rw [offChainInMapValues, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨(k, w), List.mem_cons_self, scanFinds_of_offChainInValue_eq_true w f h⟩
    · obtain ⟨p, hp, hf⟩ := scanFinds_of_offChainInMapValues_eq_true rest f h
      exact ⟨p, List.mem_cons_of_mem _ hp, hf⟩

/-- The same for items of an array `a`: if `offChainInItems` of some of its items is true, the
scan from `a` finds an annotation. -/
private theorem scanFinds_of_offChainInItems_eq_true (a : alloc.vec.Vec Value) :
    ∀ {n : Nat} (l : ListN Value n),
    (∀ w ∈ l.toList, w ∈ a.val) → ∀ f : Bool, offChainInItems l = true → ScanFinds f (.Array a)
  | _, .nil, _, f, h => by simp [offChainInItems] at h
  | _, .cons v vs, hsub, f, h => by
    rw [offChainInItems, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ScanFinds.step (.item (hsub v (by simp [ListN.toList])))
        (scanFinds_of_offChainInValue_eq_true v false h)
    · exact scanFinds_of_offChainInItems_eq_true a vs
        (fun w hw => hsub w (by simp [ListN.toList, hw])) f h
end

/-- `offChainInSchema` is true exactly when the scan reaches, with the chain flag cleared, an
object with the key `x-mcp-header` (PAC3 for the definitions). -/
private theorem offChainInSchema_eq_true_iff (f : Bool) (schema : JsonObject) :
    offChainInSchema f schema = true ↔ ∃ m : JsonObject,
      ScanReaches f (.Object schema) false (.Object m) ∧ ∃ e ∈ m.entries, e.1 = "x-mcp-header" := by
  rw [offChainInSchema, ← offChainInValue_object]
  exact ⟨fun h => scanFinds_of_offChainInValue_eq_true _ f h,
    fun ⟨m, hr, he⟩ => offChainInValue_eq_true_of_scanReaches hr rfl ⟨m, rfl, he⟩⟩

/-! ### PA02, PA03: the properties chain -/

/-- `List.filterMap` of a cons, with the contribution of the head as an `Option.toList`. -/
private theorem filterMap_cons_eq {α β : Type} (f : α → Option β) (a : α) (l : List α) :
    (a :: l).filterMap f = (f a).toList ++ l.filterMap f := by
  cases h : f a <;> simp [h]

/-- The result of a collection: the path unchanged and `out` extended by the annotations of the
chain. -/
private def CollectsTo (r : Result (alloc.vec.Vec Str × alloc.vec.Vec PropertyAnnotation))
    (path : alloc.vec.Vec Str) (out : alloc.vec.Vec PropertyAnnotation)
    (chain : List (Path × Value)) : Prop :=
  ∃ out' : alloc.vec.Vec PropertyAnnotation, r = ok (path, out') ∧
    ∃ added, out'.val = out.val ++ added ∧
      added.map Annotation.ofPropertyAnnotation = chain.filterMap annotationAt

/-- The chain fits in the vectors, with `n` elements already in `out`. -/
private def ChainFitsIn (chain : List (Path × Value)) (n : Nat) : Prop :=
  (∀ p ∈ chain, p.1.length ≤ Usize.max) ∧ n + (chain.filterMap annotationAt).length ≤ Usize.max

/-- Returning the path and `out` unchanged collects the empty chain. -/
private theorem collectsTo_nil (path : alloc.vec.Vec Str) (out : alloc.vec.Vec PropertyAnnotation) :
    CollectsTo (ok (path, out)) path out [] :=
  ⟨out, rfl, [], by rw [List.append_nil], rfl⟩

/-- `Vec::pop` of `v ++ [x]` returns `Some x` and `v` (from `alloc.vec.Vec.pop_spec`). -/
private theorem pop_from_append_singleton {α : Type} (A : Type) (v : alloc.vec.Vec α) (x : α)
    (h : (v.val ++ [x]).length ≤ Usize.max) :
    alloc.vec.Vec.pop A (alloc.vec.Vec.from (v.val ++ [x]) h) = ok (some x, v) := by
  obtain ⟨⟨o, w⟩, hr, h1, h2⟩ := Proofs.External.WP.exists_ok_of_spec
    (alloc.vec.Vec.pop_spec A (alloc.vec.Vec.from (v.val ++ [x]) h))
  simp only [alloc.vec.Vec.from_val, List.getLast?_concat, List.dropLast_concat] at h1 h2
  rw [hr, h1, alloc.vec.Vec.ext _ _ h2]

/-- `push_property_annotation` (hunk C) appends the annotation of the property, if it has one
(`annotationAt`), when (K) holds and the result fits. -/
private theorem push_property_annotation_eq (sl : Slice Str) (schema : Value)
    (out : alloc.vec.Vec PropertyAnnotation) (hk : KeysFitIn schema)
    (hlen : out.val.length + (annotationAt (sl.val.map (·.val), schema)).toList.length ≤
      Usize.max) :
    ∃ out1, transport.common.mcp_headers.push_property_annotation sl schema out = ok out1 ∧
      ∃ added, out1.val = out.val ++ added ∧
        added.map Annotation.ofPropertyAnnotation =
          (annotationAt (sl.val.map (·.val), schema)).toList := by
  rw [transport.common.mcp_headers.push_property_annotation,
    value_get_eq schema _ (keysFit_of_keysFitIn hk), bind_ok, toStr_val_eq]
  cases hm : member schema (utf8Bytes "x-mcp-header") with
  | none =>
    exact ⟨out, rfl, [], by rw [List.append_nil], by simp [annotationAt, hm]⟩
  | some header =>
    obtain ⟨v, hv, hvs⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.slice.Slice.to_vec_spec (Shared0T.Insts.CoreCloneClone Str) sl (fun _ _ => rfl))
    have hlt : out.val.length < Usize.max := by
      simp only [annotationAt, hm, Option.map_some, Option.toList_some, List.length_singleton]
        at hlen
      omega
    refine ⟨_, by simp only [hv, bind_ok]; exact Proofs.External.WP.push_eq_ok out _ hlt,
      [{ path := v, schema, header }], by rw [alloc.vec.Vec.from_val], ?_⟩
    simp only [List.map_cons, List.map_nil, annotationAt, hm, Option.map_some,
      Option.toList_some, Annotation.ofPropertyAnnotation, hvs]
    rfl

/-- The bytes of the path names after a push of `s`: those before, then those of `s`. -/
private theorem map_val_from_append_singleton (path : alloc.vec.Vec Str) (s : Str) (h) :
    (alloc.vec.Vec.from (path.val ++ [s]) h).val.map (·.val) =
      path.val.map (·.val) ++ [s.val] := by
  rw [alloc.vec.Vec.from_val, List.map_append, List.map_cons, List.map_nil]

/-- The search for the key `properties` in a cons of entries. -/
private theorem find?_properties_eq (key : String) (v : Value) (rest : List (String × Value)) :
    ((key, v) :: rest).find? (fun e => decide (utf8Bytes e.1 = utf8Bytes "properties")) =
      if key = "properties" then some (key, v)
      else rest.find? (fun e => decide (utf8Bytes e.1 = utf8Bytes "properties")) := by
  by_cases hk : key = "properties"
  · simp [hk]
  · simp [hk, utf8Bytes_inj]

mutual
/-- PA03 for `Some v`: it collects `chainOfProperties` of the path and `v`, under (K) and the
chain bound. -/
private theorem collectsTo_collect_property_annotations_some : ∀ (v : Value)
    (path : alloc.vec.Vec Str)
    (out : alloc.vec.Vec PropertyAnnotation), KeysFitIn v →
    ChainFitsIn (chainOfProperties (path.val.map (·.val)) v) out.val.length →
    CollectsTo (transport.common.mcp_headers.collect_property_annotations (some v) path out) path
      out (chainOfProperties (path.val.map (·.val)) v)
  | .Object ⟨es⟩, path, out, hk, hf => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [serde_json.value.Value.as_object, bind_ok, serde_json.map.MapStringValue.iter]
    rw [chainOfProperties] at hf ⊢
    exact collectsTo_collect_property_entries es path out (entries_keysFit hk) hf
  | .Array _, path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [serde_json.value.Value.as_object, bind_ok, chainOfProperties]
    exact collectsTo_nil path out
  | .Null, path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [serde_json.value.Value.as_object, bind_ok, chainOfProperties]
    exact collectsTo_nil path out
  | .Bool _, path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [serde_json.value.Value.as_object, bind_ok, chainOfProperties]
    exact collectsTo_nil path out
  | .Number _, path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [serde_json.value.Value.as_object, bind_ok, chainOfProperties]
    exact collectsTo_nil path out
  | .String _, path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [serde_json.value.Value.as_object, bind_ok, chainOfProperties]
    exact collectsTo_nil path out

/-- The loop over the property entries (hunk C, `collect_property_entries`) collects
`chainOfEntries`, under (K) and the chain bound. -/
private theorem collectsTo_collect_property_entries : ∀ (es : List (String × Value))
    (path : alloc.vec.Vec Str)
    (out : alloc.vec.Vec PropertyAnnotation), (∀ e ∈ es, UsizeFits e.1 ∧ KeysFitIn e.2) →
    ChainFitsIn (chainOfEntries (path.val.map (·.val)) es) out.val.length →
    CollectsTo (transport.common.mcp_headers.collect_property_entries ⟨es⟩ path out) path out
      (chainOfEntries (path.val.map (·.val)) es)
  | [], path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_entries.eq_1]
    simp only [
        serde_json.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAStringSharedAValue.next,
      bind_ok, uncurry_apply_pair, chainOfEntries]
    exact collectsTo_nil path out
  | (nm, schema) :: rest, path, out, hk, hf => by
    have hk0 := hk (nm, schema) List.mem_cons_self
    obtain ⟨s, hs, hsv⟩ :=
      alloc.string.String.Insts.CoreOpsDerefDerefStr.exists_deref_eq_ok hk0.1
    rw [chainOfEntries] at hf ⊢
    obtain ⟨hf1, hf2⟩ := hf
    have hplen : path.val.length < Usize.max := by
      have := hf1 _ (List.mem_append_left _ List.mem_cons_self)
      simp only [List.length_append, List.length_map, List.length_singleton] at this
      omega
    have hpush := Proofs.External.WP.push_eq_ok path s hplen
    set path1 := alloc.vec.Vec.from (path.val ++ [s])
      (by rw [List.length_append]; exact hplen) with hpath1
    have hn1 : path1.val.map (·.val) = path.val.map (·.val) ++ [utf8Bytes nm] := by
      rw [hpath1, map_val_from_append_singleton, hsv]; rfl
    rw [List.filterMap_append, filterMap_cons_eq] at hf2
    obtain ⟨out1, hout1, added1, hadd1v, hadd1⟩ := push_property_annotation_eq
      (alloc.vec.Vec.deref path1) schema out hk0.2 (by
        rw [alloc.vec.Vec.deref, Slice.from_val, hn1]
        simp only [List.length_append] at hf2
        omega)
    rw [alloc.vec.Vec.deref, Slice.from_val, hn1] at hadd1
    have hl1 := congrArg List.length hadd1
    rw [List.length_map] at hl1
    simp only [List.length_append] at hf2
    obtain ⟨out2, hout2, added2, hadd2v, hadd2⟩ := collectsTo_collect_property_annotations_member
        schema path1 out1 hk0.2
      (by
        rw [hn1]
        refine ⟨fun p hp => hf1 p (List.mem_append_left _ (List.mem_cons_of_mem _ hp)), ?_⟩
        rw [hadd1v, List.length_append]
        omega)
    rw [hn1] at hadd2
    have hl2 := congrArg List.length hadd2
    rw [List.length_map] at hl2
    obtain ⟨out3, hout3, added3, hadd3v, hadd3⟩ :=
      collectsTo_collect_property_entries rest path out2
        (fun e he => hk e (List.mem_cons_of_mem _ he))
        (by
          refine ⟨fun p hp => hf1 p (List.mem_append_right _ hp), ?_⟩
          rw [hadd2v, hadd1v, List.length_append, List.length_append]
          omega)
    have hvg := value_get_eq schema (toStr "properties") (keysFit_of_keysFitIn hk0.2)
    rw [toStr_val_eq] at hvg
    have hpop : alloc.vec.Vec.pop alloc.alloc.Global path1 = ok (some s, path) := by
      rw [hpath1]
      exact pop_from_append_singleton _ path s _
    rw [transport.common.mcp_headers.collect_property_entries.eq_1]
    simp only [
        serde_json.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAStringSharedAValue.next,
      bind_ok, uncurry_apply_pair, hs, hpush, hout1, hvg, hout2, hpop, hout3]
    refine ⟨out3, rfl, added1 ++ added2 ++ added3, ?_, ?_⟩
    · rw [hadd3v, hadd2v, hadd1v, List.append_assoc, List.append_assoc, List.append_assoc]
    · rw [List.filterMap_append, filterMap_cons_eq, List.map_append, List.map_append, hadd1,
        hadd2, hadd3]

/-- The recursion into the `properties` member of a property's schema collects `chainBelow`. -/
private theorem collectsTo_collect_property_annotations_member : ∀ (schema : Value)
    (path : alloc.vec.Vec Str)
    (out : alloc.vec.Vec PropertyAnnotation), KeysFitIn schema →
    ChainFitsIn (chainBelow (path.val.map (·.val)) schema) out.val.length →
    CollectsTo (transport.common.mcp_headers.collect_property_annotations
      (member schema (utf8Bytes "properties")) path out) path out
      (chainBelow (path.val.map (·.val)) schema)
  | .Object ⟨es⟩, path, out, hk, hf => by
    rw [chainBelow] at hf ⊢
    simp only [member]
    exact collectsTo_collect_property_annotations_find? es path out
        (fun e he => (entries_keysFit hk e he).2) hf
  | .Array _, path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [member, bind_ok, chainBelow]
    exact collectsTo_nil path out
  | .Null, path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [member, bind_ok, chainBelow]
    exact collectsTo_nil path out
  | .Bool _, path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [member, bind_ok, chainBelow]
    exact collectsTo_nil path out
  | .Number _, path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [member, bind_ok, chainBelow]
    exact collectsTo_nil path out
  | .String _, path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [member, bind_ok, chainBelow]
    exact collectsTo_nil path out

/-- The same, with the member found by `List.find?` in the entries: it collects
`chainBelowEntries`. -/
private theorem collectsTo_collect_property_annotations_find? : ∀ (es : List (String × Value))
    (path : alloc.vec.Vec Str)
    (out : alloc.vec.Vec PropertyAnnotation), (∀ e ∈ es, KeysFitIn e.2) →
    ChainFitsIn (chainBelowEntries (path.val.map (·.val)) es) out.val.length →
    CollectsTo (transport.common.mcp_headers.collect_property_annotations
      ((es.find? fun e => decide (utf8Bytes e.1 = utf8Bytes "properties")).map Prod.snd) path out)
      path out (chainBelowEntries (path.val.map (·.val)) es)
  | [], path, out, _, _ => by
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [List.find?_nil, Option.map_none, bind_ok, chainBelowEntries]
    exact collectsTo_nil path out
  | (key, v) :: rest, path, out, hk, hf => by
    rw [find?_properties_eq]
    rw [chainBelowEntries] at hf ⊢
    by_cases hkey : key = "properties"
    · simp only [hkey, ite_true, Option.map_some] at hf ⊢
      exact collectsTo_collect_property_annotations_some v path out
          (hk (key, v) List.mem_cons_self) hf
    · simp only [hkey, ite_false] at hf ⊢
      exact collectsTo_collect_property_annotations_find? rest path out
          (fun e he => hk e (List.mem_cons_of_mem _ he)) hf
end

/-! ### Where the annotations come from -/

mutual
/-- A property reached by `chainOfProperties pre v` has a path of `pre` followed by the bytes of
names, and a schema inside `v`. -/
private theorem mem_chainOfProperties : ∀ (pre : Path) (v : Value) (p : Path × Value),
    p ∈ chainOfProperties pre v →
      (∃ names : List String, p.1 = pre ++ names.map utf8Bytes) ∧ p.2 ∈ innerValues v
  | pre, .Object ⟨es⟩, p, h => by
    rw [chainOfProperties] at h
    rw [innerValues]
    exact mem_chainOfEntries pre es p h
  | _, .Array _, _, h => by simp [chainOfProperties] at h
  | _, .Null, _, h => by simp [chainOfProperties] at h
  | _, .Bool _, _, h => by simp [chainOfProperties] at h
  | _, .Number _, _, h => by simp [chainOfProperties] at h
  | _, .String _, _, h => by simp [chainOfProperties] at h

/-- A property reached by `chainOfEntries pre es` has a path of `pre` followed by the bytes of
names, and a schema inside the entries. -/
private theorem mem_chainOfEntries : ∀ (pre : Path) (es : List (String × Value)) (p : Path × Value),
    p ∈ chainOfEntries pre es →
      (∃ names : List String, p.1 = pre ++ names.map utf8Bytes) ∧ p.2 ∈ entryValues es
  | _, [], _, h => by simp [chainOfEntries] at h
  | pre, (prop, schema) :: rest, p, h => by
    rw [chainOfEntries] at h
    rw [entryValues]
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨⟨[prop], by simp⟩, List.mem_append_left _ List.mem_cons_self⟩
      · obtain ⟨⟨names, hn⟩, hm⟩ := mem_chainBelow (pre ++ [utf8Bytes prop]) schema p h
        exact ⟨⟨prop :: names, by simp [hn]⟩,
          List.mem_append_left _ (List.mem_cons_of_mem _ hm)⟩
    · obtain ⟨hn, hm⟩ := mem_chainOfEntries pre rest p h
      exact ⟨hn, List.mem_append_right _ hm⟩

/-- A property reached by `chainBelow path schema` has a path of `path` followed by the bytes of
names, and a schema inside `schema`. -/
private theorem mem_chainBelow : ∀ (path : Path) (schema : Value) (p : Path × Value),
    p ∈ chainBelow path schema →
      (∃ names : List String, p.1 = path ++ names.map utf8Bytes) ∧ p.2 ∈ innerValues schema
  | path, .Object ⟨es⟩, p, h => by
    rw [chainBelow] at h
    rw [innerValues]
    exact mem_chainBelowEntries path es p h
  | _, .Array _, _, h => by simp [chainBelow] at h
  | _, .Null, _, h => by simp [chainBelow] at h
  | _, .Bool _, _, h => by simp [chainBelow] at h
  | _, .Number _, _, h => by simp [chainBelow] at h
  | _, .String _, _, h => by simp [chainBelow] at h

/-- A property reached by `chainBelowEntries path es` has a path of `path` followed by the bytes
of names, and a schema inside the entries. -/
private theorem mem_chainBelowEntries : ∀ (path : Path) (es : List (String × Value))
    (p : Path × Value),
    p ∈ chainBelowEntries path es →
      (∃ names : List String, p.1 = path ++ names.map utf8Bytes) ∧ p.2 ∈ entryValues es
  | _, [], _, h => by simp [chainBelowEntries] at h
  | path, (key, v) :: rest, p, h => by
    rw [chainBelowEntries] at h
    rw [entryValues]
    split_ifs at h
    · obtain ⟨hn, hm⟩ := mem_chainOfProperties path v p h
      exact ⟨hn, List.mem_append_left _ (List.mem_cons_of_mem _ hm)⟩
    · obtain ⟨hn, hm⟩ := mem_chainBelowEntries path rest p h
      exact ⟨hn, List.mem_append_right _ hm⟩
end

/-- `Defs.Skill.mapLookup` is the `List.find?` of the key bytes. -/
private theorem mapLookup_eq (m : JsonObject) (k : String) :
    Defs.Skill.mapLookup m k =
      (m.entries.find? fun e => decide (utf8Bytes e.1 = utf8Bytes k)).map Prod.snd := by
  unfold Defs.Skill.mapLookup
  congr 2
  funext e
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, utf8Bytes_inj]

/-- The value that `mapLookup` finds is a subvalue of the object. -/
private theorem mem_subvalues_of_mapLookup_eq_some {m : JsonObject} {k : String} {v : Value}
    (h : Defs.Skill.mapLookup m k = some v) : v ∈ subvalues (.Object m) := by
  unfold Defs.Skill.mapLookup at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  exact mem_subvalues_of_mem_entries (List.mem_of_find?_eq_some he)

/-- An annotation of PA02 has a path of the bytes of names, a schema inside the input schema and
a header inside its schema. -/
private theorem mem_annotations {s : JsonObject} {a : Annotation} (h : a ∈ annotations s) :
    (∃ names : List String, a.path = names.map utf8Bytes) ∧ a.schema ∈ subvalues (.Object s) ∧
      a.header ∈ subvalues a.schema := by
  unfold annotations annotationsUnder at h
  obtain ⟨p, hp, hpa⟩ := List.mem_filterMap.1 h
  cases hv : Defs.Skill.mapLookup s "properties" with
  | none => simp [hv, chainUnder] at hp
  | some v =>
    rw [hv, chainUnder] at hp
    obtain ⟨⟨names, hn⟩, hm⟩ := mem_chainOfProperties [] v p hp
    unfold annotationAt at hpa
    simp only [Option.map_eq_some_iff] at hpa
    obtain ⟨header, hh, rfl⟩ := hpa
    refine ⟨⟨names, by rw [hn, List.nil_append]⟩, ?_, mem_subvalues_of_member_eq_some hh⟩
    exact subvalues_subset_of_mem (mem_subvalues_of_mapLookup_eq_some hv)
        (List.mem_cons_of_mem _ hm)

/-! ### PA02, PA04 -/

/-- PA02 as an equation: under (K) and (C), `property_annotations` returns a vector whose
annotations are `annotations s`. -/
private theorem property_annotations_eq (s : JsonObject) (hk : KeysFitIn (.Object s))
    (hc : AnnotationsFit s) :
    ∃ v : alloc.vec.Vec PropertyAnnotation,
      transport.common.mcp_headers.property_annotations s = ok v ∧
        v.val.map Annotation.ofPropertyAnnotation = annotations s := by
  have hget : serde_json.map.MapStringValue.get rmcp.alloc.string.String.Insts.CoreBorrowBorrowStr
      rmcp.Str.Insts.CoreCmpOrd rmcp.Str.Insts.CoreCmpEq rmcp.Str.Insts.CoreHashHash s
      (toStr "properties") = ok (Defs.Skill.mapLookup s "properties") := by
    rw [serde_json.map.MapStringValue.get,
      Proofs.External.Meta.find_str _ s.entries (KeysFitIn.keysFit hk), toStr_val_eq,
      mapLookup_eq]
    rfl
  rw [transport.common.mcp_headers.property_annotations, hget, bind_ok]
  cases hv : Defs.Skill.mapLookup s "properties" with
  | none =>
    rw [transport.common.mcp_headers.collect_property_annotations.eq_def]
    simp only [bind_ok, uncurry_apply_pair]
    refine ⟨_, rfl, ?_⟩
    simp [alloc.vec.Vec.new, annotations, annotationsUnder, hv, chainUnder]
  | some v =>
    have hc' : ChainFitsIn (chainOfProperties ((alloc.vec.Vec.new Str).val.map (·.val)) v)
        (alloc.vec.Vec.new PropertyAnnotation).val.length := by
      unfold AnnotationsFit ChainFits annotationsUnder at hc
      rw [hv, chainUnder] at hc
      exact hc
    obtain ⟨out', h, added, hval, hadd⟩ := collectsTo_collect_property_annotations_some v
        (alloc.vec.Vec.new Str)
      (alloc.vec.Vec.new PropertyAnnotation)
      (KeysFitIn.mono hk (mem_subvalues_of_mapLookup_eq_some hv)) hc'
    rw [h, bind_ok]
    simp only [uncurry_apply_pair]
    refine ⟨out', rfl, ?_⟩
    rw [hval, Proofs.External.WP.vec_new_val, List.nil_append, hadd]
    simp [annotations, annotationsUnder, hv, chainUnder]

/-- The (path, header) pair that PA04 keeps for an annotation. -/
private def headerPair (a : Annotation) : Option (Path × List U8) :=
  match a.header with
  | .String h => if h = "" then none else some (a.path, utf8Bytes h)
  | _ => none

/-- `headerAnnotations` is the `List.filterMap` of `headerPair`. -/
private theorem headerAnnotations_eq_filterMap (s : JsonObject) :
    headerAnnotations s = (annotations s).filterMap headerPair := rfl

/-- The bytes of a string are empty exactly for the empty string. -/
private theorem utf8Bytes_eq_nil_iff (h : String) : utf8Bytes h = [] ↔ h = "" := by
  constructor
  · intro hh
    exact utf8_injective (by rw [← utf8Bytes_eq_utf8, hh, utf8_empty])
  · rintro rfl
    exact utf8_empty

/-- The loop of PA04 (hunk H, `push_param_header_annotations`) appends to `out` the pairs that
`headerPair` keeps, when every string header fits and the result fits. -/
private theorem push_param_header_annotations_eq : ∀ (l : List PropertyAnnotation)
    (it : alloc.vec.into_iter.IntoIter PropertyAnnotation)
    (out : alloc.vec.Vec (alloc.vec.Vec Str × Str)),
    (it : alloc.vec.Vec PropertyAnnotation).val = l →
    (∀ pa ∈ l, ∀ h, pa.header = .String h → UsizeFits h) →
    out.val.length + ((l.map Annotation.ofPropertyAnnotation).filterMap headerPair).length ≤
      Usize.max →
    ∃ out', transport.common.mcp_headers.push_param_header_annotations it out = ok out' ∧
      out'.val.map (fun p => (p.1.val.map (·.val), p.2.val)) =
        out.val.map (fun p => (p.1.val.map (·.val), p.2.val)) ++
          (l.map Annotation.ofPropertyAnnotation).filterMap headerPair
  | [], it, out, hit, _, _ => by
    rw [transport.common.mcp_headers.push_param_header_annotations.eq_1,
      alloc.vec.into_iter.IteratorIntoIter.next_eq_none it hit, bind_ok]
    exact ⟨out, rfl, by simp⟩
  | pa :: rest, it, out, hit, hh, hlen => by
    obtain ⟨it', hnext, hit'⟩ := alloc.vec.into_iter.IteratorIntoIter.next_eq_some it pa rest hit
    have hh' : ∀ pa ∈ rest, ∀ h, pa.header = .String h → UsizeFits h :=
      fun p hp => hh p (List.mem_cons_of_mem _ hp)
    rw [transport.common.mcp_headers.push_param_header_annotations.eq_1, hnext, bind_ok]
    simp only [uncurry_apply_pair]
    rw [List.map_cons, filterMap_cons_eq] at hlen ⊢
    rw [List.length_append] at hlen
    have hrec : ∀ out1 : alloc.vec.Vec (alloc.vec.Vec Str × Str),
        out1.val.length + ((rest.map Annotation.ofPropertyAnnotation).filterMap headerPair).length ≤
          Usize.max →
        ∃ out', transport.common.mcp_headers.push_param_header_annotations it' out1 = ok out' ∧
          out'.val.map (fun p => (p.1.val.map (·.val), p.2.val)) =
            out1.val.map (fun p => (p.1.val.map (·.val), p.2.val)) ++
              (rest.map Annotation.ofPropertyAnnotation).filterMap headerPair :=
      fun out1 h1 => push_param_header_annotations_eq rest it' out1 hit' hh' h1
    cases hhd : pa.header with
    | String h =>
      obtain ⟨t, ht, htv⟩ := exists_as_str_eq_ok h (hh pa List.mem_cons_self h hhd)
      by_cases he : h = ""
      · have hp : headerPair (Annotation.ofPropertyAnnotation pa) = none := by
          simp [headerPair, Annotation.ofPropertyAnnotation, hhd, he]
        rw [hp, Option.toList_none, List.length_nil, Nat.zero_add] at hlen
        rw [hp, Option.toList_none, List.nil_append]
        obtain ⟨out', h1, h2⟩ := hrec out hlen
        refine ⟨out', ?_, h2⟩
        have hb : core.str.Str.is_empty t = ok true := by
          rw [core.str.Str.is_empty, htv, he, (utf8Bytes_eq_nil_iff "").2 rfl]
          rfl
        simp only [ht, bind_ok, hb, ite_true, h1]
      · have hp : headerPair (Annotation.ofPropertyAnnotation pa) =
            some ((Annotation.ofPropertyAnnotation pa).path, utf8Bytes h) := by
          simp [headerPair, Annotation.ofPropertyAnnotation, hhd, he]
        rw [hp, Option.toList_some, List.length_singleton] at hlen
        rw [hp, Option.toList_some]
        have hb : core.str.Str.is_empty t = ok false := by
          rw [core.str.Str.is_empty, htv]
          cases hu : utf8Bytes h with
          | nil => exact absurd (utf8Bytes_eq_nil_iff h |>.1 hu) he
          | cons _ _ => rfl
        have hlt : out.val.length < Usize.max := by omega
        have hpush := Proofs.External.WP.push_eq_ok out (pa.path, t) hlt
        obtain ⟨out', h1, h2⟩ := hrec (alloc.vec.Vec.from (out.val ++ [(pa.path, t)])
          (by rw [List.length_append]; exact hlt)) (by
          rw [alloc.vec.Vec.from_val, List.length_append, List.length_singleton]
          omega)
        refine ⟨out', ?_, ?_⟩
        · simp only [ht, bind_ok, hb, Bool.false_eq_true, ite_false, hpush, h1]
        · rw [h2, alloc.vec.Vec.from_val, List.map_append, List.append_assoc]
          simp [Annotation.ofPropertyAnnotation, htv]
    | _ =>
      have hp : headerPair (Annotation.ofPropertyAnnotation pa) = none := by
        simp [headerPair, Annotation.ofPropertyAnnotation, hhd]
      rw [hp, Option.toList_none, List.length_nil, Nat.zero_add] at hlen
      rw [hp, Option.toList_none, List.nil_append]
      obtain ⟨out', h1, h2⟩ := hrec out hlen
      refine ⟨out', ?_, h2⟩
      simp only [serde_json.value.Value.as_str, bind_ok, h1]

/-! ### PA01 -/

/-- The result of PA01 for the first fault, if any. -/
private def faultResult : Option String → core.result.Result Unit String
  | some e => .Err e
  | none => .Ok ()

/-- What PA01 needs of one annotation: its path names are the bytes of strings, its path text fits,
the strings and keys of its schema fit, and its header, if a string, fits. -/
private def AnnotationFits (a : Annotation) : Prop :=
  (∃ names : List String, a.path = names.map utf8Bytes) ∧
    Defs.Sampling.MessageFits (pathText a.path) ∧ TextsFitIn a.schema ∧
    ∀ h, a.header = .String h → UsizeFits h

/-- `Defs.Text.textOf` of the bytes of a string is the string. -/
private theorem textOf_utf8Bytes (t : String) : Defs.Text.textOf (utf8Bytes t) = t := by
  show (strOfBytes? (utf8 t)).getD "" = t
  rw [strOfBytes?_utf8]
  rfl

/-- Decoding the bytes of the path names gives the names back. -/
private theorem mapM_strOfBytes?_eq_some : ∀ (l : List Str) (names : List String),
    l.map (·.val) = names.map utf8Bytes → l.mapM (fun s => strOfBytes? s.val) = some names
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, n :: ns, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.mapM_cons, h.1, utf8Bytes_eq_utf8, strOfBytes?_utf8,
      mapM_strOfBytes?_eq_some xs ns h.2]
    rfl

/-- The model `growString` returns a text that fits (`MessageFits`) unchanged, as `ok`. -/
private theorem growString_eq_ok {r : String} (h : Defs.Sampling.MessageFits r) :
    growString r = ok r :=
  ite_eq_left h

/-- `pathText` of the bytes of names is the names joined with `.`. -/
private theorem pathText_eq_intercalate {path : Path} {names : List String}
    (h : path = names.map utf8Bytes) :
    pathText path = ".".intercalate names := by
  rw [pathText, h, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id names]
  apply List.map_congr_left
  intro t _
  exact textOf_utf8Bytes t

/-- `prim::join_dot` of the path of an annotation returns its `pathText`, when the text fits. -/
private theorem join_dot_eq (pa : PropertyAnnotation) (names : List String)
    (h : (Annotation.ofPropertyAnnotation pa).path = names.map utf8Bytes)
    (hfit : Defs.Sampling.MessageFits (pathText (Annotation.ofPropertyAnnotation pa).path)) :
    transport.common.mcp_headers.prim.join_dot (alloc.vec.Vec.deref pa.path) =
      ok (pathText (Annotation.ofPropertyAnnotation pa).path) := by
  rw [pathText_eq_intercalate h] at hfit ⊢
  rw [transport.common.mcp_headers.prim.join_dot, alloc.vec.Vec.deref, Slice.from_val,
    mapM_strOfBytes?_eq_some _ names h]
  exact growString_eq_ok hfit

/-- `String::deref` of a text that fits: a `Str` with its bytes. -/
private theorem exists_deref_of_messageFits {r : String} (h : Defs.Sampling.MessageFits r) :
    ∃ t : Str, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref r = ok t ∧
      t.val = utf8Bytes r :=
  alloc.string.String.Insts.CoreOpsDerefDerefStr.exists_deref_eq_ok
    (Nat.le_trans h maxStringBytes_le_usize_max)

/-- Decoding the bytes of a `Str` that holds a string gives the string. -/
private theorem strOfBytes?_eq_some_of_val_eq {t : Str} {r : String} (h : t.val = utf8Bytes r) :
    strOfBytes? t.val = some r := by
  rw [h, utf8Bytes_eq_utf8, strOfBytes?_utf8]

/-- The membership test of the `HashSet` model over its elements of type `String`. -/
private theorem listContainsEq_string_eq (u : String) (l : List String) :
    listContainsEq alloc.string.String.Insts.CoreCmpEq u l = ok (decide (u ∈ l)) := by
  obtain ⟨b, hb, hbv⟩ := Proofs.External.Skill.exists_listContainsEq_eq_ok
    alloc.string.String.Insts.CoreCmpEq u (fun a b => by
      show (ok (decide (a = b)) : Result Bool) ⦃ (r : Bool) => (r = true ↔ a = b) ⦄
      rw [WP.spec_ok, decide_eq_true_iff]) l
  rw [hb, Bool.eq_iff_iff.2 (hbv.trans decide_eq_true_iff.symm)]

/-- When `seen` holds the lower-cased headers of the earlier annotations, a lower-cased header is
in `seen` exactly when an earlier annotation has the same lower-cased header. -/
private theorem mem_iff_any_lowerHeader {u : String} {seen : List String} {done : List Annotation}
    {a : Annotation} (hseen : seen.map utf8 = done.map lowerHeader) (hu : utf8 u = lowerHeader a) :
    u ∈ seen ↔ done.any (fun b => lowerHeader b == lowerHeader a) = true := by
  rw [List.any_eq_true]
  constructor
  · intro h
    have : lowerHeader a ∈ done.map lowerHeader := by
      rw [← hseen, ← hu]; exact List.mem_map_of_mem h
    obtain ⟨b, hb, hbe⟩ := List.mem_map.1 this
    exact ⟨b, hb, by rw [hbe, beq_self_eq_true]⟩
  · rintro ⟨b, hb, hbe⟩
    have : utf8 u ∈ seen.map utf8 := by
      rw [hseen, hu, ← beq_iff_eq.1 hbe]; exact List.mem_map_of_mem hb
    obtain ⟨v, hv, hvu⟩ := List.mem_map.1 this
    rw [← utf8_injective hvu]
    exact hv

/-- `Defs.MetadataResolver.asciiToLower` is the model's `asciiLowercase`. -/
private theorem asciiToLower_eq_asciiLowercase :
    Defs.MetadataResolver.asciiToLower = asciiLowercase := by
  funext b
  unfold Defs.MetadataResolver.asciiToLower asciiLowercase byte
  rfl

/-- `check_annotation` (hunk A) of one annotation returns the result of `annotationFault` for it
after the earlier annotations; when it passes, the set `seen` gains its lower-cased header. -/
private theorem check_annotation_eq (pa : PropertyAnnotation)
    (seen : std.collections.hash.set.HashSet String std.hash.random.RandomState alloc.alloc.Global)
    (done : List Annotation) (hseen : seen.elements.map utf8 = done.map lowerHeader)
    (hfits : AnnotationFits (Annotation.ofPropertyAnnotation pa))
    (hfault : ∀ e, annotationFault done (Annotation.ofPropertyAnnotation pa) = some e →
      Defs.Sampling.MessageFits e) :
    ∃ seen', transport.common.mcp_headers.check_annotation pa seen =
        ok (faultResult (annotationFault done (Annotation.ofPropertyAnnotation pa)), seen') ∧
      (annotationFault done (Annotation.ofPropertyAnnotation pa) = none →
        seen'.elements.map utf8 =
          (done ++ [Annotation.ofPropertyAnnotation pa]).map lowerHeader) := by
  obtain ⟨⟨names, hnames⟩, hpt, hsch, hhdr⟩ := hfits
  obtain ⟨P, hP, hPv⟩ := exists_deref_of_messageFits hpt
  have hjoin := join_dot_eq pa names hnames hpt
  have hPs := strOfBytes?_eq_some_of_val_eq hPv
  rw [transport.common.mcp_headers.check_annotation]
  simp only [hjoin, bind_ok]
  by_cases hs : ∃ h, pa.header = .String h
  · obtain ⟨h, hh⟩ := hs
    have hh' : (Annotation.ofPropertyAnnotation pa).header = .String h := hh
    obtain ⟨t, ht, htv⟩ := exists_as_str_eq_ok h (hhdr h hh')
    have hu8 : t.val = utf8 h := htv.trans (utf8Bytes_eq_utf8 h)
    rw [hh, ht, bind_ok]
    simp only [core.str.Str.is_empty]
    by_cases he : h = ""
    · have hF : annotationFault done (Annotation.ofPropertyAnnotation pa) =
          some (emptyMessage (pathText (Annotation.ofPropertyAnnotation pa).path)) := by
        rw [annotationFault, hh']
        simp only [he, ite_true]
      have hg := hfault _ hF
      rw [emptyMessage] at hg
      have hte : t.val.isEmpty = true := by rw [htv, he, (utf8Bytes_eq_nil_iff "").2 rfl]; rfl
      simp only [hte, bind_ok, ite_true, hP, transport.common.mcp_headers.prim.empty_message, hPs,
        growString_eq_ok hg, hF, faultResult]
      exact ⟨seen, rfl, fun h => by cases h⟩
    · have hte : t.val.isEmpty = false := by
        rw [htv, List.isEmpty_eq_false_iff, ne_eq, utf8Bytes_eq_nil_iff]
        exact he
      simp only [hte, bind_ok, Bool.false_eq_true, ite_false,
        Proofs.External.Base64Std.all_tchar_eq_all_isTchar t h hu8]
      by_cases hc : h.toList.all Defs.McpHeaders.isTchar = true
      · obtain ⟨u, hu⟩ := Proofs.External.MetadataResolver.exists_map_asciiLowercase_utf8_eq_utf8 h
        have hlow : alloc.str.Str.to_ascii_lowercase t = ok u := by
          rw [alloc.str.Str.to_ascii_lowercase, hu8, hu, strOfBytes?_utf8]
        have hlh : utf8 u = lowerHeader (Annotation.ofPropertyAnnotation pa) := by
          simp only [lowerHeader, hh', utf8Bytes_eq_utf8, asciiToLower_eq_asciiLowercase, hu]
        simp only [hc, ite_true, hlow, bind_ok, std.collections.hash.set.HashSet.insert,
          listContainsEq_string_eq]
        by_cases hd : (done.any fun b =>
            lowerHeader b == lowerHeader (Annotation.ofPropertyAnnotation pa)) = true
        · have hm : u ∈ seen.elements := (mem_iff_any_lowerHeader hseen hlh).2 hd
          have hF : annotationFault done (Annotation.ofPropertyAnnotation pa) =
              some (duplicateMessage (pathText (Annotation.ofPropertyAnnotation pa).path) h) := by
            rw [annotationFault, hh']
            simp only [he, hc, hd, ite_false, Bool.not_true, Bool.false_eq_true, ite_true]
          have hg := hfault _ hF
          rw [duplicateMessage] at hg
          have hts := strOfBytes?_eq_some_of_val_eq htv
          simp only [decide_eq_true hm, ite_true, bind_ok, hP,
            transport.common.mcp_headers.prim.duplicate_message, hPs, hts, growString_eq_ok hg, hF,
            faultResult]
          exact ⟨seen, rfl, fun h => by cases h⟩
        · have hm : u ∉ seen.elements := fun hm => hd ((mem_iff_any_lowerHeader hseen hlh).1 hm)
          have hd' : (done.any fun b =>
              lowerHeader b == lowerHeader (Annotation.ofPropertyAnnotation pa)) = false := by
            simpa using hd
          have hAs : (Annotation.ofPropertyAnnotation pa).schema = pa.schema := rfl
          have hnext : (seen.elements ++ [u]).map utf8 =
              (done ++ [Annotation.ofPropertyAnnotation pa]).map lowerHeader := by
            rw [List.map_append, hseen, List.map_append, List.map_singleton, List.map_singleton,
              hlh]
          have hseen' : ({ seen with elements := seen.elements ++ [u] } :
              std.collections.hash.set.HashSet String std.hash.random.RandomState
                alloc.alloc.Global).elements.map utf8 =
              (done ++ [Annotation.ofPropertyAnnotation pa]).map lowerHeader := hnext
          have hpre : ∀ r, annotationFault done (Annotation.ofPropertyAnnotation pa) = r ↔
              (match schemaType pa.schema with
                | some t => if t ∈ primitiveTypes then none
                    else some (typeMessage (pathText (Annotation.ofPropertyAnnotation pa).path)
                      (some t))
                | none =>
                  some (typeMessage (pathText (Annotation.ofPropertyAnnotation pa).path) none))
                = r := by
            intro r
            rw [annotationFault, hh']
            simp only [he, hc, hd', ite_false, Bool.not_true, Bool.false_eq_true, hAs]
            exact Iff.rfl
          simp only [decide_eq_false hm, Bool.false_eq_true, ite_false, ite_true, bind_ok,
            uncurry_apply_pair, value_get_eq pa.schema _ (keysFit_of_keysFitIn hsch.1),
            toStr_val_eq]
          cases hty : member pa.schema (utf8Bytes "type") with
          | none =>
            have hF : annotationFault done (Annotation.ofPropertyAnnotation pa) =
                some (typeMessage (pathText (Annotation.ofPropertyAnnotation pa).path) none) := by
              rw [hpre]; simp only [schemaType, hty]
            have hg := hfault _ hF
            simp only [typeMessage, optionDebug] at hg
            simp only [hP, bind_ok, transport.common.mcp_headers.prim.type_message, hPs,
              ExtModel.optionStrDebug?, growString_eq_ok hg, hF, faultResult]
            exact ⟨_, rfl, fun h => by cases h⟩
          | some ty =>
            by_cases hts : ∃ s, ty = .String s
            · obtain ⟨s2, rfl⟩ := hts
              have hfit : UsizeFits s2 := hsch.2 s2 (mem_subvalues_of_member_eq_some hty)
              obtain ⟨t2, ht2, ht2v⟩ := exists_as_str_eq_ok s2 hfit
              have hst : schemaType pa.schema = some s2 := by simp only [schemaType, hty]
              simp only [ht2, bind_ok, eq_toStr_eq ht2v]
              by_cases h1 : s2 = "string"
              · have hF : annotationFault done (Annotation.ofPropertyAnnotation pa) = none := by
                  rw [hpre, hst]
                  exact ite_eq_left (by rw [h1]; simp [primitiveTypes])
                simp only [decide_eq_true h1, ite_true, hF, faultResult]
                exact ⟨_, rfl, fun _ => hseen'⟩
              by_cases h2 : s2 = "integer"
              · have hF : annotationFault done (Annotation.ofPropertyAnnotation pa) = none := by
                  rw [hpre, hst]
                  exact ite_eq_left (by rw [h2]; simp [primitiveTypes])
                simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ite_false,
                  ite_true, hF, faultResult]
                exact ⟨_, rfl, fun _ => hseen'⟩
              by_cases h3 : s2 = "boolean"
              · have hF : annotationFault done (Annotation.ofPropertyAnnotation pa) = none := by
                  rw [hpre, hst]
                  exact ite_eq_left (by rw [h3]; simp [primitiveTypes])
                simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_true h3,
                  Bool.false_eq_true, ite_false, ite_true, hF, faultResult]
                exact ⟨_, rfl, fun _ => hseen'⟩
              have hF : annotationFault done (Annotation.ofPropertyAnnotation pa) =
                  some (typeMessage (pathText (Annotation.ofPropertyAnnotation pa).path)
                    (some s2)) := by
                rw [hpre, hst]
                exact ite_eq_right (by simp [primitiveTypes, h1, h2, h3])
              have hg := hfault _ hF
              simp only [typeMessage, optionDebug] at hg
              simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
                Bool.false_eq_true, ite_false, bind_ok, hP,
                transport.common.mcp_headers.prim.type_message,
                hPs, ExtModel.optionStrDebug?, strOfBytes?_eq_some_of_val_eq ht2v, Option.map_some,
                growString_eq_ok hg, hF, faultResult]
              exact ⟨_, rfl, fun h => by cases h⟩
            · have hst : schemaType pa.schema = none := by
                simp only [schemaType, hty]
                cases ty <;> first | rfl | exact absurd ⟨_, rfl⟩ hts
              have hF : annotationFault done (Annotation.ofPropertyAnnotation pa) =
                  some (typeMessage (pathText (Annotation.ofPropertyAnnotation pa).path) none) := by
                rw [hpre, hst]
              have hg := hfault _ hF
              simp only [typeMessage, optionDebug] at hg
              simp only [as_str_eq_none_of_not_string ty (fun s h' => hts ⟨s, h'⟩), hP, bind_ok,
                transport.common.mcp_headers.prim.type_message, hPs, ExtModel.optionStrDebug?,
                growString_eq_ok hg, hF, faultResult]
              exact ⟨_, rfl, fun h => by cases h⟩
      · have hF : annotationFault done (Annotation.ofPropertyAnnotation pa) =
            some (notTokenMessage (pathText (Annotation.ofPropertyAnnotation pa).path) h) := by
          rw [annotationFault, hh']
          have hc' : h.toList.all Defs.McpHeaders.isTchar = false := by simpa using hc
          simp only [he, hc', ite_false, Bool.not_false, ite_true]
        have hg := hfault _ hF
        rw [notTokenMessage] at hg
        have hts := strOfBytes?_eq_some_of_val_eq htv
        simp only [hc, hP, bind_ok, transport.common.mcp_headers.prim.not_token_message,
          hPs, hts, growString_eq_ok hg, hF, faultResult]
        exact ⟨seen, rfl, fun h => by cases h⟩
  · have hF : annotationFault done (Annotation.ofPropertyAnnotation pa) =
        some (notStringMessage (pathText (Annotation.ofPropertyAnnotation pa).path)) := by
      rw [annotationFault]
      split
      · next h' heq => exact absurd ⟨h', heq⟩ hs
      · rfl
    have hg := hfault _ hF
    rw [notStringMessage] at hg
    rw [as_str_eq_none_of_not_string _ (fun s h' => hs ⟨s, h'⟩), bind_ok, hP, bind_ok,
      transport.common.mcp_headers.prim.not_string_message, hPs]
    simp only [growString_eq_ok hg, bind_ok, hF, faultResult]
    exact ⟨seen, rfl, fun h => by cases h⟩

/-- The loop of PA01 over the annotations returns `faultResult` of the first fault. -/
private theorem validate_param_header_annotations_loop_eq : ∀ (l : List PropertyAnnotation)
    (it : alloc.vec.into_iter.IntoIter PropertyAnnotation)
    (seen : std.collections.hash.set.HashSet String std.hash.random.RandomState alloc.alloc.Global)
    (done : List Annotation), (it : alloc.vec.Vec PropertyAnnotation).val = l →
    seen.elements.map utf8 = done.map lowerHeader →
    (∀ pa ∈ l, AnnotationFits (Annotation.ofPropertyAnnotation pa)) →
    (∀ e, firstAnnotationFault done (l.map Annotation.ofPropertyAnnotation) = some e →
      Defs.Sampling.MessageFits e) →
    transport.common.mcp_headers.validate_param_header_annotations_loop it seen =
      ok (faultResult (firstAnnotationFault done (l.map Annotation.ofPropertyAnnotation)))
  | [], it, seen, done, hit, _, _, _ => by
    rw [transport.common.mcp_headers.validate_param_header_annotations_loop, loop]
    simp only [transport.common.mcp_headers.validate_param_header_annotations_loop.body,
      alloc.vec.into_iter.IteratorIntoIter.next_eq_none it hit, bind_ok, uncurry_apply_pair]
    rfl
  | pa :: rest, it, seen, done, hit, hseen, hfits, hfault => by
    obtain ⟨it', hnext, hit'⟩ := alloc.vec.into_iter.IteratorIntoIter.next_eq_some it pa rest hit
    have hfa : ∀ e, annotationFault done (Annotation.ofPropertyAnnotation pa) = some e →
        Defs.Sampling.MessageFits e := fun e he => hfault e (by
      rw [List.map_cons, firstAnnotationFault, he, Option.some_or])
    obtain ⟨seen', hc, hs'⟩ := check_annotation_eq pa seen done hseen
      (hfits pa List.mem_cons_self) hfa
    rw [List.map_cons, firstAnnotationFault]
    cases hF : annotationFault done (Annotation.ofPropertyAnnotation pa) with
    | some e =>
      have hbody :
          transport.common.mcp_headers.validate_param_header_annotations_loop.body it seen =
            ok (ControlFlow.done (core.result.Result.Err e)) := by
        simp only [transport.common.mcp_headers.validate_param_header_annotations_loop.body, hnext,
          bind_ok, uncurry_apply_pair, hc, hF, faultResult,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_err]
      rw [transport.common.mcp_headers.validate_param_header_annotations_loop, loop]
      simp only [hbody, bind_ok, Option.some_or, faultResult]
    | none =>
      have ih := validate_param_header_annotations_loop_eq rest it' seen'
          (done ++ [Annotation.ofPropertyAnnotation pa]) hit'
        (hs' hF) (fun q hq => hfits q (List.mem_cons_of_mem _ hq)) (fun e he => hfault e (by
          rw [List.map_cons, firstAnnotationFault, hF, Option.none_or]; exact he))
      have hbody :
          transport.common.mcp_headers.validate_param_header_annotations_loop.body it seen =
            ok (ControlFlow.cont (it', seen')) := by
        simp only [transport.common.mcp_headers.validate_param_header_annotations_loop.body, hnext,
          bind_ok, uncurry_apply_pair, hc, hF, faultResult,
          core.result.Result.Insts.CoreOpsTry.branch]
      rw [transport.common.mcp_headers.validate_param_header_annotations_loop] at ih
      rw [transport.common.mcp_headers.validate_param_header_annotations_loop, loop]
      simp only [hbody, bind_ok, Option.none_or]
      exact ih

/-- Under (T) and (J), every annotation of PA02 satisfies `AnnotationFits`. -/
private theorem annotationFits_of_mem_annotations {s : JsonObject}
    (h_texts : TextsFitIn (.Object s))
    (h_paths : PathTextsFit s) {a : Annotation} (ha : a ∈ annotations s) : AnnotationFits a := by
  obtain ⟨hn, hsch, hhdr⟩ := mem_annotations ha
  refine ⟨hn, h_paths a ha, TextsFitIn.mono h_texts hsch, fun h hh => ?_⟩
  rw [hh] at hhdr
  exact h_texts.2 h (subvalues_subset_of_mem hsch hhdr)

/-- PA05 as an equation: under (K), `has_off_chain_annotation` returns `offChainInSchema`. -/
private theorem has_off_chain_annotation_eq (s : JsonObject) (onChain : Bool)
    (hk : KeysFitIn (.Object s)) :
    transport.common.mcp_headers.has_off_chain_annotation s onChain =
      ok (offChainInSchema onChain s) := by
  obtain ⟨entries⟩ := s
  rw [transport.common.mcp_headers.has_off_chain_annotation.eq_1,
    serde_json.map.MapStringValue.iter, bind_ok,
    entries_have_off_chain_annotation_eq entries onChain (entries_keysFit hk),
    offChainInSchema]

/-- `Map::contains_key` with a key holding the bytes of a string: whether `mapLookup` finds it. -/
private theorem contains_key_eq (s : JsonObject) (key : Str) (k : String)
    (hk : key.val = utf8Bytes k)
    (hfit : KeysFit s) :
    serde_json.map.MapStringValue.contains_key alloc.string.String.Insts.CoreBorrowBorrowStr
      Str.Insts.CoreCmpOrd Str.Insts.CoreCmpEq Str.Insts.CoreHashHash s key =
      ok (Defs.Skill.mapLookup s k).isSome := by
  rw [serde_json.map.MapStringValue.contains_key, Proofs.External.Meta.find_str _ s.entries hfit,
    bind_ok, mapLookup_eq, hk]
  rfl

/-- PA01 as an equation: under (T), (C), (J) and (M), `validate_param_header_annotations` returns
`validationResult`. -/
private theorem validate_param_header_annotations_eq (s : JsonObject)
    (h_texts : TextsFitIn (.Object s))
    (h_chain : AnnotationsFit s) (h_paths : PathTextsFit s) (h_fault : FaultFits s) :
    transport.common.mcp_headers.validate_param_header_annotations s = ok (validationResult s) := by
  rw [transport.common.mcp_headers.validate_param_header_annotations,
    contains_key_eq s _ "x-mcp-header" (toStr_val_eq _ _) (KeysFitIn.keysFit h_texts.1), bind_ok,
    validationResult]
  by_cases hr : (Defs.Skill.mapLookup s "x-mcp-header").isSome = true
  · rw [ite_eq_left hr, ite_eq_left hr, Proofs.Model.Meta.to_owned_eq_of_val_eq (toStr_val _ _),
      bind_ok]
    rfl
  rw [ite_eq_right hr, ite_eq_right hr, has_off_chain_annotation_eq s true h_texts.1, bind_ok]
  by_cases ho : offChainInSchema true s = true
  · rw [ite_eq_left ho, ite_eq_left ho, Proofs.Model.Meta.to_owned_eq_of_val_eq (toStr_val _ _),
      bind_ok]
    rfl
  rw [ite_eq_right ho, ite_eq_right ho]
  obtain ⟨v, hv, hval⟩ := property_annotations_eq s h_texts.1 h_chain
  have hfits : ∀ pa ∈ v.val, AnnotationFits (Annotation.ofPropertyAnnotation pa) := fun pa hpa =>
    annotationFits_of_mem_annotations h_texts h_paths (hval ▸ List.mem_map_of_mem hpa)
  rw [std.collections.hash.set.HashSetTRandomStateGlobal.new, bind_ok, hv, bind_ok,
    Proofs.External.WP.bind_into_iter,
    validate_param_header_annotations_loop_eq v.val v _ [] rfl rfl hfits
        (by rw [hval]; exact h_fault), hval]
  cases firstAnnotationFault [] (annotations s) <;> rfl

/-! ### PAC4 -/

/-- An annotation that passes the checks of PA01 other than the duplicate check. -/
private def GoodAnnotation (a : Annotation) : Prop :=
  ∃ h, a.header = .String h ∧ h ≠ "" ∧ h.toList.all Defs.McpHeaders.isTchar = true ∧
    ∃ t ∈ primitiveTypes, schemaType a.schema = some t

/-- An annotation passes exactly when it is good and its lower-cased header is not that of an
earlier annotation. -/
private theorem annotationFault_eq_none_iff (earlier : List Annotation) (a : Annotation) :
    annotationFault earlier a = none ↔
      GoodAnnotation a ∧ ∀ b ∈ earlier, lowerHeader b ≠ lowerHeader a := by
  obtain ⟨path, schema, header⟩ := a
  cases header with
  | String h =>
    simp only [annotationFault, GoodAnnotation]
    by_cases he : h = ""
    · simp [he]
    by_cases hc : h.toList.all Defs.McpHeaders.isTchar = true
    · by_cases hd :
          (earlier.any fun b => lowerHeader b == lowerHeader ⟨path, schema, .String h⟩) = true
      · simp only [he, hc, hd, ite_false, Bool.not_true, Bool.false_eq_true, ite_true,
          reduceCtorEq, false_iff]
        obtain ⟨b, hb, hbe⟩ := List.any_eq_true.1 hd
        rintro ⟨-, h'⟩
        exact h' b hb (beq_iff_eq.1 hbe)
      · have hd' : ∀ b ∈ earlier, lowerHeader b ≠ lowerHeader ⟨path, schema, .String h⟩ :=
          fun b hb hbe => hd (List.any_eq_true.2 ⟨b, hb, beq_iff_eq.2 hbe⟩)
        simp only [he, hc, hd, ite_false, Bool.not_true, Bool.false_eq_true]
        rw [and_iff_left hd']
        cases hst : schemaType schema with
        | none => simp
        | some t =>
          by_cases ht : t ∈ primitiveTypes
          · simp only [ht, ite_true, true_iff]
            exact ⟨h, rfl, he, hc, t, ht, rfl⟩
          · simp only [ht, ite_false, reduceCtorEq, false_iff]
            rintro ⟨h', hh, -, -, t', ht', hst'⟩
            cases hst'
            exact ht ht'
    · simp only [he, hc, ite_false, Bool.not_false, ite_true, reduceCtorEq, false_iff]
      rintro ⟨⟨h', hh, -, hc', -⟩, -⟩
      cases hh
      exact hc hc'
  | _ => simp [annotationFault, GoodAnnotation]

/-- No annotation fails exactly when all are good and their lower-cased headers are pairwise
distinct and distinct from those of the earlier annotations. -/
private theorem firstAnnotationFault_eq_none_iff : ∀ (l earlier : List Annotation),
    firstAnnotationFault earlier l = none ↔
      (∀ a ∈ l, GoodAnnotation a) ∧ (l.map lowerHeader).Nodup ∧
        ∀ a ∈ l, ∀ b ∈ earlier, lowerHeader b ≠ lowerHeader a
  | [], _ => by simp [firstAnnotationFault]
  | a :: rest, earlier => by
    rw [firstAnnotationFault, Option.or_eq_none_iff, annotationFault_eq_none_iff,
      firstAnnotationFault_eq_none_iff rest]
    simp only [List.forall_mem_cons, List.map_cons, List.nodup_cons, List.mem_map,
      List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨⟨hg, he⟩, hr, hn, hd⟩
      refine ⟨⟨hg, hr⟩, ⟨?_, hn⟩, he, fun x hx b hb => hd x hx b (Or.inl hb)⟩
      rintro ⟨x, hx, hxa⟩
      exact hd x hx a (Or.inr rfl) hxa.symm
    · rintro ⟨⟨hg, hr⟩, ⟨hnot, hn⟩, he, hd⟩
      refine ⟨⟨hg, he⟩, hr, hn, fun x hx b hb => ?_⟩
      rcases hb with hb | rfl
      · exact hd x hx b hb
      · exact fun h => hnot ⟨x, hx, h.symm⟩

/-- `validationResult` is `Ok(())` exactly for `ValidAnnotations` (PAC4 for the definitions). -/
private theorem validationResult_eq_ok_iff (s : JsonObject) :
    validationResult s = .Ok () ↔ ValidAnnotations s := by
  have h1 : (Defs.Skill.mapLookup s "x-mcp-header").isSome = false ↔
      ∀ e ∈ s.entries, e.1 ≠ "x-mcp-header" := by
    rw [Defs.Skill.mapLookup, Option.isSome_map, ← Bool.not_eq_true, List.find?_isSome]
    constructor
    · intro h e he hk
      exact h ⟨e, he, beq_iff_eq.2 hk⟩
    · rintro h ⟨e, he, hk⟩
      exact h e he (beq_iff_eq.1 hk)
  have h3 := firstAnnotationFault_eq_none_iff (annotations s) []
  unfold validationResult ValidAnnotations
  cases hr : (Defs.Skill.mapLookup s "x-mcp-header").isSome
  · cases ho : offChainInSchema true s
    · cases hf : firstAnnotationFault [] (annotations s) with
      | none =>
        rw [hf] at h3
        simp only [Bool.false_eq_true, ite_false, true_iff]
        obtain ⟨hg, hn, -⟩ := h3.1 rfl
        exact ⟨h1.1 hr, trivial, fun a ha => hg a ha, hn⟩
      | some e =>
        rw [hf] at h3
        simp only [Bool.false_eq_true, ite_false, reduceCtorEq, false_iff, not_and]
        intro _ _ hg hn
        exact absurd (h3.2 ⟨hg, hn, fun _ _ _ hb => by cases hb⟩) (by simp)
    · simp only [ite_true, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff, not_and]
      intro _ h
      cases h
  · simp only [ite_true, reduceCtorEq, false_iff, not_and]
    intro h
    rw [← h1] at h
    rw [hr] at h
    cases h

/-! ### PAC5 -/

/-- When every header is a non-empty string, the lower-cased headers of the pairs of PA04 are the
`lowerHeader`s of the annotations. -/
private theorem map_filterMap_headerPair_eq_map_lowerHeader : ∀ (l : List Annotation),
    (∀ a ∈ l, ∃ h, a.header = .String h ∧ h ≠ "") →
      (l.filterMap headerPair).map (fun p => p.2.map Defs.MetadataResolver.asciiToLower) =
        l.map lowerHeader
  | [], _ => rfl
  | a :: rest, hl => by
    obtain ⟨h, hh, he⟩ := hl a List.mem_cons_self
    have ih := map_filterMap_headerPair_eq_map_lowerHeader rest
      (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    have hp : headerPair a = some (a.path, utf8Bytes h) := by
      simp only [headerPair, hh, he, ite_false]
    rw [List.filterMap_cons_some hp, List.map_cons, List.map_cons, ih]
    simp only [lowerHeader, hh]

end Proofs.Transport.McpHeaders.ParamHeaders

open Proofs.Transport.McpHeaders.ParamHeaders

namespace rmcp.transport.common.mcp_headers

/-! ## PA08: `extract_name` (lines 34–46; patched 34–53) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::extract_name`** (PA08)

The one result `extractName method.val params`: `None` when `params` is `None` (line 35); otherwise
the member chosen by the method, compared byte for byte with the elements of the three tables (lines
20–31, 36–44; `nameKey`): `name` for `tools/call` and `prompts/get`, `uri` for `resources/read`,
`resources/subscribe` and `resources/unsubscribe`, `taskId` for `tasks/get`, `tasks/update` and
`tasks/cancel`; `None` for every other method (another letter case or a space at an end included,
O8). For a chosen member, `Some` of the string stored under it in `params` as it is (line 45; letter
case and spaces kept, the empty string included), `None` when `params` is not an object, when it has
no such member and when the member is not a string (O8).

Premises: if `params` is an object, its keys fit (`h_keys`, `Defs.Meta.KeysFit`; sufficient: the
lookup borrows the keys it compares) and the name returned, if any, fits (`h_name`; exact: the model
of `Value::as_str`). Exception, not a premise: allocation (the returned `String`). Linkage
`patch-30` (hunk N; hunk G). Placement: internal (private; called by `standard_request_headers`,
line 297, and `validate_request_headers`, line 343, not covered). -/
@[step]
theorem extract_name_spec (method : Str) (params : Option Value)
    (h_keys : ∀ m, params = some (.Object m) → KeysFit m)
    (h_name : ∀ s, extractName method.val params = some s → UsizeFits s) :
    extract_name method params ⦃ (result : Option String) =>
      result = extractName method.val params ⦄ := by
  cases params with
  | none =>
    simp only [extract_name, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok,
      extractName]
  | some p =>
    have hp : ∀ m, p = .Object m → KeysFit m := fun m h => h_keys m (by rw [h])
    have hv : ∀ k : Str, transport.common.mcp_headers.value_get p k = ok (member p k.val) :=
      fun k => value_get_eq p k hp
    simp only [extract_name, branch_some, bind_ok,
      Str.Insts.CoreCmpPartialEqStr.eq_eq, toStr_val_eq, hv,
      ite_decide_ok_false, ite_decide_ok_decide]
    have hkey : ∀ key : String, nameKey method.val = some key →
        ∀ s, member p (utf8Bytes key) = some (.String s) → UsizeFits s := by
      intro key hk s hs
      exact h_name s (by simp only [extractName, hk, hs])
    have htail : ∀ key : String, nameKey method.val = some key →
        (do
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch (member p (utf8Bytes key))
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 => do
            let o1 ← serde_json.value.Value.as_str val1
            core.option.Option.map
              extract_name.closure.Insts.CoreOpsFunctionFnOnceTupleShared2StrString o1 ()
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
              String residual) = ok (extractName method.val (some p)) := by
      intro key hk
      simp only [extractName, hk]
      rcases hm : member p (utf8Bytes key) with _ | v
      · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
      · cases v with
        | String s =>
          obtain ⟨t, ht, htv⟩ := exists_as_str_eq_ok s (hkey key hk s hm)
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, ht,
            core.option.Option.map,
            extract_name.closure.Insts.CoreOpsFunctionFnOnceTupleShared2StrString.call_once,
            Proofs.Model.Meta.to_owned_eq_of_val_eq htv, bind_tc_ok]
        | _ =>
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
            serde_json.value.Value.as_str, core.option.Option.map]
    by_cases hN : method.val = utf8Bytes "tools/call" ∨ method.val = utf8Bytes "prompts/get"
    · have hk : nameKey method.val = some "name" := by
        simp only [nameKey, nameFromName, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, hN, ite_true]
      simp only [hN, decide_true, ite_true]
      exact spec_of_eq_ok (htail "name" hk) rfl
    by_cases hU : method.val = utf8Bytes "resources/read" ∨
        method.val = utf8Bytes "resources/subscribe" ∨
          method.val = utf8Bytes "resources/unsubscribe"
    · have hk : nameKey method.val = some "uri" := by
        simp only [nameKey, nameFromName, nameFromUri, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, hN, hU, ite_true, ite_false]
      simp only [hN, hU, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
      exact spec_of_eq_ok (htail "uri" hk) rfl
    by_cases hT : method.val = utf8Bytes "tasks/get" ∨
        method.val = utf8Bytes "tasks/update" ∨ method.val = utf8Bytes "tasks/cancel"
    · have hk : nameKey method.val = some "taskId" := by
        simp only [nameKey, nameFromName, nameFromUri, nameFromTaskId, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false, hN, hU, hT, ite_true, ite_false]
      simp only [hN, hU, hT, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
      exact spec_of_eq_ok (htail "taskId" hk) rfl
    have hk : nameKey method.val = none := by
      simp only [nameKey, nameFromName, nameFromUri, nameFromTaskId, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, hN, hU, hT, ite_false]
    simp only [hN, hU, hT, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok, extractName,
      hk]

/-! ## PA09: `primitive_to_string` (lines 49–56; patched 65–77) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::primitive_to_string`** (PA09)

The one result `primitiveText value`: `Some` of a string as it is (line 51; letter case and spaces
kept), of `true` or `false` for a boolean (line 52), of `ExtModel.jsonNumberText n` for a number `n`
(line 53: the model of `Display for Number` in the translated configuration, without
`arbitrary_precision`: an integer in decimal, a float as the opaque `ExtModel.f64JsonText`; O9);
`None` for `null`, an array and an object (line 54).

Premise: a string value fits (`h_fits`; exact: the model of `Value::as_str`). Exception, not a
premise: allocation (the returned `String`). Relative to `ExtModel.f64JsonText` for a float. Linkage
`patch-30` (hunk P: `as_str`, `as_bool`, `as_number` and the two `prim` functions). Placement:
internal (private; called by `standard_request_headers`, line 309, and `validate_request_headers`,
line 367, not covered). -/
@[step]
theorem primitive_to_string_spec (value : Value)
    (h_fits : ∀ s, value = .String s → UsizeFits s) :
    primitive_to_string value ⦃ (result : Option String) => result = primitiveText value ⦄ := by
  cases value with
  | String s =>
    obtain ⟨t, ht, htv⟩ := exists_as_str_eq_ok s (h_fits s rfl)
    rw [primitive_to_string, ht, bind_ok]
    simp only [Proofs.Model.Meta.to_owned_eq_of_val_eq htv, bind_ok, WP.spec_ok, primitiveText]
  | Bool b =>
    simp only [primitive_to_string, serde_json.value.Value.as_str, serde_json.value.Value.as_bool,
      bind_ok, transport.common.mcp_headers.prim.bool_to_string, WP.spec_ok, primitiveText]
  | Number n =>
    simp only [primitive_to_string, serde_json.value.Value.as_str, serde_json.value.Value.as_bool,
      serde_json.value.Value.as_number, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      bind_ok, transport.common.mcp_headers.prim.number_to_string, WP.spec_ok, primitiveText]
  | _ =>
    simp only [primitive_to_string, serde_json.value.Value.as_str, serde_json.value.Value.as_bool,
      serde_json.value.Value.as_number, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      bind_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      WP.spec_ok, primitiveText]

/-! ## PA02: `property_annotations` (lines 112–116; patched 131–135) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::property_annotations`** (PA02)

The annotations of the result are `annotations input_schema`: starting from the value of the root's
`properties` key (line 114), every property reached through `properties` members alone whose schema
has the key `x-mcp-header`, each with the names of its path from the root, its schema and the value
of that key (any JSON value, O3), in pre-order: a property before the properties nested in it, each
`properties` map in the order of its `entries`, which for a Rust map is the ascending byte order of
its keys (O5). Not collected: a key `x-mcp-header` of the root, annotations inside a `properties`
value that is not an object (O1), and annotations reached through any other key (`items`, `$defs`,
`anyOf`, ...). The order is stated relative to the model of `serde_json::Map`, whose `entries` are
in key order for every Rust map.

Premises: the keys fit (`h_keys`, (K)) and the chain fits (`h_chain`, (C): every path at most
`usize::MAX` names, at most `usize::MAX` annotations; the Lean-only bound of the Aeneas `Vec::push`
(lines 127 and 129), accepted by human decision PAD13; see "Premises" in the module docstring).
Exceptions, not premises: (W) stack depth, allocation. Linkage `patch-30` (through PA03, hunk C).
Placement: internal (private; called by PA01, line 171, and PA04, line 142). -/
@[step]
theorem property_annotations_spec (input_schema : JsonObject)
    (h_keys : KeysFitIn (.Object input_schema)) (h_chain : AnnotationsFit input_schema) :
    property_annotations input_schema ⦃ (result : alloc.vec.Vec PropertyAnnotation) =>
      result.val.map Annotation.ofPropertyAnnotation = annotations input_schema ⦄ := by
  obtain ⟨v, hv, hval⟩ := property_annotations_eq input_schema h_keys h_chain
  rw [hv, WP.spec_ok]
  exact hval

/-! ## PA03: `collect_property_annotations` (lines 118–138; patched 137–151) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::collect_property_annotations`** (PA03,
`partial_fixpoint`, mutually recursive with `collect_property_entries`)

The path is returned as it was (each push of line 127 is undone by the pop of line 136), and `out`
is returned extended by `annotationsUnder path properties`, its earlier elements unchanged: the
annotations of the properties reached through `properties` (an object; none for any other value or
`None`, line 123, O1), each with the names of `path` followed by those of its own path and with its
header whatever its JSON value (O3), in pre-order, entries in the order of the `Map` model (O5).

Premises: the keys fit (`h_keys`, (K), for the value of `properties`) and the chain fits (`h_chain`,
(C), with the prefix `path` and the `out.len()` elements of `out`). No premise on the names of the
prefix (only its length enters (C)): they are copied, never read. Exceptions, not premises: (W)
stack depth, allocation. Linkage `patch-30` (hunk C: `collect_property_entries`,
`push_property_annotation`, `value_get`). Placement: internal (private; called by PA02, line 114,
and by itself, line 135). -/
@[step]
theorem collect_property_annotations_spec (properties : Option Value) (path : alloc.vec.Vec Str)
    (out : alloc.vec.Vec PropertyAnnotation)
    (h_keys : ∀ v, properties = some v → KeysFitIn v)
    (h_chain : ChainFits (path.val.map (·.val)) properties out.val.length) :
    collect_property_annotations properties path out ⦃
      (result : alloc.vec.Vec Str × alloc.vec.Vec PropertyAnnotation) =>
      result.1 = path ∧
        ∃ added, result.2.val = out.val ++ added ∧
          added.map Annotation.ofPropertyAnnotation =
            annotationsUnder (path.val.map (·.val)) properties ⦄ := by
  cases properties with
  | none =>
    rw [collect_property_annotations.eq_def]
    simp only [bind_ok, WP.spec_ok]
    exact ⟨trivial, [], by rw [List.append_nil], rfl⟩
  | some v =>
    obtain ⟨out', h, added, hv, hadd⟩ := collectsTo_collect_property_annotations_some v path out
      (h_keys v rfl) h_chain
    rw [h, WP.spec_ok]
    exact ⟨rfl, added, hv, hadd⟩

/-! ## PA04: `param_header_annotations` (lines 141–149; patched 187–194) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::param_header_annotations`** (PA04)

The pairs of the result, as the bytes of the path names and of the header, are
`headerAnnotations input_schema`: of the annotations of PA02 (O1), in the same order (O5), exactly
those whose header is a non-empty string (line 145), each as its path and its header; a header that
is not a string or is empty is skipped, and neither the token, the duplicate nor the type check of
PA01 is applied: a header with spaces, or a single space, is kept as it is (O3).

Premises: the keys and strings fit (`h_texts`, (T): the header is read with `as_str`) and the chain
fits (`h_chain`, (C)). Exceptions, not premises: (W) stack depth, allocation. Linkage `patch-30`
(hunk H: `push_param_header_annotations`; through PA02). Placement: internal (private; called by
`standard_request_headers`, line 305, and `validate_request_headers`, line 362, not covered). -/
@[step]
theorem param_header_annotations_spec (input_schema : JsonObject)
    (h_texts : TextsFitIn (.Object input_schema)) (h_chain : AnnotationsFit input_schema) :
    param_header_annotations input_schema ⦃ (result : alloc.vec.Vec (alloc.vec.Vec Str × Str)) =>
      result.val.map (fun p => (p.1.val.map (·.val), p.2.val)) =
        headerAnnotations input_schema ⦄ := by
  obtain ⟨v, hv, hval⟩ := property_annotations_eq input_schema h_texts.1 h_chain
  have hh : ∀ pa ∈ v.val, ∀ h, pa.header = .String h → UsizeFits h := by
    intro pa hpa h hph
    have ha : Annotation.ofPropertyAnnotation pa ∈ annotations input_schema :=
      hval ▸ List.mem_map_of_mem hpa
    obtain ⟨_, hsch, hhdr⟩ := mem_annotations ha
    have hhdr' : Value.String h ∈ subvalues (Annotation.ofPropertyAnnotation pa).schema := by
      rw [← hph]; exact hhdr
    exact h_texts.2 h (subvalues_subset_of_mem hsch hhdr')
  have hlen : (alloc.vec.Vec.new ((alloc.vec.Vec Str) × Str)).val.length +
      ((v.val.map Annotation.ofPropertyAnnotation).filterMap
        headerPair).length ≤ Usize.max := by
    rw [Proofs.External.WP.vec_new_val, List.length_nil, Nat.zero_add, hval]
    refine Nat.le_trans (List.length_filterMap_le _ _) ?_
    have := h_chain.2
    rw [Nat.zero_add] at this
    exact this
  obtain ⟨out', h1, h2⟩ :=
    push_param_header_annotations_eq v.val v _ rfl hh hlen
  rw [param_header_annotations, hv, bind_ok, Proofs.External.WP.bind_into_iter, h1, WP.spec_ok, h2,
    Proofs.External.WP.vec_new_val, List.map_nil, List.nil_append, hval,
    headerAnnotations_eq_filterMap]

/-! ## PA10: `value_at` (lines 152–154; patched 213–216) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::value_at`** (PA10)

The one result `valueAt arguments (path.val.map (·.val))`: starting from `arguments`, the member
lookup of each key of the path in turn, by the exact bytes of the key (letter case and spaces at the
ends count); `None` as soon as a key is missing or the current value is not an object (a step into
an array, with a key that reads as an index included, or into a scalar); the empty path gives
`Some(arguments)` (O15). PAC1 and PAC2 state the empty path and the composition of two paths on the
translated function.

Premise: the keys fit (`h_keys`, (K), sufficient: only the keys of the objects on the path are
compared). No premise on the keys of the path (any bytes). Exception, not a premise: (W) stack depth
(hunk V). Linkage `patch-30` (hunk V: `value_at_keys`; hunk G). Placement: internal (private; called
by `standard_request_headers`, line 306, and `validate_request_headers`, line 366, not covered). -/
@[step]
theorem value_at_spec (arguments : Value) (path : Slice Str) (h_keys : KeysFitIn arguments) :
    value_at arguments path ⦃ (result : Option Value) =>
      result = valueAt arguments (path.val.map (·.val)) ⦄ := by
  rw [value_at_eq,
    keysWalk_eq_valueAt path.val arguments h_keys, WP.spec_ok]

/-! ## PA01: `validate_param_header_annotations` (lines 163–200; patched 237–251) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::validate_param_header_annotations`**
(PA01)

The one result `validationResult input_schema`, in the Rust order of the checks (O7):
1. `Err(rootMessage)` when the root has the key `x-mcp-header` (lines 164–166), whatever else the
   schema holds;
2. else `Err(offChainMessage)` when the off-chain scan of the root with the chain flag set finds an
   annotation (lines 167–169, PA05; O1, O2);
3. else, for the annotations of PA02 in their order (lines 170–198), the message of the first one
   that fails, each checked in this order: the header is not a string; it is empty; one of its
   characters is not an RFC 9110 `tchar` (G02; nothing is trimmed, O3); its ASCII-lower-cased text
   equals that of an earlier annotation (the set `seen` of line 170, O4, O5); the `type` of its
   schema is not one of `string`, `integer`, `boolean` (O6); no later annotation is checked;
4. else `Ok(())` (line 199).

The messages, with `<prop>` the path names joined with `.` (`pathText`, line 172), `<header>` the
header as written and `<other:?>` `None` or `Some("<type>")` with the `Debug` text of the `type`
string (`optionDebug`):
- `x-mcp-header must annotate a property, not the schema root`
- ``x-mcp-header must sit on a `properties`-only path from the root``
- ``property `<prop>`: x-mcp-header must be a string``
- ``property `<prop>`: x-mcp-header must not be empty``
- ``property `<prop>`: x-mcp-header `<header>` is not a valid HTTP token``
- ``property `<prop>`: duplicate x-mcp-header `<header>` (case-insensitive)``
- ``property `<prop>`: x-mcp-header requires a primitive type
  (string/integer/boolean), got <other:?>``

No bound on the number or length of annotations, names or paths (O12).

Premises: the keys and strings fit (`h_texts`, (T)); the chain fits (`h_chain`, (C)); the path texts
fit (`h_paths`, (J)); the message fits (`h_fault`, (M)); all Lean only. Exceptions, not premises:
(W) stack depth, allocation, (N) (the panic of `RandomState::new` when the set `seen` is created,
line 170; human decision PAD14). Relative to `ExtModel.strDebug` (its opaque
`ExtModel.nonAsciiDebugEscaped`) for a non-ASCII `type` text in the type message. Linkage `patch-30`
(hunk A: `check_annotation`, `prim::join_dot`, `prim::all_tchar` (law PAD5), the five message
functions; through PA02 and PA05). Placement: internal (`pub(crate)`; called by
`cache_tools_from_response`, `streamable_http_client.rs` lines 94–116, not covered). -/
@[step]
theorem validate_param_header_annotations_spec (input_schema : JsonObject)
    (h_texts : TextsFitIn (.Object input_schema)) (h_chain : AnnotationsFit input_schema)
    (h_paths : PathTextsFit input_schema) (h_fault : FaultFits input_schema) :
    validate_param_header_annotations input_schema ⦃ (result : core.result.Result Unit String) =>
      result = validationResult input_schema ⦄ := by
  rw [validate_param_header_annotations_eq input_schema h_texts h_chain h_paths h_fault, WP.spec_ok]

/-! ## PA05: `has_off_chain_annotation` (lines 207–218; patched 288–292) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::has_off_chain_annotation`** (PA05,
`partial_fixpoint`, in the mutual group of PA05–PA07)

The one result `offChainInSchema on_chain schema`: `true` exactly when some entry of the schema, in
the order of `entries` (the scan stops at the first), is `x-mcp-header` with `on_chain` false (line
209); or is `properties` whose value is an object with a member value that holds an annotation off
the chain as a subschema with the same flag (line 210, PA06); or is one of `$defs`, `definitions`,
`dependencies`, `dependentSchemas`, `patternProperties` whose value is an object with such a member
value, with the flag cleared (lines 211–213; the member names are not tested; O2); or is any other
key but `default`, `const`, `enum`, `examples` and `dependentRequired` (whose values are skipped,
line 215) whose value holds one as a subschema with the flag cleared (line 216, PA07: an object as a
schema, an array item by item). Unknown keys and keys that differ from `x-mcp-header` only in letter
case are scanned as subschemas (O1). `keyClass` restates the Rust table of keys; the recursion
restates the code: PAC3 characterises the result without it.

Premise: the keys fit (`h_keys`, (K)). Exception, not a premise: (W) stack depth. Linkage `patch-30`
(hunk O: `entries_have_off_chain_annotation`). Placement: internal (private; called by PA01, line
167, and PA07, line 232). -/
@[step]
theorem has_off_chain_annotation_spec (schema : JsonObject) (on_chain : Bool)
    (h_keys : KeysFitIn (.Object schema)) :
    has_off_chain_annotation schema on_chain ⦃ (result : Bool) =>
      result = offChainInSchema on_chain schema ⦄ := by
  rw [has_off_chain_annotation_eq schema on_chain h_keys, WP.spec_ok]

/-! ## PA06: `schema_map_has_off_chain_annotation` (lines 222–227; patched 319–326) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::schema_map_has_off_chain_annotation`**
(PA06, `partial_fixpoint`, in the mutual group of PA05–PA07)

The one result `offChainInMap on_chain map`: for an object, `true` exactly when the value of one of
its entries, in the order of `entries` (the scan stops at the first), holds an annotation off the
chain as a subschema with the flag `on_chain` (PA07); the entry names are not tested; `false` for a
value that is not an object (lines 222–227; O1).

Premise: the keys fit (`h_keys`, (K)). Exception, not a premise: (W) stack depth. Linkage `patch-30`
(hunk O: `schemas_have_off_chain_annotation`; `is_some_and` as a `match`). Placement: internal
(private; called by PA05, lines 210 and 212). -/
@[step]
theorem schema_map_has_off_chain_annotation_spec (map : Value) (on_chain : Bool)
    (h_keys : KeysFitIn map) :
    schema_map_has_off_chain_annotation map on_chain ⦃ (result : Bool) =>
      result = offChainInMap on_chain map ⦄ := by
  rw [schema_map_has_off_chain_annotation_eq map on_chain h_keys, WP.spec_ok]

/-! ## PA07: `subschema_has_off_chain_annotation` (lines 230–238; patched 345–355) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::subschema_has_off_chain_annotation`**
(PA07, `partial_fixpoint`, in the mutual group of PA05–PA07)

The one result `offChainInValue on_chain value`: an object is scanned as a schema with the flag
`on_chain` (PA05); an array is `true` exactly when one of its items, in order, holds an annotation
off the chain as a subschema with the flag cleared (line 235; nested arrays included); `null`, a
boolean, a number and a string give `false` (line 236; a string `x-mcp-header` included, O1).

Premise: the keys fit (`h_keys`, (K)). Exception, not a premise: (W) stack depth. Linkage `patch-30`
(hunk O: `items_have_off_chain_annotation`; the variants read through `as_object` and `as_array`).
Placement: internal (private; called by PA05, line 216, PA06, line 225, and itself, line 235). -/
@[step]
theorem subschema_has_off_chain_annotation_spec (value : Value) (on_chain : Bool)
    (h_keys : KeysFitIn value) :
    subschema_has_off_chain_annotation value on_chain ⦃ (result : Bool) =>
      result = offChainInValue on_chain value ⦄ := by
  rw [subschema_has_off_chain_annotation_eq value on_chain h_keys, WP.spec_ok]

/-! ## Companions (PAC1–PAC5) -/

/-- **PAC1: the empty path gives the arguments** (PA10; O15): when the path has no key, `value_at`
returns `Some(arguments)` (patched lines 213–228: the first `next` of the slice iterator is `None`).
No premise: no key is compared. No exception. Linkage `patch-30`, as PA10. -/
theorem value_at_eq_ok_some_of_val_eq_nil (arguments : Value) (path : Slice Str)
    (h : path.val = []) :
    value_at arguments path = ok (some arguments) := by
  rw [value_at_eq, h]
  rfl

/-- **PAC2: a path `p ++ q`** (PA10; O15): `value_at` on a path whose keys are those of `p` followed
by those of `q` is the call on `p`, then, if it gives `Some(w)`, the call on `q` from `w`, and
`None` if it gives `None`: the same computation, failure included (an equation of two computations
of the translated code, with no premise). With PA10 it says that the lookup of `q` starts from the
result of `p`. Exception, not a premise: (W) stack depth. Linkage `patch-30`, as PA10. -/
theorem value_at_append (arguments : Value) (path p q : Slice Str)
    (h : path.val = p.val ++ q.val) :
    value_at arguments path =
      (do
        let r ← value_at arguments p
        match r with
        | none => ok none
        | some w => value_at w q) := by
  rw [value_at_eq, h, keysWalk_append,
    value_at_eq]
  congr 1
  funext r
  cases r with
  | none => rfl
  | some w => simp only [value_at_eq]

/-- **PAC3: what the off-chain scan finds** (PA05; O1, O2): `has_off_chain_annotation` gives `true`
exactly when the scan, started on the schema with the flag `on_chain`, reaches with the flag cleared
an object that has the key `x-mcp-header` (`ScanReaches`: through the member values of a
`properties` map, keeping the flag; through those of the five name-to-schema maps, the value of any
other key but `x-mcp-header` and the five instance-data keys, and the items of an array, clearing
it). So, started with the flag set (as PA01 does), an annotation is off the chain exactly when the
way to it is not made only of `properties` members; started with it cleared, every reached
annotation counts. Not a restatement of the recursion: an existence of a finite chain of steps, with
the key table `keyClass`. Premise as PA05. Exception, not a premise: (W) stack depth. Linkage
`patch-30`, as PA05. -/
theorem has_off_chain_annotation_eq_true_iff_scanReaches (schema : JsonObject) (on_chain : Bool)
    (h_keys : KeysFitIn (.Object schema)) :
    has_off_chain_annotation schema on_chain ⦃ (result : Bool) =>
      (result = true ↔ ∃ m : JsonObject, ScanReaches on_chain (.Object schema) false (.Object m) ∧
        ∃ e ∈ m.entries, e.1 = "x-mcp-header") ⦄ := by
  exact WP.spec_mono (has_off_chain_annotation_spec schema on_chain h_keys) (fun r hr => by
    rw [hr]; exact offChainInSchema_eq_true_iff on_chain schema)

/-- **PAC4: when PA01 accepts a schema** (PA01; O1–O6, O12; O7 for context):
`validate_param_header_annotations` returns `Ok(())` exactly when `ValidAnnotations input_schema`:
the root has no key `x-mcp-header`, no annotation is off the chain, every annotation of PA02 is a
non-empty string of RFC 9110 `tchar`s (G02) on a property whose `type` is `string`, `integer` or
`boolean`, and the ASCII-lower-cased headers are pairwise distinct (the check order, O7, and the
messages are PA01's); no bound on the number or length of annotations, names or paths (O12).
Premises and exceptions as PA01. Linkage `patch-30`, as PA01. -/
theorem validate_param_header_annotations_eq_ok_iff (input_schema : JsonObject)
    (h_texts : TextsFitIn (.Object input_schema)) (h_chain : AnnotationsFit input_schema)
    (h_paths : PathTextsFit input_schema) (h_fault : FaultFits input_schema) :
    validate_param_header_annotations input_schema ⦃ (result : core.result.Result Unit String) =>
      (result = .Ok () ↔ ValidAnnotations input_schema) ⦄ := by
  rw [validate_param_header_annotations_eq input_schema h_texts h_chain h_paths h_fault, WP.spec_ok]
  exact validationResult_eq_ok_iff input_schema

/-- **PAC5: what PA04 keeps for a schema that PA01 accepts** (definitions only; PA04, PA01; O1, O3,
O4, O5; O13 for context): when the schema passes PA01's checks (`ValidAnnotations`, PAC4), every
header is a non-empty string, so `headerAnnotations` (PA04, lines 141–149) keeps every annotation of
PA02 (O1), in the same order (O5), as its path and the bytes of its header as written (line 145:
`Some((annotation.path, header.as_str()))`; none is skipped and nothing is trimmed, O3); and these
headers are pairwise distinct up to ASCII case (`asciiToLower` of each byte, the
`to_ascii_lowercase` of line 184 by which the set `seen` of PA01 compares them, lines 170–198; O4).
The branch `_ => []` is never taken under `h`: every header is a string. The statement implies the
form of human decision PAD16: by the first conjunct, the paths of PA04 are those of PA02, in order;
the second conjunct is the same. Combined with PAC4 and PA04 (their exceptions aside) it gives, for
the translated functions: for a schema that meets (T), (C), (J) and (M) (the premises `h_texts`,
`h_chain`, `h_paths` and `h_fault` of PAC4; PA04 takes `h_texts` and `h_chain`), when
`validate_param_header_annotations` returns `Ok(())`, `param_header_annotations` returns exactly
these pairs (its result read as bytes, as in PA04).

O4 records that the header name that `standard_request_headers` builds and
`validate_request_headers` looks up is `Mcp-Param-` followed by the annotation as written (lines 312
and 364). O13 records that the client checks tool schemas only for protocol versions from
`STANDARD_HEADERS` on: `cache_tools_from_response` (`streamable_http_client.rs` lines 94–116)
removes from a `tools/list` result every tool whose input schema PA01 refuses and caches, by name,
the schema of every tool it accepts; `build_request_headers` (lines 45–71 there) builds the
`Mcp-Param-*` headers of a `tools/call` from the cached schema of the named tool (line 66 there:
through `standard_request_headers`, which calls PA04, `mcp_headers.rs` line 305), and from none when
no schema is cached.

A statement about the definitions alone: no premise beyond `h`, no exception, no linkage. Human
decisions PAD16 (this companion) and PAD17 (the exact pairs, in one statement). Placement: internal,
with the companions. -/
theorem headerAnnotations_eq_map_and_nodup_of_validAnnotations (input_schema : JsonObject)
    (h : ValidAnnotations input_schema) :
    headerAnnotations input_schema =
        (annotations input_schema).map (fun a =>
          (a.path, match a.header with
            | .String s => utf8Bytes s
            | _ => [])) ∧
      ((headerAnnotations input_schema).map fun p =>
        p.2.map Defs.MetadataResolver.asciiToLower).Nodup := by
  obtain ⟨-, -, hgood, hnodup⟩ := h
  have hne : ∀ a ∈ annotations input_schema, ∃ h, a.header = .String h ∧ h ≠ "" := fun a ha => by
    obtain ⟨hd, hh, he, -⟩ := hgood a ha
    exact ⟨hd, hh, he⟩
  rw [headerAnnotations_eq_filterMap]
  refine ⟨?_, ?_⟩
  · rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun a ha => ?_
    obtain ⟨hd, hh, he⟩ := hne a ha
    simp only [headerPair, Function.comp_apply, hh, he, ite_false]
  · rw [map_filterMap_headerPair_eq_map_lowerHeader _ hne]
    exact hnodup

end rmcp.transport.common.mcp_headers
