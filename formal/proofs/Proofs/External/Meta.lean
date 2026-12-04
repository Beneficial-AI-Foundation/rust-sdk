/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Proofs.External.ElicitationSchema
public import Proofs.External.Skill
public import Proofs.External.Std
public import Proofs.External.WP

@[expose] public section

/-!
# Laws and specs of the externals of the `_meta` helpers (Y01–Y27, translation patch 09)

Spec theorems for the models of `formal/trusted/Rmcp/FunsExternal.lean`, section "`_meta`
helpers" (human decision YD1, 2026-11-29): the thirteen `meta::prim` wrappers that translation
patch 09 adds and the `core`/`serde_json` functions that the targets Y01–Y27 reach. Most externals
have a theorem named after them with `_spec` (or `_eq` for an equation that holds for every input);
the others have equations for the cases the targets need: `Option::and_then` (`and_then_none`,
`and_then_some`), `Value::as_str` (`as_str_string_spec`, `as_str_eq_none`), `Map::get` at the
translation's instances (`get_str_spec`), `prim::decode_logging_level` (the string form only,
`decode_logging_level_string_eq`) and `prim::decode_protocol_version` (non-strings and unknown
version strings, `decode_protocol_version_eq_none`, `decode_protocol_version_string_eq`; no lemma
for the five known versions).

Section "Laws" proves facts of the exact models only (none about the `opaque` constants
`f64IntegralToI64`, `decodeImplementation`, `decodeClientCapabilities`, `encodeImplementation`,
`encodeClientCapabilities`, whose facts enter statements as explicit premises, review rule
"serde outcomes"): decoding an encoded `NumberOrString`
(`decodeNumberOrString_encodeNumberOrString_number`,
`decodeNumberOrString_encodeNumberOrString_string`) or `LoggingLevel`
(`decode_logging_level_encode_logging_level`) gives it back;
`prim::extend_map` keeps the entries of a `serde_json::Map` sorted by key
(`sortedByKey_extend_map`), the invariant under which the model of `Map::get` (a linear lookup)
agrees with the `BTreeMap` search; and the lookup `Map::get` at the instances of the translation
(`K = String`, `Q = str`) is `List.find?` on the UTF-8 bytes (`get_str_spec`). Added with the
request/notification parameter builders of `model.rs` (RP23, RP25, RP29, 2026-12-04): the
`str::to_owned` model and the encoding of a string `NumberOrString` fail with `undef` on bytes
that are not UTF-8 (`to_owned_eq_fail`, `encodeNumberOrString_string_eq_fail`).
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace Proofs.External.Meta

open ExtModel Proofs.External.Skill Proofs.External.ElicitationSchema Proofs.External.Utf8

/-! ## `core` and `serde_json` functions -/

/-- **Spec theorem for `<str as Ord>::cmp`**: the order of the bytes. -/
@[step]
theorem Str.Insts.CoreCmpOrd.cmp_spec (self other : Str) :
    Str.Insts.CoreCmpOrd.cmp self other
      ⦃ (result : Ordering) => result = bytesCmp self.val other.val ⦄ := by
  simp only [Str.Insts.CoreCmpOrd.cmp, WP.spec_ok]

/-- **Spec theorem for `<str as PartialOrd>::partial_cmp`**: `some` of the `Ord` result. -/
@[step]
theorem Str.Insts.CoreCmpPartialOrdStr.partial_cmp_spec (self other : Str) :
    Str.Insts.CoreCmpPartialOrdStr.partial_cmp self other
      ⦃ (result : Option Ordering) => result = some (bytesCmp self.val other.val) ⦄ := by
  simp only [Str.Insts.CoreCmpPartialOrdStr.partial_cmp, WP.spec_ok]

/-- `a < b` on `&str` at the generated instance (the default `lt` of `PartialOrd`) is the byte
order `bytesLt`. -/
theorem lt_str_eq (a b : Str) :
    core.cmp.impls.PartialOrdShared.lt rmcp.Str.Insts.CoreCmpPartialOrdStr a b =
      ok (bytesLt a.val b.val) := by
  simp only [core.cmp.impls.PartialOrdShared.lt, core.cmp.PartialOrd.lt.default,
    core.cmp.PartialOrd.lt_body, Str.Insts.CoreCmpPartialOrdStr.partial_cmp, bind_tc_ok]
  by_cases h : bytesLt a.val b.val = true
  · simp [h, (bytesCmp_eq_lt_iff _ _).2 h]
  · have h' : bytesCmp a.val b.val ≠ .lt := fun h' => h ((bytesCmp_eq_lt_iff _ _).1 h')
    simp [h, h']

/-- `a <= b` on `&str` at the generated instance (the default `le` of `PartialOrd`) is the negation
of the byte order `bytesLt` in the other direction. -/
theorem le_str_eq (a b : Str) :
    core.cmp.impls.PartialOrdShared.le rmcp.Str.Insts.CoreCmpPartialOrdStr a b =
      ok (!bytesLt b.val a.val) := by
  simp only [core.cmp.impls.PartialOrdShared.le, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body, Str.Insts.CoreCmpPartialOrdStr.partial_cmp, bind_tc_ok,
    ok.injEq, Option.some.injEq]
  rcases h : bytesCmp a.val b.val with _ | _ | _
  · rw [bytesCmp_eq_lt_iff] at h
    have h' : bytesLt b.val a.val = false := Bool.eq_false_iff.2 fun h' =>
      absurd (bytesLt_trans h h') (by rw [bytesLt_self]; decide)
    simp only [true_or, h', Bool.not_false, decide_true]
  · rw [bytesCmp_eq_eq_iff] at h
    simp only [h, bytesLt_self, or_true, Bool.not_false, decide_true]
  · rw [bytesCmp_eq_gt_iff] at h
    simp only [h, reduceCtorEq, or_self, Bool.not_true, decide_false]

/-- `Option::and_then` of `None` is `None`. -/
theorem core.option.Option.and_then_none {T U F : Type}
    (inst : core.ops.function.FnOnce F T (Option U)) (f : F) :
    core.option.Option.and_then inst none f = ok none := rfl

/-- `Option::and_then` of `Some x` calls the function on `x`. -/
theorem core.option.Option.and_then_some {T U F : Type}
    (inst : core.ops.function.FnOnce F T (Option U)) (x : T) (f : F) :
    core.option.Option.and_then inst (some x) f = inst.call_once f x := rfl

/-- Lookup with the instances of the translation (`Borrow<str> for String`, `Eq for str`) is
`List.find?` on the UTF-8 bytes of the keys, for keys of at most `Usize.max` bytes (every Rust
`String`). -/
theorem find_str {V : Type} (q : Str) :
    ∀ entries : List (String × V), (∀ e ∈ entries, e.1.utf8ByteSize ≤ Usize.max) →
      ExtModel.HashMap.find rmcp.alloc.string.String.Insts.CoreBorrowBorrowStr
        rmcp.Str.Insts.CoreCmpEq q entries =
      ok ((entries.find? (fun e => decide (utf8 e.1 = q.val))).map Prod.snd)
  | [], _ => rfl
  | (k, v) :: rest, h => by
    obtain ⟨kb, hkb, hkbv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreBorrowBorrowStr.borrow_spec k (h (k, v) List.mem_cons_self))
    simp only [ExtModel.HashMap.find, rmcp.alloc.string.String.Insts.CoreBorrowBorrowStr,
      rmcp.Str.Insts.CoreCmpEq, rmcp.Str.Insts.CoreCmpPartialEqStr,
      Str.Insts.CoreCmpPartialEqStr.eq, hkb, bind_ok, List.find?_cons, hkbv]
    by_cases hq : q.val = utf8 k
    · simp [hq]
    · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, Ne.symm hq]
      exact find_str q rest (fun e he => h e (List.mem_cons_of_mem _ he))

/-- **Spec theorem for `Map<String, Value>::get`** at the instances of the translation
(`Q = str`): the value of the first entry whose key has the bytes of `key` (with sorted, hence
distinct, keys the only one), for keys of at most `Usize.max` bytes. -/
theorem serde_json.map.MapStringValue.get_str_spec
    (self : serde_json.map.Map String serde_json.value.Value) (key : Str)
    (h : ∀ e ∈ self.entries, e.1.utf8ByteSize ≤ Usize.max) :
    serde_json.map.MapStringValue.get rmcp.alloc.string.String.Insts.CoreBorrowBorrowStr
        rmcp.Str.Insts.CoreCmpOrd rmcp.Str.Insts.CoreCmpEq rmcp.Str.Insts.CoreHashHash self key
      ⦃ (result : Option serde_json.value.Value) =>
        result = (self.entries.find? (fun e => decide (utf8 e.1 = key.val))).map Prod.snd ⦄ := by
  simp only [serde_json.map.MapStringValue.get, find_str key self.entries h, WP.spec_ok]

/-- **Spec theorem for `Map<String, Value>::default`**: the empty map. -/
@[step]
theorem serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default_spec :
    serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default
      ⦃ (result : serde_json.map.Map String serde_json.value.Value) => result.entries = [] ⦄ := by
  simp only [serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `Value::as_str`** on a string (of at most `Usize.max` bytes, as every Rust
`String`): `some` of its bytes. -/
@[step]
theorem serde_json.value.Value.as_str_string_spec (s : String) (h : s.utf8ByteSize ≤ Usize.max) :
    serde_json.value.Value.as_str (.String s)
      ⦃ (result : Option Str) => ∃ t, result = some t ∧ t.val = utf8 s ⦄ := by
  obtain ⟨t, ht, htv⟩ := Proofs.External.WP.exists_ok_of_spec (alloc.string.String.as_str_spec s h)
  simp only [serde_json.value.Value.as_str, ht, bind_ok, WP.spec_ok]
  exact ⟨t, rfl, htv⟩

/-- `Value::as_str` of a value that is not a string is `None`. -/
theorem serde_json.value.Value.as_str_eq_none (v : serde_json.value.Value)
    (hv : ∀ s, v ≠ .String s) : serde_json.value.Value.as_str v = ok none := by
  cases v with
  | String s => exact absurd rfl (hv s)
  | _ => rfl

/-! ## `meta::prim` -/

/-- **Spec theorem for `prim::string_value`**: `Value::String(value)`. -/
@[step]
theorem model.meta.prim.string_value_spec (value : String) :
    model.meta.prim.string_value value
      ⦃ (result : serde_json.value.Value) => result = .String value ⦄ := by
  simp only [model.meta.prim.string_value, WP.spec_ok]

/-- **Spec theorem for `prim::extend_map`**: every entry of `other`, in order, inserted with
`mapInsert`. -/
@[step]
theorem model.meta.prim.extend_map_spec
    (map other : serde_json.map.Map String serde_json.value.Value) :
    model.meta.prim.extend_map map other
      ⦃ (result : serde_json.map.Map String serde_json.value.Value) =>
        result.entries = other.entries.foldl (fun acc e => (mapInsert e.1 e.2 acc).2)
          map.entries ⦄ := by
  simp only [model.meta.prim.extend_map, WP.spec_ok]

/-- **Spec theorem for `prim::decode_progress_token`**: `decodeNumberOrString`. -/
theorem model.meta.prim.decode_progress_token_eq (value : serde_json.value.Value) :
    model.meta.prim.decode_progress_token value = decodeNumberOrString value := rfl

/-- **Spec theorem for `prim::decode_request_id`**: `decodeNumberOrString`. -/
theorem model.meta.prim.decode_request_id_eq (value : serde_json.value.Value) :
    model.meta.prim.decode_request_id value = decodeNumberOrString value := rfl

/-- **Spec theorem for `prim::encode_progress_token`**: `encodeNumberOrString`. -/
theorem model.meta.prim.encode_progress_token_eq (value : model.ProgressToken) :
    model.meta.prim.encode_progress_token value = encodeNumberOrString value := rfl

/-- **Spec theorem for `prim::encode_request_id`**: `encodeNumberOrString`. -/
theorem model.meta.prim.encode_request_id_eq (value : model.NumberOrString) :
    model.meta.prim.encode_request_id value = encodeNumberOrString value := rfl

/-- **Spec theorem for `prim::decode_protocol_version`** on a value that is not a string:
`None`. -/
theorem model.meta.prim.decode_protocol_version_eq_none (value : serde_json.value.Value)
    (hv : ∀ s, value ≠ .String s) : model.meta.prim.decode_protocol_version value = ok none := by
  cases value with
  | String s => exact absurd rfl (hv s)
  | _ => rfl

/-- **Spec theorem for `prim::decode_protocol_version`** on a string that is not a known
version: the owned version of that string. -/
theorem model.meta.prim.decode_protocol_version_string_eq (s : String)
    (hs : s ∉ ["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25", "2026-07-28"]) :
    model.meta.prim.decode_protocol_version (.String s) = ok (some (.Owned s)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [model.meta.prim.decode_protocol_version, h1, h2, h3, h4, h5, ↓reduceIte]

/-- **Spec theorem for `prim::decode_implementation`**: the opaque outcome. -/
@[step]
theorem model.meta.prim.decode_implementation_spec (value : serde_json.value.Value) :
    model.meta.prim.decode_implementation value
      ⦃ (result : Option model.Implementation) => result = decodeImplementation value ⦄ := by
  simp only [model.meta.prim.decode_implementation, WP.spec_ok]

/-- **Spec theorem for `prim::decode_client_capabilities`**: the opaque outcome. -/
@[step]
theorem model.meta.prim.decode_client_capabilities_spec (value : serde_json.value.Value) :
    model.meta.prim.decode_client_capabilities value
      ⦃ (result : Option model.capabilities.ClientCapabilities) =>
        result = decodeClientCapabilities value ⦄ := by
  simp only [model.meta.prim.decode_client_capabilities, WP.spec_ok]

/-- **Spec theorem for `prim::encode_implementation`**: the opaque outcome; never fails. -/
@[step]
theorem model.meta.prim.encode_implementation_spec (value : model.Implementation) :
    model.meta.prim.encode_implementation value
      ⦃ (result : serde_json.value.Value) => result = encodeImplementation value ⦄ := by
  simp only [model.meta.prim.encode_implementation, WP.spec_ok]

/-- **Spec theorem for `prim::encode_client_capabilities`**: the opaque outcome; never fails. -/
@[step]
theorem model.meta.prim.encode_client_capabilities_spec
    (value : model.capabilities.ClientCapabilities) :
    model.meta.prim.encode_client_capabilities value
      ⦃ (result : serde_json.value.Value) => result = encodeClientCapabilities value ⦄ := by
  simp only [model.meta.prim.encode_client_capabilities, WP.spec_ok]

/-- **Spec theorem for `prim::encode_logging_level`**: the string of the variant name. -/
@[step]
theorem model.meta.prim.encode_logging_level_spec (value : model.LoggingLevel) :
    model.meta.prim.encode_logging_level value
      ⦃ (result : serde_json.value.Value) => result = .String (loggingLevelName value) ⦄ := by
  simp only [model.meta.prim.encode_logging_level, WP.spec_ok]

/-- **Spec theorem for `prim::decode_logging_level`** on a string: the variant of that name, if
any. -/
theorem model.meta.prim.decode_logging_level_string_eq (s : String) :
    model.meta.prim.decode_logging_level (.String s) = ok (loggingLevelOfName s) := rfl

/-! ## Laws -/

/-- Each variant name names its variant. -/
theorem loggingLevelOfName_loggingLevelName (l : model.LoggingLevel) :
    loggingLevelOfName (loggingLevelName l) = some l := by
  cases l <;> rfl

/-- Decoding the encoding of a log level gives it back. -/
theorem decode_logging_level_encode_logging_level (l : model.LoggingLevel) :
    (do let v ← model.meta.prim.encode_logging_level l; model.meta.prim.decode_logging_level v) =
      ok (some l) := by
  simp only [model.meta.prim.encode_logging_level, bind_ok,
    model.meta.prim.decode_logging_level_string_eq, loggingLevelOfName_loggingLevelName]

/-- `numberOfI64` builds `negInt` exactly for a negative integer (the invariant of `N::NegInt`). -/
theorem numberOfI64_eq_negInt_iff (i j : I64) : numberOfI64 i = .negInt j ↔ i.val < 0 ∧ j = i := by
  unfold numberOfI64
  split <;> rename_i h <;> simp [h, eq_comm]

/-- Decoding the encoding of an integer `NumberOrString` gives it back. -/
theorem decodeNumberOrString_encodeNumberOrString_number (i : I64) :
    (do let v ← encodeNumberOrString (.Number i); decodeNumberOrString v) =
      ok (some (.Number i)) := by
  simp only [encodeNumberOrString, bind_ok, numberOfI64]
  split
  · simp only [decodeNumberOrString]
  · rename_i h
    have hle : (⟨i.bv⟩ : U64).val ≤ 9223372036854775807 := by
      simp only [IScalar.val] at h
      have hmsb : i.bv.msb = false := by
        rw [BitVec.msb_eq_toInt]; simpa using h
      have hx := BitVec.toInt_eq_msb_cond i.bv
      simp only [hmsb, Bool.false_eq_true, ↓reduceIte] at hx
      have hlt := BitVec.toInt_lt (x := i.bv)
      simp only [UScalar.val]
      have : (2 : Int) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by decide
      omega
    simp only [decodeNumberOrString, hle, ↓reduceIte]

/-- Decoding the encoding of a string `NumberOrString` (the bytes of a string, as every Rust
`Arc<str>`) gives it back. -/
theorem decodeNumberOrString_encodeNumberOrString_string (s : alloc.rcs.arc.Arc Str) (t : String)
    (ht : s.data.val = utf8 t) :
    (do let v ← encodeNumberOrString (.String s); decodeNumberOrString v) =
      ok (some (.String s)) := by
  have hlen : t.utf8ByteSize ≤ Usize.max := by
    rw [← length_utf8, ← ht]; exact s.data.property
  obtain ⟨u, hu, huv⟩ :=
    Proofs.External.WP.exists_ok_of_spec (alloc.string.String.as_str_spec t hlen)
  have hus : u = s.data := Slice.ext _ _ (huv.trans ht.symm)
  simp only [encodeNumberOrString, Str.Insts.AllocBorrowToOwnedString.to_owned, ht,
    strOfBytes?_utf8, bind_ok, decodeNumberOrString, hu, hus]

/-- `str::to_owned` of bytes that are not UTF-8 fails with `undef` (no Rust `&str` has such
bytes). -/
theorem to_owned_eq_fail (s : Str) (h : ¬ IsUtf8 s.val) :
    Str.Insts.AllocBorrowToOwnedString.to_owned s = fail .undef := by
  have hn : strOfBytes? s.val = none :=
    (Proofs.External.Utf8.strOfBytes?_eq_none_iff _).2 fun t ht => h ⟨t, ht⟩
  simp only [Str.Insts.AllocBorrowToOwnedString.to_owned, hn]

/-- The encoding of a string `NumberOrString` whose bytes are not UTF-8 fails with `undef` (the
`str::to_owned` model; no Rust `Arc<str>` has such bytes). -/
theorem encodeNumberOrString_string_eq_fail (s : alloc.rcs.arc.Arc Str)
    (h : ¬ IsUtf8 s.data.val) : encodeNumberOrString (.String s) = fail .undef := by
  simp only [encodeNumberOrString, to_owned_eq_fail _ h, bind_fail]

/-- `prim::extend_map` keeps the entries sorted by key (every map the helpers build from the
empty map, with `insert` and `extend`, is sorted, the invariant of the `Map::get` model). -/
theorem sortedByKey_extend_map (map other : serde_json.map.Map String serde_json.value.Value)
    (h : SortedByKey map.entries) :
    model.meta.prim.extend_map map other
      ⦃ (result : serde_json.map.Map String serde_json.value.Value) =>
        SortedByKey result.entries ⦄ := by
  simp only [model.meta.prim.extend_map, WP.spec_ok]
  generalize map.entries = l at h
  induction other.entries generalizing l with
  | nil => exact h
  | cons e rest ih => exact ih _ (sortedByKey_mapInsert e.1 e.2 l h)

end Proofs.External.Meta
