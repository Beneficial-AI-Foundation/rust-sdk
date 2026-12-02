/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Meta
public import Proofs.Defs.Meta
public import Proofs.External.Meta
public import Proofs.External.String
public import Proofs.External.WP
public import Proofs.Model.Skill.Verify

@[expose] public section

/-!
# Lemmas for the `meta.rs` proofs (Y01–Y27)

Shared lemmas of `Proofs.Model.Meta.{MetaObject, RequestMetaObject, NotificationMetaObject}`: the
reserved-key constants, `Map::get` as `mapLookup`, the insertion and `extend` models against
`Inserted` and `Extended`, the `MetaObject` helpers `get_str`, `set_str`, `insert_serialized`,
`decode_value`, the codecs of `NumberOrString`, `ProtocolVersion` and `LoggingLevel` against the
relations of `Defs.Meta`, and the map that `with_client_context` builds. None is about an opaque
constant beyond passing it through.

Source: "crates/rmcp/src/model/meta.rs" at upstream `7caec76` (patched copy: translation patch 09).
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits KeysSorted mapLookup)
open Defs.Meta

namespace Proofs.Model.Meta

open rmcp ExtModel Proofs.External.Skill Proofs.External.Meta Proofs.External.Utf8
  Proofs.External.ElicitationSchema Proofs.Model.Skill

/-! ## Field constants -/

/-- The bytes of `TRACEPARENT_FIELD` are those of `traceparentKey`. -/
theorem TRACEPARENT_FIELD_val :
    model.meta.MetaObject.TRACEPARENT_FIELD.val = utf8 traceparentKey := by
  unfold model.meta.MetaObject.TRACEPARENT_FIELD; exact toStr_val _ _
/-- The bytes of `TRACESTATE_FIELD` are those of `tracestateKey`. -/
theorem TRACESTATE_FIELD_val :
    model.meta.MetaObject.TRACESTATE_FIELD.val = utf8 tracestateKey := by
  unfold model.meta.MetaObject.TRACESTATE_FIELD; exact toStr_val _ _
/-- The bytes of `BAGGAGE_FIELD` are those of `baggageKey`. -/
theorem BAGGAGE_FIELD_val :
    model.meta.MetaObject.BAGGAGE_FIELD.val = utf8 baggageKey := by
  unfold model.meta.MetaObject.BAGGAGE_FIELD; exact toStr_val _ _
/-- The bytes of `PROGRESS_TOKEN_FIELD` are those of `progressTokenKey`. -/
theorem PROGRESS_TOKEN_FIELD_val :
    model.meta.RequestMetaObject.PROGRESS_TOKEN_FIELD.val = utf8 progressTokenKey := by
  unfold model.meta.RequestMetaObject.PROGRESS_TOKEN_FIELD; exact toStr_val _ _
/-- The bytes of `META_KEY_PROTOCOL_VERSION` are those of `protocolVersionKey`. -/
theorem META_KEY_PROTOCOL_VERSION_val :
    model.meta.RequestMetaObject.META_KEY_PROTOCOL_VERSION.val = utf8 protocolVersionKey := by
  unfold model.meta.RequestMetaObject.META_KEY_PROTOCOL_VERSION; exact toStr_val _ _
/-- The bytes of `META_KEY_CLIENT_INFO` are those of `clientInfoKey`. -/
theorem META_KEY_CLIENT_INFO_val :
    model.meta.RequestMetaObject.META_KEY_CLIENT_INFO.val = utf8 clientInfoKey := by
  unfold model.meta.RequestMetaObject.META_KEY_CLIENT_INFO; exact toStr_val _ _
/-- The bytes of `META_KEY_CLIENT_CAPABILITIES` are those of
`clientCapabilitiesKey`. -/
theorem META_KEY_CLIENT_CAPABILITIES_val :
    model.meta.RequestMetaObject.META_KEY_CLIENT_CAPABILITIES.val =
      utf8 clientCapabilitiesKey := by
  unfold model.meta.RequestMetaObject.META_KEY_CLIENT_CAPABILITIES; exact toStr_val _ _
/-- The bytes of `META_KEY_LOG_LEVEL` are those of `logLevelKey`. -/
theorem META_KEY_LOG_LEVEL_val :
    model.meta.RequestMetaObject.META_KEY_LOG_LEVEL.val = utf8 logLevelKey := by
  unfold model.meta.RequestMetaObject.META_KEY_LOG_LEVEL; exact toStr_val _ _
/-- The bytes of `META_KEY_SUBSCRIPTION_ID` are those of `subscriptionIdKey`. -/
theorem META_KEY_SUBSCRIPTION_ID_val :
    model.meta.NotificationMetaObject.META_KEY_SUBSCRIPTION_ID.val = utf8 subscriptionIdKey := by
  unfold model.meta.NotificationMetaObject.META_KEY_SUBSCRIPTION_ID; exact toStr_val _ _
/-- `ProtocolVersion::V_2026_07_28` is the borrowed literal `"2026-07-28"`. -/
theorem V_2026_07_28_eq :
    model.ProtocolVersion.V_2026_07_28 = .Borrowed (toStr "2026-07-28") := by
  unfold model.ProtocolVersion.V_2026_07_28; rfl

/-- A string whose bytes are those of a `Str` fits in a slice. -/
theorem usizeFits_of_val_eq {f : Str} {k : String} (hk : f.val = utf8 k) : UsizeFits k := by
  unfold UsizeFits; rw [← length_utf8, ← hk]; exact f.property

/-- `str::to_owned` of the bytes of a string is that string. -/
theorem to_owned_eq_of_val_eq {f : Str} {k : String} (h : f.val = utf8 k) :
    Str.Insts.AllocBorrowToOwnedString.to_owned f = ok k := by
  simp only [Str.Insts.AllocBorrowToOwnedString.to_owned, h, strOfBytes?_utf8]

/-! ## Maps -/

/-- `Map::get` at the instances of the translation is `mapLookup` of the key whose bytes are
those of the `Str` argument, for keys that fit in a slice. -/
theorem get_eq_mapLookup (m : JsonObject) (key : Str) (k : String) (hk : key.val = utf8 k)
    (h : KeysFit m) :
    serde_json.map.MapStringValue.get alloc.string.String.Insts.CoreBorrowBorrowStr
      Str.Insts.CoreCmpOrd Str.Insts.CoreCmpEq Str.Insts.CoreHashHash m key =
      ok (mapLookup m k) := by
  rw [serde_json.map.MapStringValue.get, find_str key m.entries h, mapLookup]
  congr 3
  funext e
  rw [hk]
  by_cases he : e.1 = k
  · rw [he]; simp
  · have : (e.1 == k) = false := by simpa using he
    rw [this]
    exact decide_eq_false fun h => he (utf8_injective h)

/-- Inserting a key that fits keeps `KeysFit`. -/
theorem keysFit_mapInsert (m : JsonObject) (k : String) (v : serde_json.value.Value)
    (hk : UsizeFits k) (h : KeysFit m) :
    KeysFit ({ entries := (mapInsert k v m.entries).2 } : JsonObject) :=
  forall_mem_mapInsert k v (fun s => UsizeFits s) hk m.entries h

/-- The lookups after `mapInsert`: the inserted value at its key, unchanged elsewhere. -/
theorem mapLookup_mapInsert (m : JsonObject) (k : String) (v : serde_json.value.Value)
    (k' : String) :
    mapLookup ({ entries := (mapInsert k v m.entries).2 } : JsonObject) k' =
      if k' = k then some v else mapLookup m k' :=
  map_snd_find?_mapInsert k v k' m.entries

/-- `mapInsert` meets `Inserted`. -/
theorem inserted_mapInsert (m : JsonObject) (k : String) (v : serde_json.value.Value) :
    Inserted m k v ({ entries := (mapInsert k v m.entries).2 } : JsonObject) :=
  ⟨mapLookup_mapInsert m k v, fun h => by
    rw [keysSorted_iff_sortedByKey] at h ⊢; exact sortedByKey_mapInsert k v _ h⟩

/-- No entry has a key that is not among the keys. -/
theorem find?_fst_eq_none_of_not_mem (k : String) (l : List (String × serde_json.value.Value))
    (h : k ∉ l.map Prod.fst) : l.find? (fun e => e.1 == k) = none := by
  rw [List.find?_eq_none]
  intro x hx hxk
  rw [beq_iff_eq] at hxk
  exact h (List.mem_map.2 ⟨x, hx, hxk⟩)

/-- The lookups after inserting the entries of a list with distinct keys in turn: the value in
the list if the key is there, else the old one. -/
theorem map_snd_find?_foldl_mapInsert : ∀ (l acc : List (String × serde_json.value.Value)),
    (l.map Prod.fst).Nodup → ∀ k,
      ((l.foldl (fun acc e => (mapInsert e.1 e.2 acc).2) acc).find? (fun e => e.1 == k)).map
          Prod.snd =
        ((l.find? (fun e => e.1 == k)).map Prod.snd).or
          ((acc.find? (fun e => e.1 == k)).map Prod.snd)
  | [], acc, _, k => by simp
  | e :: rest, acc, hnd, k => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, map_snd_find?_foldl_mapInsert rest _ hnd.2 k, map_snd_find?_mapInsert]
    by_cases hk : k = e.1
    · subst hk
      simp [find?_fst_eq_none_of_not_mem _ _ hnd.1]
    · simp [hk, Ne.symm hk]

/-- Inserting the entries of `other` in turn (the model of `prim::extend_map`) meets
`Extended`. -/
theorem extended_foldl_mapInsert (self other : JsonObject) :
    Extended self other
      ({ entries := other.entries.foldl (fun acc e => (mapInsert e.1 e.2 acc).2)
          self.entries } : JsonObject) := by
  refine ⟨fun hnd k => map_snd_find?_foldl_mapInsert other.entries self.entries hnd k, fun h => ?_⟩
  rw [keysSorted_iff_sortedByKey] at h ⊢
  dsimp only
  generalize self.entries = l at h
  induction other.entries generalizing l with
  | nil => exact h
  | cons e rest ih => exact ih _ (sortedByKey_mapInsert e.1 e.2 l h)

/-! ## `MetaObject` helpers -/

/-- `MetaObject::get_str`: the bytes of the string stored under the key, if any. -/
theorem get_str_eq_stringAt (m : JsonObject) (field : Str) (k : String) (hk : field.val = utf8 k)
    (h : KeysFit m) (hv : StringAtFits m k) :
    model.meta.MetaObject.get_str m field ⦃ (result : Option Str) =>
      result.map (·.val) = (stringAt m k).map utf8Bytes ⦄ := by
  unfold model.meta.MetaObject.get_str
  rw [get_eq_mapLookup m field k hk h, bind_ok]
  unfold stringAt
  cases hl : mapLookup m k with
  | none => simp only [WP.spec_ok, Option.map_none, Option.bind_none]
  | some v =>
    cases v with
    | String s =>
      obtain ⟨t, ht, htv⟩ :=
        Proofs.External.WP.exists_ok_of_spec (alloc.string.String.as_str_spec s (hv s hl))
      simp only [serde_json.value.Value.as_str, ht, bind_ok, WP.spec_ok, Option.map_some,
        Option.bind_some, stringOfValue, htv, utf8Bytes_eq_utf8]
    | _ => simp [serde_json.value.Value.as_str, stringOfValue, WP.spec_ok]

/-- `MetaObject::set_str` inserts the string the caller's conversion returns. -/
theorem set_str_eq {T0 : Type} (inst : core.convert.Into T0 String) (self : JsonObject)
    (field : Str) (k : String) (hk : field.val = utf8 k) (value : T0) (s : String)
    (h : inst.into value = ok s) :
    model.meta.MetaObject.set_str inst self field value =
      ok { entries := (mapInsert k (.String s) self.entries).2 } := by
  simp only [model.meta.MetaObject.set_str, to_owned_eq_of_val_eq hk, h,
    model.meta.prim.string_value,
    serde_json.map.MapStringValue.insert, bind_ok]
  rfl

/-- `MetaObject::insert_serialized` inserts the value under the key. -/
theorem insert_serialized_eq (self : JsonObject) (key : Str) (k : String)
    (hk : key.val = utf8 k) (v : serde_json.value.Value) :
    model.meta.MetaObject.insert_serialized self key v =
      ok { entries := (mapInsert k v self.entries).2 } := by
  simp only [model.meta.MetaObject.insert_serialized, to_owned_eq_of_val_eq hk,
    serde_json.map.MapStringValue.insert, bind_ok]
  rfl

/-- `MetaObject::decode_value` applies the decoder to `mapLookup` of the key. -/
theorem decode_value_eq_and_then {T T1 : Type}
    (inst : core.ops.function.FnOnce T1 serde_json.value.Value (Option T)) (self : JsonObject)
    (key : Str) (k : String) (hk : key.val = utf8 k) (h : KeysFit self) (d : T1) :
    model.meta.MetaObject.decode_value inst self key d =
      core.option.Option.and_then inst (mapLookup self k) d := by
  simp only [model.meta.MetaObject.decode_value, get_eq_mapLookup self key k hk h, bind_ok]

/-- `MetaObject::extend` is the model of `prim::extend_map`. -/
theorem extend_eq (self other : JsonObject) :
    model.meta.MetaObject.extend self other =
      ok (⟨other.entries.foldl (fun acc e => (mapInsert e.1 e.2 acc).2) self.entries⟩ :
        JsonObject) := by
  simp only [model.meta.MetaObject.extend, model.meta.prim.extend_map, bind_ok]

/-! ## Serde -/

/-- The encoder of `NumberOrString` returns the value `NumberOrStringEncodes` describes, for
the bytes of a string token that are UTF-8. -/
theorem exists_encodeNumberOrString_eq_ok (t : model.NumberOrString)
    (h : ∀ s, t = .String s → IsUtf8 s.data.val) :
    ∃ v, encodeNumberOrString t = ok v ∧ NumberOrStringEncodes t v := by
  cases t with
  | Number i => exact ⟨_, rfl, rfl⟩
  | String s =>
    obtain ⟨t, ht⟩ := h s rfl
    refine ⟨.String t, ?_, t, ht.symm, rfl⟩
    simp only [encodeNumberOrString, Str.Insts.AllocBorrowToOwnedString.to_owned, ht,
      strOfBytes?_utf8, bind_ok]

/-- The value of `i64::MAX`. -/
theorem i64_max_eq : (I64.max : Int) = 9223372036854775807 := by simp [I64.max, I64.numBits]

/-- The decoder of `NumberOrString` meets `NumberOrStringDecodes`, for a stored string that
fits in a slice. -/
theorem decodeNumberOrString_numberOrStringDecodes (v : serde_json.value.Value)
    (hv : ∀ s, v = .String s → UsizeFits s) :
    decodeNumberOrString v ⦃ (r : Option model.NumberOrString) => NumberOrStringDecodes v r ⦄ := by
  cases v with
  | Number n =>
    cases n with
    | posInt u =>
      simp only [decodeNumberOrString, NumberOrStringDecodes, i64_max_eq]
      by_cases hu : u.val ≤ 9223372036854775807
      · have hu' : ((u.val : Nat) : Int) ≤ 9223372036854775807 := by exact_mod_cast hu
        simp only [hu, hu', ↓reduceIte, WP.spec_ok]
        refine ⟨⟨u.bv⟩, ?_, rfl⟩
        have hb : u.bv.toNat ≤ 9223372036854775807 := hu
        show u.bv.toInt = (u.bv.toNat : Int)
        have : 2 * u.bv.toNat < 2 ^ 64 := by omega
        rw [BitVec.toInt_eq_toNat_cond]; simp only [this, ↓reduceIte]
      · have hu' : ¬ ((u.val : Nat) : Int) ≤ 9223372036854775807 := by exact_mod_cast hu
        simp only [hu, hu', ↓reduceIte, WP.spec_ok]
    | negInt i => simp only [decodeNumberOrString, NumberOrStringDecodes, WP.spec_ok]
    | float f => simp only [decodeNumberOrString, NumberOrStringDecodes, WP.spec_ok]
  | String s =>
    obtain ⟨t, ht, htv⟩ :=
      Proofs.External.WP.exists_ok_of_spec (alloc.string.String.as_str_spec s (hv s rfl))
    simp only [decodeNumberOrString, NumberOrStringDecodes, ht, bind_ok, WP.spec_ok]
    exact ⟨t, htv, rfl⟩
  | _ => simp only [decodeNumberOrString, NumberOrStringDecodes, WP.spec_ok]

/-- The decoder of `ProtocolVersion` meets `ProtocolVersionDecodes`. -/
theorem decode_protocol_version_protocolVersionDecodes (v : serde_json.value.Value) :
    model.meta.prim.decode_protocol_version v ⦃ (r : Option model.ProtocolVersion) =>
      ProtocolVersionDecodes v r ⦄ := by
  cases v with
  | String s =>
    unfold ProtocolVersionDecodes
    by_cases hs : s ∈ knownVersions
    · simp only [hs, ↓reduceIte]
      simp only [knownVersions, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
        simp only [model.meta.prim.decode_protocol_version, String.reduceEq, ↓reduceIte,
          WP.spec_ok] <;>
        exact ⟨_, toStr_val _ _, rfl⟩
    · rw [model.meta.prim.decode_protocol_version_string_eq s hs, WP.spec_ok]
      simp only [hs, ↓reduceIte]
  | _ => simp only [model.meta.prim.decode_protocol_version, ProtocolVersionDecodes, WP.spec_ok]

/-- `logLevelOfName` is the trusted model `loggingLevelOfName`. -/
theorem logLevelOfName_eq_loggingLevelOfName (s : String) :
    logLevelOfName s = loggingLevelOfName s := by
  unfold logLevelOfName loggingLevelOfName
  simp only [List.find?_cons, List.find?_nil, logLevelName]
  by_cases h1 : s = "debug"; · subst h1; simp
  by_cases h2 : s = "info"; · subst h2; simp
  by_cases h3 : s = "notice"; · subst h3; simp
  by_cases h4 : s = "warning"; · subst h4; simp
  by_cases h5 : s = "error"; · subst h5; simp
  by_cases h6 : s = "critical"; · subst h6; simp
  by_cases h7 : s = "alert"; · subst h7; simp
  by_cases h8 : s = "emergency"; · subst h8; simp
  simp only [beq_eq_false_iff_ne.2 (Ne.symm h1), beq_eq_false_iff_ne.2 (Ne.symm h2),
    beq_eq_false_iff_ne.2 (Ne.symm h3), beq_eq_false_iff_ne.2 (Ne.symm h4),
    beq_eq_false_iff_ne.2 (Ne.symm h5), beq_eq_false_iff_ne.2 (Ne.symm h6),
    beq_eq_false_iff_ne.2 (Ne.symm h7), beq_eq_false_iff_ne.2 (Ne.symm h8), h1, h2, h3, h4, h5, h6,
    h7, h8, ↓reduceIte]

/-- The decoder of `LoggingLevel` is `logLevelOfValue`. -/
theorem decode_logging_level_eq (v : serde_json.value.Value) :
    model.meta.prim.decode_logging_level v = ok (logLevelOfValue v) := by
  cases v with
  | String s =>
    simp only [model.meta.prim.decode_logging_level, logLevelOfValue,
      logLevelOfName_eq_loggingLevelOfName]
  | Object m =>
    simp only [model.meta.prim.decode_logging_level, logLevelOfValue,
      logLevelOfName_eq_loggingLevelOfName]
    split <;> simp_all
  | _ => rfl

/-- `ProtocolVersion::as_str` returns `versionBytes`, for an owned text that fits. -/
theorem exists_as_str_eq_ok (pv : model.ProtocolVersion) (h : VersionFits pv) :
    ∃ s, model.ProtocolVersion.as_str pv = ok s ∧ s.val = versionBytes pv := by
  cases pv with
  | Borrowed b => exact ⟨b, rfl, rfl⟩
  | Owned o =>
    obtain ⟨s, hs, hsv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreBorrowBorrowStr.borrow_spec o (h o rfl))
    exact ⟨s, hs, hsv⟩

/-- `set_protocol_version` inserts the JSON string of the version's text. -/
theorem exists_set_protocol_version_eq_ok (self : JsonObject) (pv : model.ProtocolVersion)
    (hu : ∀ b, pv = .Borrowed b → IsUtf8 b.val) (hf : VersionFits pv) :
    ∃ t : String, utf8Bytes t = versionBytes pv ∧
      model.meta.RequestMetaObject.set_protocol_version self pv =
        ok { entries := (mapInsert protocolVersionKey (.String t) self.entries).2 } := by
  obtain ⟨s, hs, hsv⟩ := exists_as_str_eq_ok pv hf
  obtain ⟨t, ht⟩ : ∃ t, s.val = utf8 t := by
    cases pv with
    | Borrowed b => obtain ⟨t, ht⟩ := hu b rfl; exact ⟨t, hsv.trans ht⟩
    | Owned o => exact ⟨o, hsv⟩
  refine ⟨t, ht.symm.trans hsv, ?_⟩
  simp only [model.meta.RequestMetaObject.set_protocol_version,
    to_owned_eq_of_val_eq META_KEY_PROTOCOL_VERSION_val, hs, to_owned_eq_of_val_eq ht,
    model.meta.prim.string_value, serde_json.map.MapStringValue.insert, bind_ok]
  rfl

/-- `1 < usize::MAX`. -/
theorem one_lt_usize_max : 1 < Usize.max := by
  simp only [Usize.max, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- `RequestMetaObject::new` is the empty map. -/
theorem requestMetaObject_new_eq : model.meta.RequestMetaObject.new = ok ⟨[]⟩ := by
  simp only [model.meta.RequestMetaObject.new,
    model.meta.RequestMetaObject.Insts.CoreDefaultDefault.default,
    model.meta.MetaObject.Insts.CoreDefaultDefault.default,
    serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default, bind_ok]
/-- `NotificationMetaObject::new` is the empty map. -/
theorem notificationMetaObject_new_eq : model.meta.NotificationMetaObject.new = ok ⟨[]⟩ := by
  simp only [model.meta.NotificationMetaObject.new,
    model.meta.NotificationMetaObject.Insts.CoreDefaultDefault.default,
    model.meta.MetaObject.Insts.CoreDefaultDefault.default,
    serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default, bind_ok]
/-- `MetaObject::new` is the empty map. -/
theorem metaObject_new_eq : model.meta.MetaObject.new = ok ⟨[]⟩ := by
  simp only [model.meta.MetaObject.new, serde_json.map.MapStringValue.new, bind_ok]

/-- `Vec::new` is empty. -/
theorem vec_new_val : (alloc.vec.Vec.new Str).val = [] := Proofs.External.WP.vec_new_val Str

/-- The keys of the empty map fit. -/
theorem keysFit_nil : KeysFit (⟨[]⟩ : JsonObject) := fun _ h => by cases h

/-- `decode_value` of the key just inserted applies the decoder to the inserted value. -/
theorem decode_value_mapInsert {T T1 : Type}
    (inst : core.ops.function.FnOnce T1 serde_json.value.Value (Option T)) (self : JsonObject)
    (key : Str) (k : String) (hk : key.val = utf8 k) (h : KeysFit self)
    (v : serde_json.value.Value) (d : T1) :
    model.meta.MetaObject.decode_value inst ⟨(mapInsert k v self.entries).2⟩ key d =
      inst.call_once d v := by
  rw [decode_value_eq_and_then inst _ key k hk
      (keysFit_mapInsert self k v (usizeFits_of_val_eq hk) h),
    mapLookup_mapInsert]
  simp only [↓reduceIte]
  rfl

/-- `get_str` of a key just set to a string returns its bytes. -/
theorem get_str_mapInsert_string (self : JsonObject) (field : Str) (k : String)
    (hk : field.val = utf8 k)
    (s : String) (h_keys : KeysFit self) (h_s : UsizeFits s) :
    model.meta.MetaObject.get_str ⟨(mapInsert k (.String s) self.entries).2⟩ field
      ⦃ (result : Option Str) => result.map (·.val) = some (utf8Bytes s) ⦄ := by
  have h := get_str_eq_stringAt ⟨(mapInsert k (.String s) self.entries).2⟩ field k hk
    (keysFit_mapInsert self k _ (usizeFits_of_val_eq hk) h_keys) (by
      intro s' hs'
      rw [mapLookup_mapInsert] at hs'
      simp only [↓reduceIte, Option.some.injEq, serde_json.value.Value.String.injEq] at hs'
      exact hs' ▸ h_s)
  have hl : stringAt ⟨(mapInsert k (.String s) self.entries).2⟩ k = some s := by
    simp only [stringAt, mapLookup_mapInsert, ↓reduceIte, Option.bind_some, stringOfValue]
  rw [hl] at h
  exact h

/-- Decoding an encoded `NumberOrString` gives it back. -/
theorem decodeNumberOrString_eq_of_encodeNumberOrString_eq (t : model.NumberOrString)
    (h : ∀ s, t = .String s → IsUtf8 s.data.val) (v : serde_json.value.Value)
    (hv : encodeNumberOrString t = ok v) : decodeNumberOrString v = ok (some t) := by
  cases t with
  | Number i =>
    have := decodeNumberOrString_encodeNumberOrString_number i
    rw [hv, bind_ok] at this; exact this
  | String s =>
    obtain ⟨u, hu⟩ := h s rfl
    have := decodeNumberOrString_encodeNumberOrString_string s u hu
    rw [hv, bind_ok] at this; exact this

/-- The trusted `loggingLevelName` is `logLevelName`. -/
theorem loggingLevelName_eq_logLevelName (l : model.LoggingLevel) :
    loggingLevelName l = logLevelName l := by
  cases l <;> rfl

/-- A borrowed protocol version fits. -/
theorem versionFits_borrowed (b : Str) : VersionFits (.Borrowed b) := fun _ h => by cases h

/-- A value decodes to `none` as a `ProtocolVersion` iff it is not a JSON string. -/
theorem isNone_eq_of_protocolVersionDecodes (v : serde_json.value.Value)
    (r : Option model.ProtocolVersion) (h : ProtocolVersionDecodes v r) :
    r.isNone = (stringOfValue v).isNone := by
  cases v with
  | String s =>
    unfold ProtocolVersionDecodes at h
    by_cases hs : s ∈ knownVersions
    · simp only [hs, ↓reduceIte] at h
      obtain ⟨b, -, rfl⟩ := h; rfl
    · simp only [hs, ↓reduceIte] at h
      subst h; rfl
  | _ => unfold ProtocolVersionDecodes at h; subst h; rfl

/-- `protocol_version` is `None` iff no JSON string is stored under the version key. -/
theorem exists_protocol_version_eq_ok_isNone (self : JsonObject) (h : KeysFit self) :
    ∃ o, model.meta.RequestMetaObject.protocol_version self = ok o ∧
      o.isNone = (stringAt self protocolVersionKey).isNone := by
  unfold model.meta.RequestMetaObject.protocol_version
  rw [decode_value_eq_and_then _ self _ protocolVersionKey META_KEY_PROTOCOL_VERSION_val h]
  unfold stringAt
  cases mapLookup self protocolVersionKey with
  | none => exact ⟨none, rfl, rfl⟩
  | some v =>
    obtain ⟨r, hr, hp⟩ := Proofs.External.WP.exists_ok_of_spec
      (decode_protocol_version_protocolVersionDecodes v)
    exact ⟨r, hr, isNone_eq_of_protocolVersionDecodes v r hp⟩

/-- `client_capabilities` decodes the stored value with the opaque decoder. -/
theorem client_capabilities_eq (self : JsonObject) (h : KeysFit self) :
    model.meta.RequestMetaObject.client_capabilities self =
      ok ((mapLookup self clientCapabilitiesKey).bind decodeClientCapabilities) := by
  unfold model.meta.RequestMetaObject.client_capabilities
  rw [decode_value_eq_and_then _ self _ clientCapabilitiesKey META_KEY_CLIENT_CAPABILITIES_val h]
  cases mapLookup self clientCapabilitiesKey <;> rfl

/-- The map that `with_client_context` builds: the capabilities, info and version entries,
in key order. -/
def clientContextMap (t : String) (a b : serde_json.value.Value) : JsonObject :=
  ⟨[(clientCapabilitiesKey, a), (clientInfoKey, b), (protocolVersionKey, .String t)]⟩

/-- `with_client_context` returns `clientContextMap`. -/
theorem exists_with_client_context_eq_ok (pv : model.ProtocolVersion) (ci : model.Implementation)
    (cc : model.capabilities.ClientCapabilities)
    (hu : ∀ b, pv = .Borrowed b → IsUtf8 b.val) (hf : VersionFits pv) :
    ∃ t : String, utf8Bytes t = versionBytes pv ∧
      model.meta.RequestMetaObject.with_client_context pv ci cc =
        ok (clientContextMap t (encodeClientCapabilities cc) (encodeImplementation ci)) := by
  obtain ⟨t, ht, hset⟩ := exists_set_protocol_version_eq_ok ⟨[]⟩ pv hu hf
  simp only [model.meta.RequestMetaObject.with_client_context, requestMetaObject_new_eq, hset,
    model.meta.RequestMetaObject.set_client_info,
    model.meta.RequestMetaObject.set_client_capabilities,
    model.meta.prim.encode_implementation, model.meta.prim.encode_client_capabilities,
    insert_serialized_eq _ _ clientInfoKey META_KEY_CLIENT_INFO_val,
    insert_serialized_eq _ _ clientCapabilitiesKey META_KEY_CLIENT_CAPABILITIES_val, bind_ok]
  refine ⟨t, ht, ?_⟩
  have h1 : (protocolVersionKey = clientInfoKey) = False := by
    simp [protocolVersionKey, clientInfoKey]
  have h2 : bytesLt (utf8 clientInfoKey) (utf8 protocolVersionKey) = true := by decide +kernel
  have h3 : (clientInfoKey = clientCapabilitiesKey) = False := by
    simp [clientCapabilitiesKey, clientInfoKey]
  have h4 : bytesLt (utf8 clientCapabilitiesKey) (utf8 clientInfoKey) = true := by decide +kernel
  simp only [mapInsert, h1, h2, h3, h4, ↓reduceIte, clientContextMap]

/-- The keys of `clientContextMap` fit. -/
theorem keysFit_clientContextMap (t : String) (a b : serde_json.value.Value) :
    KeysFit (clientContextMap t a b) := by
  intro e he
  simp only [clientContextMap, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact usizeFits_of_val_eq META_KEY_CLIENT_CAPABILITIES_val
  · exact usizeFits_of_val_eq META_KEY_CLIENT_INFO_val
  · exact usizeFits_of_val_eq META_KEY_PROTOCOL_VERSION_val

/-- The info entry of `clientContextMap`. -/
theorem mapLookup_clientContextMap_clientInfoKey (t : String) (a b : serde_json.value.Value) :
    mapLookup (clientContextMap t a b) clientInfoKey = some b := by
  have h : (clientCapabilitiesKey == clientInfoKey) = false := by decide +kernel
  simp [mapLookup, clientContextMap, h]

/-- The capabilities entry of `clientContextMap`. -/
theorem mapLookup_clientContextMap_clientCapabilitiesKey (t : String)
    (a b : serde_json.value.Value) :
    mapLookup (clientContextMap t a b) clientCapabilitiesKey = some a := by
  simp [mapLookup, clientContextMap]

/-- The version entry of `clientContextMap`. -/
theorem mapLookup_clientContextMap_protocolVersionKey (t : String) (a b : serde_json.value.Value) :
    mapLookup (clientContextMap t a b) protocolVersionKey = some (.String t) := by
  have h1 : (clientCapabilitiesKey == protocolVersionKey) = false := by decide +kernel
  have h2 : (clientInfoKey == protocolVersionKey) = false := by decide +kernel
  simp [mapLookup, clientContextMap, h1, h2]

/-- The version text stored in `clientContextMap`. -/
theorem stringAt_clientContextMap_protocolVersionKey (t : String) (a b : serde_json.value.Value) :
    stringAt (clientContextMap t a b) protocolVersionKey = some t := by
  have h1 : (clientCapabilitiesKey == protocolVersionKey) = false := by decide +kernel
  have h2 : (clientInfoKey == protocolVersionKey) = false := by decide +kernel
  simp [stringAt, mapLookup, clientContextMap, h1, h2, stringOfValue]

end Proofs.Model.Meta
