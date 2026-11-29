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
public import Proofs.Model.Meta.Common

@[expose] public section

/-!
# Spec theorems for `MetaObject` (Y01–Y08)

`MetaObject::new` (Y01) builds the empty map; the getters `get_traceparent`, `get_tracestate`,
`get_baggage` (Y02, Y04, Y06) read the JSON string stored under their key through `get_str`; the
setters (Y03, Y05, Y07) insert `Value::String(value.into())` through `set_str`; `extend` (Y08)
inserts the entries of `other` in turn (`prim::extend_map`). Then the three set-then-get
compositions. Statements as signed off on 2026-11-29 (decision YS1); restated in
`formal/specs/Specs/Model/Meta.lean` (Y01–Y07 and the compositions) and
`formal/proofs/Proofs/Internal/Model/Meta.lean` (Y08). Proved by unfolding, with the lemmas of
`Proofs.Model.Meta.Common`.

Source: "crates/rmcp/src/model/meta.rs", lines 249–334 at upstream `7caec76`; in the patched copy
(translation patch 09) the translated items span lines 244–328 (the `Source:` lines of
`Rmcp/Funs.lean`). The per-function lines in the theorem docstrings are upstream lines.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits KeysSorted mapLookup)
open Defs.Meta
open Proofs.Model.Meta

namespace rmcp.model.meta.MetaObject

/-! ## Y01–Y08: `MetaObject` (upstream lines 249–334) -/

/-- **Spec theorem for `rmcp::model::meta::MetaObject::new`** (Y01, top-level)

The empty map (`Self(JsonObject::new())`, upstream lines 258–260; `Map::new`, `serde_json`
`map.rs`). Never fails. No premise. -/
@[step]
theorem new_spec :
    rmcp.model.meta.MetaObject.new ⦃ (result : MetaObject) =>
      result.entries = [] ⦄ := by
  rw [metaObject_new_eq, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::meta::MetaObject::get_traceparent`** (Y02, top-level)

The bytes of the JSON string stored under `"traceparent"`; `None` if the key is absent or its
value is not a JSON string (`self.get_str(Self::TRACEPARENT_FIELD)`, upstream lines 274–276;
`get_str`, lines 263–265: `self.0.get(field).and_then(Value::as_str)`). Premises (K) and (V) (the
model of `Map::get` borrows the keys, `Value::as_str` the stored string). -/
@[step]
theorem get_traceparent_spec (self : MetaObject) (h_keys : KeysFit self)
    (h_value : StringAtFits self traceparentKey) :
    rmcp.model.meta.MetaObject.get_traceparent self ⦃ (result : Option Str) =>
      result.map (·.val) = (stringAt self traceparentKey).map utf8Bytes ⦄ := by
  exact get_str_eq_stringAt self _ traceparentKey TRACEPARENT_FIELD_val h_keys
    h_value

/-- **Spec theorem for `rmcp::model::meta::MetaObject::set_traceparent`** (Y03, top-level)

`"traceparent"` set to the JSON string `s = value.into()`, every other key unchanged, sorted if
`self` was (`self.set_str(Self::TRACEPARENT_FIELD, value)`, upstream lines 290–292; `set_str`,
lines 268–271: `self.0.insert(field.to_string(), Value::String(value.into()))`). Premise: the
caller's conversion returns `s` (caller code). -/
@[step]
theorem set_traceparent_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : MetaObject) (value : T0) (s : String)
    (h_value_into : coreconvertIntoT0StringInst.into value = ok s) :
    rmcp.model.meta.MetaObject.set_traceparent coreconvertIntoT0StringInst self value ⦃
      (result : MetaObject) =>
      Inserted self traceparentKey (.String s) result ⦄ := by
  rw [rmcp.model.meta.MetaObject.set_traceparent, set_str_eq _ self _ traceparentKey
    TRACEPARENT_FIELD_val value s h_value_into, WP.spec_ok]
  exact inserted_mapInsert self _ _

/-- **Spec theorem for `rmcp::model::meta::MetaObject::get_tracestate`** (Y04, top-level)

As Y02 for `"tracestate"` (upstream lines 295–297; `get_str`, lines 263–265). Premises (K),
(V). -/
@[step]
theorem get_tracestate_spec (self : MetaObject) (h_keys : KeysFit self)
    (h_value : StringAtFits self tracestateKey) :
    rmcp.model.meta.MetaObject.get_tracestate self ⦃ (result : Option Str) =>
      result.map (·.val) = (stringAt self tracestateKey).map utf8Bytes ⦄ := by
  exact get_str_eq_stringAt self _ tracestateKey TRACESTATE_FIELD_val h_keys
    h_value

/-- **Spec theorem for `rmcp::model::meta::MetaObject::set_tracestate`** (Y05, top-level)

As Y03 for `"tracestate"` (upstream lines 300–302; `set_str`, lines 268–271). Premise: caller
code. -/
@[step]
theorem set_tracestate_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : MetaObject) (value : T0) (s : String)
    (h_value_into : coreconvertIntoT0StringInst.into value = ok s) :
    rmcp.model.meta.MetaObject.set_tracestate coreconvertIntoT0StringInst self value ⦃
      (result : MetaObject) =>
      Inserted self tracestateKey (.String s) result ⦄ := by
  rw [rmcp.model.meta.MetaObject.set_tracestate, set_str_eq _ self _ tracestateKey
    TRACESTATE_FIELD_val value s h_value_into, WP.spec_ok]
  exact inserted_mapInsert self _ _

/-- **Spec theorem for `rmcp::model::meta::MetaObject::get_baggage`** (Y06, top-level)

As Y02 for `"baggage"` (upstream lines 305–307; `get_str`, lines 263–265). Premises (K), (V). -/
@[step]
theorem get_baggage_spec (self : MetaObject) (h_keys : KeysFit self)
    (h_value : StringAtFits self baggageKey) :
    rmcp.model.meta.MetaObject.get_baggage self ⦃ (result : Option Str) =>
      result.map (·.val) = (stringAt self baggageKey).map utf8Bytes ⦄ := by
  exact get_str_eq_stringAt self _ baggageKey BAGGAGE_FIELD_val h_keys h_value

/-- **Spec theorem for `rmcp::model::meta::MetaObject::set_baggage`** (Y07, top-level)

As Y03 for `"baggage"` (upstream lines 310–312; `set_str`, lines 268–271). Premise: caller
code. -/
@[step]
theorem set_baggage_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : MetaObject) (value : T0) (s : String)
    (h_value_into : coreconvertIntoT0StringInst.into value = ok s) :
    rmcp.model.meta.MetaObject.set_baggage coreconvertIntoT0StringInst self value ⦃
      (result : MetaObject) =>
      Inserted self baggageKey (.String s) result ⦄ := by
  rw [rmcp.model.meta.MetaObject.set_baggage, set_str_eq _ self _ baggageKey
    BAGGAGE_FIELD_val value s h_value_into, WP.spec_ok]
  exact inserted_mapInsert self _ _

/-- **Spec theorem for `rmcp::model::meta::MetaObject::extend`** (Y08, intermediate: called by
Y23, Y27)

Every entry of `other` inserted, a key of `other` overwriting the value in `self`
(`self.0.extend(other.0)`, upstream lines 315–317; `Map::extend`, `serde_json` `map.rs` lines
568–575, i.e. `BTreeMap::extend`: each pair of `other` in ascending key order inserted with
`BTreeMap::insert`): if the keys of `other` are distinct, each lookup gives the value in `other`
if the key is there, else the value in `self`; the result is sorted if `self` was (`Extended`).
Never fails. No premise. -/
@[step]
theorem extend_spec (self other : MetaObject) :
    rmcp.model.meta.MetaObject.extend self other ⦃ (result : MetaObject) =>
      Extended self other result ⦄ := by
  rw [extend_eq, WP.spec_ok]
  exact extended_foldl_mapInsert self other

/-! ## Compositions of top-level `MetaObject` functions -/

/-- **Y03 + Y02**: after `set_traceparent(value)`, `get_traceparent` returns the bytes of
`value.into()` (upstream lines 274–276, 290–292; the doc test, lines 281–288). Premises:
caller code, (K) for `self`, and the stored string fits ((V) for the new map). -/
theorem get_traceparent_set_traceparent {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : MetaObject) (value : T0)
    (s : String) (h_value_into : coreconvertIntoT0StringInst.into value = ok s)
    (h_keys : KeysFit self) (h_s : UsizeFits s) :
    (do
      let m ← rmcp.model.meta.MetaObject.set_traceparent coreconvertIntoT0StringInst self value
      rmcp.model.meta.MetaObject.get_traceparent m) ⦃ (result : Option Str) =>
      result.map (·.val) = some (utf8Bytes s) ⦄ := by
  rw [rmcp.model.meta.MetaObject.set_traceparent, set_str_eq _ self _ traceparentKey
    TRACEPARENT_FIELD_val value s h_value_into, bind_ok]
  exact get_str_mapInsert_string self _ _ TRACEPARENT_FIELD_val s h_keys h_s

/-- **Y05 + Y04**: after `set_tracestate(value)`, `get_tracestate` returns the bytes of
`value.into()` (upstream lines 295–302). Premises as for Y03 + Y02. -/
theorem get_tracestate_set_tracestate {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : MetaObject) (value : T0)
    (s : String) (h_value_into : coreconvertIntoT0StringInst.into value = ok s)
    (h_keys : KeysFit self) (h_s : UsizeFits s) :
    (do
      let m ← rmcp.model.meta.MetaObject.set_tracestate coreconvertIntoT0StringInst self value
      rmcp.model.meta.MetaObject.get_tracestate m) ⦃ (result : Option Str) =>
      result.map (·.val) = some (utf8Bytes s) ⦄ := by
  rw [rmcp.model.meta.MetaObject.set_tracestate, set_str_eq _ self _ tracestateKey
    TRACESTATE_FIELD_val value s h_value_into, bind_ok]
  exact get_str_mapInsert_string self _ _ TRACESTATE_FIELD_val s h_keys h_s

/-- **Y07 + Y06**: after `set_baggage(value)`, `get_baggage` returns the bytes of `value.into()`
(upstream lines 305–312). Premises as for Y03 + Y02. -/
theorem get_baggage_set_baggage {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : MetaObject) (value : T0)
    (s : String) (h_value_into : coreconvertIntoT0StringInst.into value = ok s)
    (h_keys : KeysFit self) (h_s : UsizeFits s) :
    (do
      let m ← rmcp.model.meta.MetaObject.set_baggage coreconvertIntoT0StringInst self value
      rmcp.model.meta.MetaObject.get_baggage m) ⦃ (result : Option Str) =>
      result.map (·.val) = some (utf8Bytes s) ⦄ := by
  rw [rmcp.model.meta.MetaObject.set_baggage, set_str_eq _ self _ baggageKey
    BAGGAGE_FIELD_val value s h_value_into, bind_ok]
  exact get_str_mapInsert_string self _ _ BAGGAGE_FIELD_val s h_keys h_s

end rmcp.model.meta.MetaObject
