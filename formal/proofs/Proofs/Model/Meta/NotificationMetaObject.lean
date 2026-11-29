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
# Spec theorems for `NotificationMetaObject` (Y24–Y27)

`new` (Y24), `subscription_id` (Y25: the `NumberOrString` decoding of the stored value),
`set_subscription_id` (Y26) and `extend` (Y27), then the compositions Y26+Y25 and Y24+Y25 (the
doc test). Statements as signed off on 2026-11-29 (decision YS1); restated in
`formal/specs/Specs/Model/Meta.lean`. Proved by unfolding, with the lemmas of
`Proofs.Model.Meta.Common`.

Source: "crates/rmcp/src/model/meta.rs", lines 614–653 at upstream `7caec76`; in the patched copy
(translation patch 09) the translated items span lines 627–675 (the `Source:` lines of
`Rmcp/Funs.lean`). The per-function lines in the theorem docstrings are upstream lines.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits KeysSorted mapLookup)
open Defs.Meta
open Proofs.Model.Meta

namespace rmcp.model.meta.NotificationMetaObject

/-! ## Y24–Y27: `NotificationMetaObject` (upstream lines 614–653) -/

/-- **Spec theorem for `rmcp::model::meta::NotificationMetaObject::new`** (Y24, top-level)

The empty map (`Self::default()`, upstream lines 618–620; the derived `Default`, line 609).
Never fails. No premise. -/
@[step]
theorem new_spec :
    rmcp.model.meta.NotificationMetaObject.new ⦃ (result : NotificationMetaObject) =>
      result.entries = [] ⦄ := by
  rw [notificationMetaObject_new_eq, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::meta::NotificationMetaObject::subscription_id`** (Y25,
top-level)

As Y12 for `"io.modelcontextprotocol/subscriptionId"` (`RequestId` is `NumberOrString`,
`model.rs` line 422) (`self.0.decode_value(Self::META_KEY_SUBSCRIPTION_ID)`, upstream lines
639–641; `decode_value`, lines 319–324; `model.rs` lines 361–389; S5). Premises (K), (V). -/
@[step]
theorem subscription_id_spec (self : NotificationMetaObject) (h_keys : KeysFit self)
    (h_value : StringAtFits self subscriptionIdKey) :
    rmcp.model.meta.NotificationMetaObject.subscription_id self ⦃
      (result : Option model.NumberOrString) =>
      match mapLookup self subscriptionIdKey with
      | none => result = none
      | some v => NumberOrStringDecodes v result ⦄ := by
  unfold rmcp.model.meta.NotificationMetaObject.subscription_id
  rw [decode_value_eq_and_then _ self _ subscriptionIdKey META_KEY_SUBSCRIPTION_ID_val
    h_keys]
  cases hl : mapLookup self subscriptionIdKey with
  | none => exact (WP.spec_ok _).2 rfl
  | some v =>
    exact decodeNumberOrString_numberOrStringDecodes v
      (fun s hs => h_value s (hl.trans (congrArg some hs)))

/-- **Spec theorem for `rmcp::model::meta::NotificationMetaObject::set_subscription_id`** (Y26,
top-level)

As Y13 for `"io.modelcontextprotocol/subscriptionId"`
(`self.0.insert_serialized(Self::META_KEY_SUBSCRIPTION_ID, subscription_id)`, upstream lines
644–647; `insert_serialized`, lines 326–333; `model.rs` lines 349–359). Premise (U). -/
@[step]
theorem set_subscription_id_spec (self : NotificationMetaObject)
    (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    rmcp.model.meta.NotificationMetaObject.set_subscription_id self subscription_id ⦃
      (result : NotificationMetaObject) =>
      ∃ v, NumberOrStringEncodes subscription_id v ∧
        Inserted self subscriptionIdKey v result ⦄ := by
  obtain ⟨v, hv, hvenc⟩ := exists_encodeNumberOrString_eq_ok subscription_id h_id
  simp only [rmcp.model.meta.NotificationMetaObject.set_subscription_id,
    model.meta.prim.encode_request_id, hv,
    insert_serialized_eq _ _ subscriptionIdKey META_KEY_SUBSCRIPTION_ID_val,
    bind_ok, WP.spec_ok]
  exact ⟨v, hvenc, inserted_mapInsert _ _ _⟩

/-- **Spec theorem for `rmcp::model::meta::NotificationMetaObject::extend`** (Y27, top-level)

As Y08 (`self.0.extend(other.0)`, upstream lines 650–652). No premise. -/
@[step]
theorem extend_spec (self other : NotificationMetaObject) :
    rmcp.model.meta.NotificationMetaObject.extend self other ⦃
      (result : NotificationMetaObject) =>
      Extended self other result ⦄ := by
  simp only [rmcp.model.meta.NotificationMetaObject.extend, extend_eq, bind_ok,
    WP.spec_ok]
  exact extended_foldl_mapInsert self other

/-- **Y26 + Y25**: `set_subscription_id(id)` then `subscription_id()` gives `Some(id)` (upstream
lines 639–647; the doc test, lines 632–637). Premises (K) for `self`, (U). -/
theorem subscription_id_set_subscription_id (self : NotificationMetaObject)
    (subscription_id : model.NumberOrString) (h_keys : KeysFit self)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← rmcp.model.meta.NotificationMetaObject.set_subscription_id self subscription_id
      rmcp.model.meta.NotificationMetaObject.subscription_id m) ⦃
      (result : Option model.NumberOrString) =>
      result = some subscription_id ⦄ := by
  obtain ⟨v, hv, -⟩ := exists_encodeNumberOrString_eq_ok subscription_id h_id
  simp only [rmcp.model.meta.NotificationMetaObject.set_subscription_id,
    model.meta.prim.encode_request_id, hv,
    insert_serialized_eq _ _ subscriptionIdKey META_KEY_SUBSCRIPTION_ID_val,
    bind_ok]
  unfold rmcp.model.meta.NotificationMetaObject.subscription_id
  rw [decode_value_mapInsert _ self _ subscriptionIdKey
    META_KEY_SUBSCRIPTION_ID_val h_keys]
  show ExtModel.decodeNumberOrString v ⦃ _ ⦄
  rw [decodeNumberOrString_eq_of_encodeNumberOrString_eq subscription_id h_id v hv, WP.spec_ok]

/-- **Y24 + Y25, doc test**: `NotificationMetaObject::new()` then `subscription_id()` is `None`
(upstream doc test, lines 632–637; lines 618–620, 639–641). No premise. -/
theorem subscription_id_new :
    (do
      let m ← rmcp.model.meta.NotificationMetaObject.new
      rmcp.model.meta.NotificationMetaObject.subscription_id m) ⦃
      (result : Option model.NumberOrString) =>
      result = none ⦄ := by
  rw [notificationMetaObject_new_eq, bind_ok]
  unfold rmcp.model.meta.NotificationMetaObject.subscription_id
  rw [decode_value_eq_and_then _ ⟨[]⟩ _ subscriptionIdKey META_KEY_SUBSCRIPTION_ID_val
    keysFit_nil]
  exact (WP.spec_ok _).2 rfl

end rmcp.model.meta.NotificationMetaObject
