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
# Spec theorems for `RequestMetaObject` (Y09–Y23)

The constructors `new`, `with_progress_token`, `with_client_context` (Y09–Y11), the reserved-key
getters and setters (Y12–Y21: progress token, protocol version, client info, client capabilities,
log level), `missing_required_keys` (Y22) and `extend` (Y23), then the compositions. Statements as
signed off on 2026-11-29 (decision YS1); restated in `formal/specs/Specs/Model/Meta.lean`
(top-level) and `formal/proofs/Proofs/Internal/Model/Meta.lean` (Y09, Y13–Y15, Y17–Y19 and the
compositions that involve them). Proved by unfolding: a getter is `decode_value` of the key
(`Proofs.Model.Meta.decode_value_eq_and_then`), a setter `insert_serialized` of the encoded value
(`Proofs.Model.Meta.insert_serialized_eq`), and `with_client_context` returns
`Proofs.Model.Meta.clientContextMap`.

Source: "crates/rmcp/src/model/meta.rs", lines 395–539 at upstream `7caec76`; in the patched copy
(translation patch 09) the translated items span lines 385–556 (the `Source:` lines of
`Rmcp/Funs.lean`). The per-function lines in the theorem docstrings are upstream lines.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits KeysSorted mapLookup)
open Defs.Meta
open Proofs.Model.Meta

namespace rmcp.model.meta.RequestMetaObject

/-! ## Y09–Y23: `RequestMetaObject` (upstream lines 395–539) -/

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::new`** (Y09, intermediate: called
by Y10, Y11)

The empty map (`Self::default()`, upstream lines 409–411; the derived `Default`, line 390, of the
`MetaObject` newtype, line 244, i.e. `Map::default()`, `serde_json` `map.rs` lines 396–401).
Never fails. No premise. -/
@[step]
theorem new_spec :
    rmcp.model.meta.RequestMetaObject.new ⦃ (result : RequestMetaObject) =>
      result.entries = [] ⦄ := by
  rw [requestMetaObject_new_eq, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::with_progress_token`** (Y10,
top-level)

The map with the one entry `"progressToken"` ↦ the JSON value of `token` (an integer for
`Number(n)`, the JSON string of the bytes for `String(s)`; `NumberOrStringEncodes`)
(`Self::new()` then `set_progress_token(token)`, upstream lines 414–418; lines 409–411, 444–446;
`insert_serialized`, lines 326–333: `serde_json::to_value(value).expect(..)` then
`insert(key.to_string(), value)`; `Serialize for NumberOrString`, `model.rs` lines 349–359; the
`ProgressToken` newtype is `#[serde(transparent)]`, `model.rs` lines 428–432). The `expect` never
panics. Premise (U): the bytes of a string token are UTF-8. -/
@[step]
theorem with_progress_token_spec (token : model.ProgressToken)
    (h_token : ∀ s, token = .String s → ExtModel.IsUtf8 s.data.val) :
    rmcp.model.meta.RequestMetaObject.with_progress_token token ⦃
      (result : RequestMetaObject) =>
      ∃ v, NumberOrStringEncodes token v ∧ result.entries = [(progressTokenKey, v)] ⦄ := by
  obtain ⟨v, hv, hvenc⟩ := exists_encodeNumberOrString_eq_ok token h_token
  simp only [rmcp.model.meta.RequestMetaObject.with_progress_token, requestMetaObject_new_eq,
    rmcp.model.meta.RequestMetaObject.set_progress_token, model.meta.prim.encode_progress_token, hv,
    insert_serialized_eq _ _ progressTokenKey PROGRESS_TOKEN_FIELD_val,
    bind_ok, WP.spec_ok]
  exact ⟨v, hvenc, rfl⟩

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::with_client_context`** (Y11,
top-level)

Exactly the three entries, in key order: `"io.modelcontextprotocol/clientCapabilities"` ↦
`encodeClientCapabilities client_capabilities`, `"io.modelcontextprotocol/clientInfo"` ↦
`encodeImplementation client_info` (both opaque outcomes, unopened), and
`"io.modelcontextprotocol/protocolVersion"` ↦ the JSON string `t` whose bytes are
`protocol_version.as_str()` (`Self::new()`, then `set_protocol_version`, `set_client_info`,
`set_client_capabilities`, upstream lines 421–431; lines 454–459, 467–470, 478–481;
`insert_serialized`, lines 326–333; `Display for ProtocolVersion`, `model.rs` lines 162–166, writes
`as_str()`, `model.rs` lines 213–215). Premises (U) for a borrowed version and (P) for an owned one.
-/
@[step]
theorem with_client_context_spec (protocol_version : model.ProtocolVersion)
    (client_info : model.Implementation)
    (client_capabilities : model.capabilities.ClientCapabilities)
    (h_version_utf8 : ∀ b, protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val)
    (h_version_fits : VersionFits protocol_version) :
    rmcp.model.meta.RequestMetaObject.with_client_context protocol_version client_info
      client_capabilities ⦃ (result : RequestMetaObject) =>
      ∃ t : String, utf8Bytes t = versionBytes protocol_version ∧
        result.entries =
          [(clientCapabilitiesKey, ExtModel.encodeClientCapabilities client_capabilities),
            (clientInfoKey, ExtModel.encodeImplementation client_info),
            (protocolVersionKey, .String t)] ⦄ := by
  obtain ⟨t, ht, hw⟩ := exists_with_client_context_eq_ok protocol_version client_info
    client_capabilities h_version_utf8 h_version_fits
  rw [hw, WP.spec_ok]
  exact ⟨t, ht, rfl⟩

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::get_progress_token`** (Y12,
top-level)

`None` if `"progressToken"` is absent; otherwise the decoding of the stored value as a
`NumberOrString` (`NumberOrStringDecodes`: an integer in `i64` range, a JSON string, a float only
through the opaque `f64IntegralToI64` (S5); anything else `None`)
(`self.0.decode_value(Self::PROGRESS_TOKEN_FIELD)`, upstream lines 439–441; `decode_value`, lines
319–324: `self.0.get(key).and_then(|value| T::deserialize(value).ok())`; `NumberOrString::
deserialize`, `model.rs` lines 361–389, transparent `ProgressToken`, lines 428–432). Premises
(K), (V). -/
@[step]
theorem get_progress_token_spec (self : RequestMetaObject) (h_keys : KeysFit self)
    (h_value : StringAtFits self progressTokenKey) :
    rmcp.model.meta.RequestMetaObject.get_progress_token self ⦃
      (result : Option model.ProgressToken) =>
      match mapLookup self progressTokenKey with
      | none => result = none
      | some v => NumberOrStringDecodes v result ⦄ := by
  unfold rmcp.model.meta.RequestMetaObject.get_progress_token
  rw [decode_value_eq_and_then _ self _ progressTokenKey PROGRESS_TOKEN_FIELD_val
    h_keys]
  cases hl : mapLookup self progressTokenKey with
  | none => exact (WP.spec_ok _).2 rfl
  | some v =>
    exact decodeNumberOrString_numberOrStringDecodes v
      (fun s hs => h_value s (hl.trans (congrArg some hs)))

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::set_progress_token`** (Y13,
intermediate: called by Y10)

`"progressToken"` set to the JSON value of `token` (`NumberOrStringEncodes`), every other key
unchanged, sorted if `self` was (`self.0.insert_serialized(Self::PROGRESS_TOKEN_FIELD, token)`,
upstream lines 444–446; `insert_serialized`, lines 326–333; `model.rs` lines 349–359, 428–432).
The `expect` never panics. Premise (U). -/
@[step]
theorem set_progress_token_spec (self : RequestMetaObject) (token : model.ProgressToken)
    (h_token : ∀ s, token = .String s → ExtModel.IsUtf8 s.data.val) :
    rmcp.model.meta.RequestMetaObject.set_progress_token self token ⦃
      (result : RequestMetaObject) =>
      ∃ v, NumberOrStringEncodes token v ∧ Inserted self progressTokenKey v result ⦄ := by
  obtain ⟨v, hv, hvenc⟩ := exists_encodeNumberOrString_eq_ok token h_token
  simp only [rmcp.model.meta.RequestMetaObject.set_progress_token,
    model.meta.prim.encode_progress_token, hv,
    insert_serialized_eq _ _ progressTokenKey PROGRESS_TOKEN_FIELD_val,
    bind_ok, WP.spec_ok]
  exact ⟨v, hvenc, inserted_mapInsert _ _ _⟩

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::protocol_version`** (Y14,
intermediate: called by Y22)

`None` if `"io.modelcontextprotocol/protocolVersion"` is absent; otherwise the decoding of the
stored value (`ProtocolVersionDecodes`: every JSON string decodes, `""` included, a known version
to its borrowed constant, any other to an owned copy; every other value `None`; S2)
(`self.0.decode_value(Self::META_KEY_PROTOCOL_VERSION)`, upstream lines 449–451;
`decode_value`, lines 319–324; `ProtocolVersion::deserialize`, `model.rs` lines 281–298).
Premise (K). -/
@[step]
theorem protocol_version_spec (self : RequestMetaObject) (h_keys : KeysFit self) :
    rmcp.model.meta.RequestMetaObject.protocol_version self ⦃
      (result : Option model.ProtocolVersion) =>
      match mapLookup self protocolVersionKey with
      | none => result = none
      | some v => ProtocolVersionDecodes v result ⦄ := by
  unfold rmcp.model.meta.RequestMetaObject.protocol_version
  rw [decode_value_eq_and_then _ self _ protocolVersionKey
    META_KEY_PROTOCOL_VERSION_val h_keys]
  cases hl : mapLookup self protocolVersionKey with
  | none => exact (WP.spec_ok _).2 rfl
  | some v => exact decode_protocol_version_protocolVersionDecodes v

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::set_protocol_version`** (Y15,
intermediate: called by Y11)

`"io.modelcontextprotocol/protocolVersion"` set to the JSON string `t` whose bytes are
`protocol_version.as_str()`, every other key unchanged, sorted if `self` was (upstream lines
454–459: `insert(KEY.to_string(), Value::String(protocol_version.to_string()))`; `Display for
ProtocolVersion` writes the text of `self.0`, `model.rs` lines 162–166 (`impl Display`) and
213–215 (`as_str`)). Premises (U) for a borrowed version, (P) for an owned one. -/
@[step]
theorem set_protocol_version_spec (self : RequestMetaObject)
    (protocol_version : model.ProtocolVersion)
    (h_version_utf8 : ∀ b, protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val)
    (h_version_fits : VersionFits protocol_version) :
    rmcp.model.meta.RequestMetaObject.set_protocol_version self protocol_version ⦃
      (result : RequestMetaObject) =>
      ∃ t : String, utf8Bytes t = versionBytes protocol_version ∧
        Inserted self protocolVersionKey (.String t) result ⦄ := by
  obtain ⟨t, ht, h⟩ :=
    exists_set_protocol_version_eq_ok self protocol_version h_version_utf8 h_version_fits
  rw [h, WP.spec_ok]
  exact ⟨t, ht, inserted_mapInsert _ _ _⟩

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::client_info`** (Y16, top-level)

`None` if `"io.modelcontextprotocol/clientInfo"` is absent; otherwise the opaque outcome
`ExtModel.decodeImplementation v` of the stored value `v`, unopened
(`self.0.decode_value(Self::META_KEY_CLIENT_INFO)`, upstream lines 462–464; `decode_value`, lines
319–324; the derived `Deserialize` of `Implementation`, `model.rs` line 1685; "Serde outcomes"
rule). Premise (K). -/
@[step]
theorem client_info_spec (self : RequestMetaObject) (h_keys : KeysFit self) :
    rmcp.model.meta.RequestMetaObject.client_info self ⦃
      (result : Option model.Implementation) =>
      result = (mapLookup self clientInfoKey).bind ExtModel.decodeImplementation ⦄ := by
  unfold rmcp.model.meta.RequestMetaObject.client_info
  rw [decode_value_eq_and_then _ self _ clientInfoKey META_KEY_CLIENT_INFO_val h_keys]
  cases hl : mapLookup self clientInfoKey with
  | none => exact (WP.spec_ok _).2 rfl
  | some v => exact (WP.spec_ok _).2 rfl

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::set_client_info`** (Y17,
intermediate: called by Y11)

`"io.modelcontextprotocol/clientInfo"` set to the opaque outcome
`ExtModel.encodeImplementation client_info`, unopened, every other key unchanged, sorted if `self`
was (upstream lines 467–470; `insert_serialized`, lines 326–333; the `expect` never panics,
stated exception of `serde_json`). No premise. -/
@[step]
theorem set_client_info_spec (self : RequestMetaObject) (client_info : model.Implementation) :
    rmcp.model.meta.RequestMetaObject.set_client_info self client_info ⦃
      (result : RequestMetaObject) =>
      Inserted self clientInfoKey (ExtModel.encodeImplementation client_info) result ⦄ := by
  simp only [rmcp.model.meta.RequestMetaObject.set_client_info,
    model.meta.prim.encode_implementation,
    insert_serialized_eq _ _ clientInfoKey META_KEY_CLIENT_INFO_val,
    bind_ok, WP.spec_ok]
  exact inserted_mapInsert _ _ _

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::client_capabilities`** (Y18,
intermediate: called by Y22)

`None` if `"io.modelcontextprotocol/clientCapabilities"` is absent; otherwise the opaque outcome
`ExtModel.decodeClientCapabilities v` of the stored value `v`, unopened (S3)
(`self.0.decode_value(Self::META_KEY_CLIENT_CAPABILITIES)`, upstream lines 473–475;
`decode_value`, lines 319–324; the derived `Deserialize` of `ClientCapabilities`,
`model/capabilities.rs` line 175). Premise (K). -/
@[step]
theorem client_capabilities_spec (self : RequestMetaObject) (h_keys : KeysFit self) :
    rmcp.model.meta.RequestMetaObject.client_capabilities self ⦃
      (result : Option model.capabilities.ClientCapabilities) =>
      result = (mapLookup self clientCapabilitiesKey).bind ExtModel.decodeClientCapabilities ⦄ := by
  unfold rmcp.model.meta.RequestMetaObject.client_capabilities
  rw [decode_value_eq_and_then _ self _ clientCapabilitiesKey
    META_KEY_CLIENT_CAPABILITIES_val h_keys]
  cases hl : mapLookup self clientCapabilitiesKey with
  | none => exact (WP.spec_ok _).2 rfl
  | some v => exact (WP.spec_ok _).2 rfl

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::set_client_capabilities`** (Y19,
intermediate: called by Y11)

`"io.modelcontextprotocol/clientCapabilities"` set to the opaque outcome
`ExtModel.encodeClientCapabilities client_capabilities`, unopened, every other key unchanged,
sorted if `self` was (upstream lines 478–481; `insert_serialized`, lines 326–333; the `expect`
never panics). No premise. -/
@[step]
theorem set_client_capabilities_spec (self : RequestMetaObject)
    (client_capabilities : model.capabilities.ClientCapabilities) :
    rmcp.model.meta.RequestMetaObject.set_client_capabilities self client_capabilities ⦃
      (result : RequestMetaObject) =>
      Inserted self clientCapabilitiesKey
        (ExtModel.encodeClientCapabilities client_capabilities) result ⦄ := by
  simp only [rmcp.model.meta.RequestMetaObject.set_client_capabilities,
    model.meta.prim.encode_client_capabilities,
    insert_serialized_eq _ _ clientCapabilitiesKey
      META_KEY_CLIENT_CAPABILITIES_val, bind_ok, WP.spec_ok]
  exact inserted_mapInsert _ _ _

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::log_level`** (Y20, top-level)

`None` if `"io.modelcontextprotocol/logLevel"` is absent; otherwise the decoding of the stored
value as a `LoggingLevel` (`logLevelOfValue`: a JSON string with a lowercase variant name, or
a one-entry object `{name: null}` (S4); anything else `None`)
(`self.0.decode_value(Self::META_KEY_LOG_LEVEL)`, upstream lines 484–486; `decode_value`, lines
319–324; the derived `Deserialize`, `model.rs` lines 2731–2748). Premise (K). -/
@[step]
theorem log_level_spec (self : RequestMetaObject) (h_keys : KeysFit self) :
    rmcp.model.meta.RequestMetaObject.log_level self ⦃
      (result : Option model.LoggingLevel) =>
      result = (mapLookup self logLevelKey).bind logLevelOfValue ⦄ := by
  unfold rmcp.model.meta.RequestMetaObject.log_level
  rw [decode_value_eq_and_then _ self _ logLevelKey META_KEY_LOG_LEVEL_val h_keys]
  cases hl : mapLookup self logLevelKey with
  | none => exact (WP.spec_ok _).2 rfl
  | some v =>
    show model.meta.prim.decode_logging_level v ⦃ _ ⦄
    rw [decode_logging_level_eq, WP.spec_ok]
    rfl

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::set_log_level`** (Y21, top-level)

`"io.modelcontextprotocol/logLevel"` set to the JSON string of the lowercase variant name, every
other key unchanged, sorted if `self` was (upstream lines 489–492; `insert_serialized`, lines
326–333; the derived `Serialize` of a unit variant is `serialize_unit_variant`, i.e. the string of
the renamed name, `model.rs` lines 2731–2748, `serde_json` `value/ser.rs` lines 188–195). No
premise. -/
@[step]
theorem set_log_level_spec (self : RequestMetaObject) (log_level : model.LoggingLevel) :
    rmcp.model.meta.RequestMetaObject.set_log_level self log_level ⦃
      (result : RequestMetaObject) =>
      Inserted self logLevelKey (.String (logLevelName log_level)) result ⦄ := by
  simp only [rmcp.model.meta.RequestMetaObject.set_log_level, model.meta.prim.encode_logging_level,
    insert_serialized_eq _ _ logLevelKey META_KEY_LOG_LEVEL_val,
    bind_ok, WP.spec_ok, loggingLevelName_eq_logLevelName]
  exact inserted_mapInsert _ _ _

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::missing_required_keys`** (Y22,
top-level)

The bytes of the keys of `missingRequiredKeys self (versionBytes protocol_version)`, in order
(upstream lines 521–533): if `protocol_version.as_str()` is less than `"2026-07-28"` in the byte
order (line 522, S1: `"draft"` is not less, so the keys are checked; `"1.0"` is less, so none is
listed), none; otherwise first the protocol-version key if no JSON string is stored
under it (lines 526–528: `protocol_version().is_none()`; any string, `""` included, counts as
present, and the stored version is not compared with the argument, S2: a map holding `""` under
the version key never lists it), then the
client-capabilities key if its stored value is absent or `decodeClientCapabilities` of it is
`None` (lines 529–531, unopened, S3). Premises (K) and (P). -/
@[step]
theorem missing_required_keys_spec (self : RequestMetaObject)
    (protocol_version : model.ProtocolVersion) (h_keys : KeysFit self)
    (h_version_fits : VersionFits protocol_version) :
    rmcp.model.meta.RequestMetaObject.missing_required_keys self protocol_version ⦃
      (result : alloc.vec.Vec Str) =>
      result.val.map (·.val) =
        (missingRequiredKeys self (versionBytes protocol_version)).map utf8Bytes ⦄ := by
  obtain ⟨s, hs, hsv⟩ := exists_as_str_eq_ok protocol_version h_version_fits
  have hc : model.ProtocolVersion.as_str model.ProtocolVersion.V_2026_07_28 =
      ok (toStr "2026-07-28") := by
    rw [V_2026_07_28_eq]; rfl
  obtain ⟨o, ho, hon⟩ := exists_protocol_version_eq_ok_isNone self h_keys
  have hlt : ExtModel.bytesLt s.val (toStr "2026-07-28").val =
      decide (versionBytes protocol_version < utf8Bytes draftVersion) := by
    rw [hsv, Proofs.External.Utf8.toStr_val, Bool.eq_iff_iff,
      Proofs.Model.Skill.bytesLt_eq_true_iff_lt, decide_eq_true_iff]
    rfl
  have h0 : (alloc.vec.Vec.new Str).val.length < Usize.max := by
    simp only [vec_new_val, List.length_nil]; have := one_lt_usize_max; omega
  unfold rmcp.model.meta.RequestMetaObject.missing_required_keys
  simp only [hs, hc, bind_ok, Proofs.External.Meta.lt_str_eq, hlt, ho,
    client_capabilities_eq self h_keys, core.option.Option.is_none, hon]
  unfold missingRequiredKeys
  by_cases hb : versionBytes protocol_version < utf8Bytes draftVersion
  · simp only [hb, decide_true, ↓reduceIte, WP.spec_ok, List.map_nil, vec_new_val]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (stringAt self protocolVersionKey).isNone = true <;>
      by_cases h2 : ((mapLookup self clientCapabilitiesKey).bind
        ExtModel.decodeClientCapabilities).isNone = true <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Proofs.External.WP.push_eq_ok _ _ h0,
        WP.spec_ok, bind_ok, List.map_nil, List.nil_append, List.append_nil,
        alloc.vec.Vec.from_val, List.map_cons, META_KEY_PROTOCOL_VERSION_val,
        META_KEY_CLIENT_CAPABILITIES_val, Proofs.External.Utf8.utf8Bytes_eq_utf8]
    rw [Proofs.External.WP.push_eq_ok _ _ (by
      simp only [alloc.vec.Vec.from_val, List.length_cons, List.length_nil]
      exact one_lt_usize_max), WP.spec_ok]
    simp only [alloc.vec.Vec.from_val, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, META_KEY_PROTOCOL_VERSION_val,
      META_KEY_CLIENT_CAPABILITIES_val, Proofs.External.Utf8.utf8Bytes_eq_utf8]

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::extend`** (Y23, top-level)

As Y08 (`self.0.extend(other.0)`, upstream lines 536–538, which calls `MetaObject::extend`,
lines 315–317). No premise. -/
@[step]
theorem extend_spec (self other : RequestMetaObject) :
    rmcp.model.meta.RequestMetaObject.extend self other ⦃ (result : RequestMetaObject) =>
      Extended self other result ⦄ := by
  simp only [rmcp.model.meta.RequestMetaObject.extend, extend_eq, bind_ok, WP.spec_ok]
  exact extended_foldl_mapInsert self other

/-! ## Compositions of top-level `RequestMetaObject` functions -/

/-- **Y10 + Y12**: `with_progress_token(token)` then `get_progress_token()` gives `Some(token)`
(upstream lines 414–418, 439–441; the integer and string encodings of `model.rs` lines 349–359
decode back by lines 361–389). Premise (U). -/
theorem get_progress_token_with_progress_token (token : model.ProgressToken)
    (h_token : ∀ s, token = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.with_progress_token token
      rmcp.model.meta.RequestMetaObject.get_progress_token m) ⦃
      (result : Option model.ProgressToken) =>
      result = some token ⦄ := by
  obtain ⟨v, hv, -⟩ := exists_encodeNumberOrString_eq_ok token h_token
  simp only [rmcp.model.meta.RequestMetaObject.with_progress_token, requestMetaObject_new_eq,
    rmcp.model.meta.RequestMetaObject.set_progress_token, model.meta.prim.encode_progress_token, hv,
    insert_serialized_eq _ _ progressTokenKey PROGRESS_TOKEN_FIELD_val,
    bind_ok]
  unfold rmcp.model.meta.RequestMetaObject.get_progress_token
  rw [decode_value_mapInsert _ ⟨[]⟩ _ progressTokenKey
    PROGRESS_TOKEN_FIELD_val keysFit_nil]
  show ExtModel.decodeNumberOrString v ⦃ _ ⦄
  rw [decodeNumberOrString_eq_of_encodeNumberOrString_eq token h_token v hv, WP.spec_ok]

/-- **Y11 + Y16**: after `with_client_context(pv, client_info, caps)`, `client_info()` is
`decodeImplementation (encodeImplementation client_info)` (unopened; that it is
`Some(client_info)` would need the round trip as an explicit premise, "Serde outcomes" rule)
(upstream lines 421–431, 462–464). Premises (U), (P) for `protocol_version`. -/
theorem client_info_with_client_context (protocol_version : model.ProtocolVersion)
    (client_info : model.Implementation)
    (client_capabilities : model.capabilities.ClientCapabilities)
    (h_version_utf8 : ∀ b, protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val)
    (h_version_fits : VersionFits protocol_version) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.with_client_context protocol_version client_info
        client_capabilities
      rmcp.model.meta.RequestMetaObject.client_info m) ⦃
      (result : Option model.Implementation) =>
      result = ExtModel.decodeImplementation (ExtModel.encodeImplementation client_info) ⦄ := by
  obtain ⟨t, ht, hw⟩ := exists_with_client_context_eq_ok protocol_version client_info
    client_capabilities h_version_utf8 h_version_fits
  rw [hw, bind_ok]
  unfold rmcp.model.meta.RequestMetaObject.client_info
  rw [decode_value_eq_and_then _ _ _ clientInfoKey META_KEY_CLIENT_INFO_val
    (keysFit_clientContextMap _ _ _), mapLookup_clientContextMap_clientInfoKey]
  exact (WP.spec_ok _).2 rfl

/-- **Y11 + Y22**: after `with_client_context(protocol_version, client_info, caps)`,
`missing_required_keys(version)` never lists the protocol-version key, whatever `protocol_version`
and `version` (S2); for a `version` not less than `"2026-07-28"` in byte order (S1) it lists the
client-capabilities key exactly when `decodeClientCapabilities (encodeClientCapabilities caps)` is
`None` (unopened, S3) (upstream lines 421–431, 521–533; Rust test
`is_empty_when_draft_keys_are_present`, lines 851–860, under the round trip of
`ClientCapabilities::default()`). Premises (U), (P) for `protocol_version`, (P) for `version`. -/
theorem missing_required_keys_with_client_context (protocol_version : model.ProtocolVersion)
    (client_info : model.Implementation)
    (client_capabilities : model.capabilities.ClientCapabilities)
    (version : model.ProtocolVersion)
    (h_version_utf8 : ∀ b, protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val)
    (h_version_fits : VersionFits protocol_version) (h_fits : VersionFits version) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.with_client_context protocol_version client_info
        client_capabilities
      rmcp.model.meta.RequestMetaObject.missing_required_keys m version) ⦃
      (result : alloc.vec.Vec Str) =>
      result.val.map (·.val) =
        if versionBytes version < utf8Bytes draftVersion then []
        else if (ExtModel.decodeClientCapabilities
            (ExtModel.encodeClientCapabilities client_capabilities)).isNone then
          [utf8Bytes clientCapabilitiesKey]
        else [] ⦄ := by
  obtain ⟨t, ht, hw⟩ := exists_with_client_context_eq_ok protocol_version client_info
    client_capabilities h_version_utf8 h_version_fits
  rw [hw, bind_ok]
  obtain ⟨r, hr, hp⟩ := Proofs.External.WP.exists_ok_of_spec
    (missing_required_keys_spec _ version (keysFit_clientContextMap _ _ _) h_fits)
  rw [hr, WP.spec_ok, hp]
  simp only [missingRequiredKeys, stringAt_clientContextMap_protocolVersionKey,
    mapLookup_clientContextMap_clientCapabilitiesKey, Option.isNone_some, Option.bind_some,
    Bool.false_eq_true, ↓reduceIte, List.nil_append]
  split_ifs <;> rfl

/-- **Y21 + Y20**: `set_log_level(log_level)` then `log_level()` gives `Some(log_level)`
(upstream lines 484–492; the variant name decodes back, `model.rs` lines 2731–2748). Premise (K)
for `self`. -/
theorem log_level_set_log_level (self : RequestMetaObject) (log_level : model.LoggingLevel)
    (h_keys : KeysFit self) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.set_log_level self log_level
      rmcp.model.meta.RequestMetaObject.log_level m) ⦃
      (result : Option model.LoggingLevel) =>
      result = some log_level ⦄ := by
  simp only [rmcp.model.meta.RequestMetaObject.set_log_level, model.meta.prim.encode_logging_level,
    insert_serialized_eq _ _ logLevelKey META_KEY_LOG_LEVEL_val, bind_ok]
  obtain ⟨r, hr, hp⟩ := Proofs.External.WP.exists_ok_of_spec (log_level_spec _
    (keysFit_mapInsert self _ _ (usizeFits_of_val_eq META_KEY_LOG_LEVEL_val) h_keys))
  rw [hr, WP.spec_ok, hp, mapLookup_mapInsert]
  simp only [↓reduceIte, Option.bind_some, loggingLevelName_eq_logLevelName]
  cases log_level <;> rfl

/-! ## Compositions with intermediate `RequestMetaObject` functions (→ Internal) -/

/-- **Y13 + Y12** (internal: Y13 is intermediate): `set_progress_token(token)` then
`get_progress_token()` gives `Some(token)` (upstream lines 439–446). Premises (K) for `self`,
(U). -/
theorem get_progress_token_set_progress_token (self : RequestMetaObject)
    (token : model.ProgressToken) (h_keys : KeysFit self)
    (h_token : ∀ s, token = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.set_progress_token self token
      rmcp.model.meta.RequestMetaObject.get_progress_token m) ⦃
      (result : Option model.ProgressToken) =>
      result = some token ⦄ := by
  obtain ⟨v, hv, -⟩ := exists_encodeNumberOrString_eq_ok token h_token
  simp only [rmcp.model.meta.RequestMetaObject.set_progress_token,
    model.meta.prim.encode_progress_token, hv,
    insert_serialized_eq _ _ progressTokenKey PROGRESS_TOKEN_FIELD_val,
    bind_ok]
  unfold rmcp.model.meta.RequestMetaObject.get_progress_token
  rw [decode_value_mapInsert _ self _ progressTokenKey
    PROGRESS_TOKEN_FIELD_val h_keys]
  show ExtModel.decodeNumberOrString v ⦃ _ ⦄
  rw [decodeNumberOrString_eq_of_encodeNumberOrString_eq token h_token v hv, WP.spec_ok]

/-- **Y15 + Y14** (internal): `set_protocol_version(pv)` then `protocol_version()` gives a version
decoded from the JSON string `t` with the bytes of `pv.as_str()` (`ProtocolVersionDecodes`: the
same text; a known text comes back as the borrowed constant, any other as an owned copy, so
`Borrowed`/`Owned` may differ from `pv`) (upstream lines 449–459). Premises
(K) for `self`, (U), (P). -/
theorem protocol_version_set_protocol_version (self : RequestMetaObject)
    (protocol_version : model.ProtocolVersion) (h_keys : KeysFit self)
    (h_version_utf8 : ∀ b, protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val)
    (h_version_fits : VersionFits protocol_version) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.set_protocol_version self protocol_version
      rmcp.model.meta.RequestMetaObject.protocol_version m) ⦃
      (result : Option model.ProtocolVersion) =>
      ∃ t : String, utf8Bytes t = versionBytes protocol_version ∧
        ProtocolVersionDecodes (.String t) result ⦄ := by
  obtain ⟨t, ht, h⟩ :=
    exists_set_protocol_version_eq_ok self protocol_version h_version_utf8 h_version_fits
  rw [h, bind_ok]
  unfold rmcp.model.meta.RequestMetaObject.protocol_version
  rw [decode_value_mapInsert _ self _ protocolVersionKey
    META_KEY_PROTOCOL_VERSION_val h_keys]
  obtain ⟨r, hr, hp⟩ :=
    Proofs.External.WP.exists_ok_of_spec
      (decode_protocol_version_protocolVersionDecodes (.String t))
  show model.meta.prim.decode_protocol_version (.String t) ⦃ _ ⦄
  rw [hr, WP.spec_ok]
  exact ⟨t, ht, hp⟩

/-- **Y17 + Y16** (internal): `set_client_info(x)` then `client_info()` is
`decodeImplementation (encodeImplementation x)` (unopened) (upstream lines 462–470). Premise (K)
for `self`. -/
theorem client_info_set_client_info (self : RequestMetaObject) (client_info : model.Implementation)
    (h_keys : KeysFit self) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.set_client_info self client_info
      rmcp.model.meta.RequestMetaObject.client_info m) ⦃
      (result : Option model.Implementation) =>
      result = ExtModel.decodeImplementation (ExtModel.encodeImplementation client_info) ⦄ := by
  simp only [rmcp.model.meta.RequestMetaObject.set_client_info,
    model.meta.prim.encode_implementation,
    insert_serialized_eq _ _ clientInfoKey META_KEY_CLIENT_INFO_val, bind_ok]
  unfold rmcp.model.meta.RequestMetaObject.client_info
  rw [decode_value_mapInsert _ self _ clientInfoKey META_KEY_CLIENT_INFO_val
    h_keys]
  exact (WP.spec_ok _).2 rfl

/-- **Y19 + Y18** (internal): `set_client_capabilities(c)` then `client_capabilities()` is
`decodeClientCapabilities (encodeClientCapabilities c)` (unopened) (upstream lines 473–481).
Premise (K) for `self`. -/
theorem client_capabilities_set_client_capabilities (self : RequestMetaObject)
    (client_capabilities : model.capabilities.ClientCapabilities) (h_keys : KeysFit self) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.set_client_capabilities self client_capabilities
      rmcp.model.meta.RequestMetaObject.client_capabilities m) ⦃
      (result : Option model.capabilities.ClientCapabilities) =>
      result = ExtModel.decodeClientCapabilities
        (ExtModel.encodeClientCapabilities client_capabilities) ⦄ := by
  simp only [rmcp.model.meta.RequestMetaObject.set_client_capabilities,
    model.meta.prim.encode_client_capabilities,
    insert_serialized_eq _ _ clientCapabilitiesKey
      META_KEY_CLIENT_CAPABILITIES_val, bind_ok]
  unfold rmcp.model.meta.RequestMetaObject.client_capabilities
  rw [decode_value_mapInsert _ self _ clientCapabilitiesKey
    META_KEY_CLIENT_CAPABILITIES_val h_keys]
  exact (WP.spec_ok _).2 rfl

/-- **Y11 + Y14** (internal: Y14 is intermediate): after `with_client_context(protocol_version,
client_info, client_capabilities)`, `protocol_version()` is the decoding of the JSON string `t`
with the bytes of `protocol_version.as_str()` (`ProtocolVersionDecodes`: the same text, the
borrowed constant for a known version) (upstream lines 421–431, 449–459; Rust test
`is_empty_when_draft_keys_are_present`, lines 851–860). Premises (U), (P) for
`protocol_version`, those of Y11 (without them `with_client_context` fails in the model). -/
theorem protocol_version_with_client_context (protocol_version : model.ProtocolVersion)
    (client_info : model.Implementation)
    (client_capabilities : model.capabilities.ClientCapabilities)
    (h_version_utf8 : ∀ b, protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val)
    (h_version_fits : VersionFits protocol_version) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.with_client_context protocol_version client_info
        client_capabilities
      rmcp.model.meta.RequestMetaObject.protocol_version m) ⦃
      (result : Option model.ProtocolVersion) =>
      ∃ t : String, utf8Bytes t = versionBytes protocol_version ∧
        ProtocolVersionDecodes (.String t) result ⦄ := by
  obtain ⟨t, ht, hw⟩ := exists_with_client_context_eq_ok protocol_version client_info
    client_capabilities h_version_utf8 h_version_fits
  rw [hw, bind_ok]
  unfold rmcp.model.meta.RequestMetaObject.protocol_version
  rw [decode_value_eq_and_then _ _ _ protocolVersionKey META_KEY_PROTOCOL_VERSION_val
    (keysFit_clientContextMap _ _ _), mapLookup_clientContextMap_protocolVersionKey]
  obtain ⟨r, hr, hp⟩ :=
    Proofs.External.WP.exists_ok_of_spec
      (decode_protocol_version_protocolVersionDecodes (.String t))
  show model.meta.prim.decode_protocol_version (.String t) ⦃ _ ⦄
  rw [hr, WP.spec_ok]
  exact ⟨t, ht, hp⟩

/-- **Y11 + Y18** (internal: Y18 is intermediate): after `with_client_context(protocol_version,
client_info, client_capabilities)`, `client_capabilities()` is
`decodeClientCapabilities (encodeClientCapabilities client_capabilities)` (unopened; `Some` of
the argument only under the round trip as an explicit premise, "Serde outcomes" rule) (upstream
lines 421–431, 473–481; Rust test `is_empty_when_draft_keys_are_present`, lines 851–860).
Premises (U), (P) for `protocol_version`, those of Y11. -/
theorem client_capabilities_with_client_context (protocol_version : model.ProtocolVersion)
    (client_info : model.Implementation)
    (client_capabilities : model.capabilities.ClientCapabilities)
    (h_version_utf8 : ∀ b, protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val)
    (h_version_fits : VersionFits protocol_version) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.with_client_context protocol_version client_info
        client_capabilities
      rmcp.model.meta.RequestMetaObject.client_capabilities m) ⦃
      (result : Option model.capabilities.ClientCapabilities) =>
      result = ExtModel.decodeClientCapabilities
        (ExtModel.encodeClientCapabilities client_capabilities) ⦄ := by
  obtain ⟨t, ht, hw⟩ := exists_with_client_context_eq_ok protocol_version client_info
    client_capabilities h_version_utf8 h_version_fits
  rw [hw, bind_ok, client_capabilities_eq _ (keysFit_clientContextMap _ _ _),
    mapLookup_clientContextMap_clientCapabilitiesKey]
  exact (WP.spec_ok _).2 rfl

/-- **Y09 + Y22, doc test** (internal: Y09 is intermediate): `RequestMetaObject::new()` then
`missing_required_keys(&ProtocolVersion::V_2025_11_25)` is empty (upstream doc test, lines
507–519; lines 409–411, 521–524; `V_2025_11_25` is `Cow::Borrowed("2025-11-25")`, `model.rs`
line 170, written here as the borrowed literal since the constant is not translated). No
premise. -/
theorem missing_required_keys_new_v2025_11_25 :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.new
      rmcp.model.meta.RequestMetaObject.missing_required_keys m
        (.Borrowed (toStr "2025-11-25"))) ⦃ (result : alloc.vec.Vec Str) =>
      result.val = [] ⦄ := by
  rw [requestMetaObject_new_eq, bind_ok]
  obtain ⟨r, hr, hp⟩ := Proofs.External.WP.exists_ok_of_spec
    (missing_required_keys_spec ⟨[]⟩ (.Borrowed (toStr "2025-11-25")) keysFit_nil
      (versionFits_borrowed _))
  rw [hr, WP.spec_ok]
  have hlt : versionBytes (.Borrowed (toStr "2025-11-25")) < utf8Bytes draftVersion := by
    show (toStr "2025-11-25").val < _
    rw [Proofs.External.Utf8.toStr_val, ← Proofs.Model.Skill.bytesLt_eq_true_iff_lt]
    decide +kernel
  simp only [missingRequiredKeys, hlt, ↓reduceIte, List.map_nil, List.map_eq_nil_iff] at hp
  exact hp

/-- **Y09 + Y22, doc test** (internal): `RequestMetaObject::new()` then
`missing_required_keys(&ProtocolVersion::V_2026_07_28)` is exactly
`DRAFT_REQUIRED_KEYS.to_vec()`, the protocol-version key then the client-capabilities key
(upstream doc test, lines 507–519; `DRAFT_REQUIRED_KEYS`, lines 403–406; lines 409–411, 521–533;
`V_2026_07_28`, `model.rs` line 169). No premise. -/
theorem missing_required_keys_new_v2026_07_28 :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.new
      rmcp.model.meta.RequestMetaObject.missing_required_keys m
        rmcp.model.ProtocolVersion.V_2026_07_28) ⦃ (result : alloc.vec.Vec Str) =>
      result.val.map (·.val) =
        [utf8Bytes protocolVersionKey, utf8Bytes clientCapabilitiesKey] ⦄ := by
  rw [requestMetaObject_new_eq, bind_ok]
  obtain ⟨r, hr, hp⟩ := Proofs.External.WP.exists_ok_of_spec
    (missing_required_keys_spec ⟨[]⟩ model.ProtocolVersion.V_2026_07_28 keysFit_nil
      (by rw [V_2026_07_28_eq]; exact versionFits_borrowed _))
  rw [hr, WP.spec_ok, hp]
  have hv : versionBytes model.ProtocolVersion.V_2026_07_28 = utf8Bytes draftVersion := by
    rw [V_2026_07_28_eq]; exact Proofs.External.Utf8.toStr_val _ _
  simp only [missingRequiredKeys, hv, lt_irrefl, ↓reduceIte, stringAt, mapLookup,
    List.find?_nil, Option.map_none, Option.bind_none, Option.isNone_none, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil]

end rmcp.model.meta.RequestMetaObject
