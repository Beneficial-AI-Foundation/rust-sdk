/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Defs.Meta
public import Proofs.Model.Meta.MetaObject
public import Proofs.Model.Meta.RequestMetaObject

@[expose] public section

/-!
# Internal spec file for `meta.rs` (intermediate functions)

The public API of `meta.rs` that `formal/specs/` states is its **top-level** public functions only:
those that no other verified function calls (`formal/specs/Specs/Model/Meta.lean`). This file
holds the rest of the verified `meta.rs` statements, which the top-level statements are built on:
the **intermediate public functions**, `pub` in upstream rmcp but called by a top-level one, and
the **compositions** that involve one of them.

| ID | Function | Class | Called by | File |
|---|---|---|---|---|
| Y01 | `MetaObject::new` | intermediate | RP23 (`model.rs`) | Internal |
| Y08 | `MetaObject::extend` | intermediate | Y23, Y27 | Internal |
| Y09 | `RequestMetaObject::new` | intermediate | Y10, Y11 | Internal |
| Y13 | `RequestMetaObject::set_progress_token` | intermediate | Y10 | Internal |
| Y14 | `RequestMetaObject::protocol_version` | intermediate | Y22 | Internal |
| Y15 | `RequestMetaObject::set_protocol_version` | intermediate | Y11 | Internal |
| Y17 | `RequestMetaObject::set_client_info` | intermediate | Y11 | Internal |
| Y18 | `RequestMetaObject::client_capabilities` | intermediate | Y22 | Internal |
| Y19 | `RequestMetaObject::set_client_capabilities` | intermediate | Y11 | Internal |

So 9 intermediate targets and 8 compositions: 17 statements. Their text, IDs, proofs and
sign-off (spec owner, 2026-11-29, decision YS1) are those of the signed-off statements; only their
place differs. Y01 `MetaObject::new` is here since 2026-12-04 (decision RPD5): the
request/notification parameter builders of `model.rs` call it (RP23
`SubscriptionsListenResultMeta::new`, `model.rs` upstream line 2484), which makes it intermediate;
its statement and restatement moved here from `formal/specs/Specs/Model/Meta.lean` unchanged, so
its docstring still reads "Y01, top-level" as signed off. The premise keys (caller code, (K),
(V), (U), (P)), the exceptions not covered, the translated configuration, line citations and
linkage are as stated in `formal/specs/Specs/Model/Meta.lean` ("Premises", "Not covered",
"Provenance"). The definitions `knownVersions` and `ProtocolVersionDecodes` that only Y14 and its
compositions use are in `formal/proofs/Proofs/Defs/Meta.lean` (decision XS3).

One row per theorem below; the theorem is `Theorems.meta.<Statement>` without `_spec`.

| ID | Function | Statement | Guarantee | Premises | Class |
|---|---|---|---|---|---|
| Y01 | `MetaObject::new` | `MetaObject.new_spec` | the empty map | none | intermediate (RP23) |
| Y08 | `MetaObject::extend` | `MetaObject.extend_spec` | every entry of `other` inserted, overwriting (`Extended`) | none | intermediate (Y23, Y27) |
| Y09 | `RequestMetaObject::new` | `RequestMetaObject.new_spec` | the empty map | none | intermediate (Y10, Y11) |
| Y13 | `RequestMetaObject::set_progress_token` | `RequestMetaObject.set_progress_token_spec` | `progressToken` set to the JSON value of `token`, other keys unchanged | (U) | intermediate (Y10) |
| Y14 | `RequestMetaObject::protocol_version` | `RequestMetaObject.protocol_version_spec` | `None` if absent, else the `ProtocolVersion` decoding of the stored value (S2) | (K) | intermediate (Y22) |
| Y15 | `RequestMetaObject::set_protocol_version` | `RequestMetaObject.set_protocol_version_spec` | the version key set to the JSON string of `as_str()`, other keys unchanged | (U), (P) | intermediate (Y11) |
| Y17 | `RequestMetaObject::set_client_info` | `RequestMetaObject.set_client_info_spec` | the info key set to `encodeImplementation client_info` (unopened) | none | intermediate (Y11) |
| Y18 | `RequestMetaObject::client_capabilities` | `RequestMetaObject.client_capabilities_spec` | `decodeClientCapabilities` of the stored value (unopened), `None` if absent (S3) | (K) | intermediate (Y22) |
| Y19 | `RequestMetaObject::set_client_capabilities` | `RequestMetaObject.set_client_capabilities_spec` | the capabilities key set to `encodeClientCapabilities` (unopened) | none | intermediate (Y11) |
| Y13+Y12 | `set_progress_token`, then get | `RequestMetaObject.get_progress_token_set_progress_token` | `Some(token)` | (K), (U) | internal composition |
| Y15+Y14 | `set_protocol_version`, then get | `RequestMetaObject.protocol_version_set_protocol_version` | the decoding of the JSON string of `as_str` (same text) | (K), (U), (P) | internal composition |
| Y17+Y16 | `set_client_info`, then get | `RequestMetaObject.client_info_set_client_info` | `decodeImplementation (encodeImplementation client_info)` (unopened) | (K) | internal composition |
| Y19+Y18 | `set_client_capabilities`, then get | `RequestMetaObject.client_capabilities_set_client_capabilities` | `decodeClientCapabilities (encodeClientCapabilities …)` (unopened) | (K) | internal composition |
| Y11+Y14 | `with_client_context`, then `protocol_version` | `RequestMetaObject.protocol_version_with_client_context` | the decoding of the JSON string of `as_str` (same text) | (U), (P) | internal composition |
| Y11+Y18 | `with_client_context`, then `client_capabilities` | `RequestMetaObject.client_capabilities_with_client_context` | `decodeClientCapabilities (encodeClientCapabilities …)` (unopened) | (U), (P) | internal composition |
| Y09+Y22 | `RequestMetaObject::new`, then `missing_required_keys(V_2025_11_25)` | `RequestMetaObject.missing_required_keys_new_v2025_11_25` | empty (doc test) | none | internal composition |
| Y09+Y22 | `RequestMetaObject::new`, then `missing_required_keys(V_2026_07_28)` | `RequestMetaObject.missing_required_keys_new_v2026_07_28` | `DRAFT_REQUIRED_KEYS` (doc test) | none | internal composition |

## Recorded behaviours S2, S3 (not bugs; decision YS2)

Classified on 2026-11-29 (decision YS2) as recorded behaviours, not bugs: they do not contradict the
documentation of `missing_required_keys`.

* **S2** (every stored JSON string counts as a protocol version, `""` included):
  `protocol_version_spec` (Y14: every JSON string decodes, `ProtocolVersionDecodes`, `""` to
  `Cow::Owned("")`), and the compositions `protocol_version_set_protocol_version` and
  `protocol_version_with_client_context`.
* **S3** (serde array forms / unknown fields of `ClientCapabilities` count as present): only
  through the opaque `ExtModel.decodeClientCapabilities`, unopened, in `client_capabilities_spec`
  (Y18), `client_capabilities_set_client_capabilities` and
  `client_capabilities_with_client_context`; no statement takes a premise on which values decode.

S1, S4 and S5 concern only top-level statements (`formal/specs/Specs/Model/Meta.lean`).

*Proofs.* Each statement is restated as a theorem `Theorems.meta.<Type>.<function>`
(compositions keep the name of their statement), proved by its spec theorem in
`formal/proofs/Proofs/Model/Meta/{MetaObject,RequestMetaObject}.lean`, and followed by the
assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits KeysSorted mapLookup)
open Defs.Meta
open rmcp
open rmcp.model.meta (MetaObject RequestMetaObject NotificationMetaObject)

/-! ## `MetaObject` -/

/-- **Spec theorem for `rmcp::model::meta::MetaObject::new`** (Y01, top-level)

The empty map (`Self(JsonObject::new())`, upstream lines 258–260; `Map::new`, `serde_json`
`map.rs`). Never fails. No premise. -/
theorem Theorems.meta.MetaObject.new :
    rmcp.model.meta.MetaObject.new ⦃ (result : MetaObject) =>
      result.entries = [] ⦄ :=
  rmcp.model.meta.MetaObject.new_spec

/--
info: 'Theorems.meta.MetaObject.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.new

/-- **Spec theorem for `rmcp::model::meta::MetaObject::extend`** (Y08, intermediate: called by
Y23, Y27)

Every entry of `other` inserted, a key of `other` overwriting the value in `self`
(`self.0.extend(other.0)`, upstream lines 315–317; `Map::extend`, `serde_json` `map.rs` lines
568–575, i.e. `BTreeMap::extend`: each pair of `other` in ascending key order inserted with
`BTreeMap::insert`): if the keys of `other` are distinct, each lookup gives the value in `other`
if the key is there, else the value in `self`; the result is sorted if `self` was (`Extended`).
Never fails. No premise. -/
theorem Theorems.meta.MetaObject.extend (self other : MetaObject) :
    rmcp.model.meta.MetaObject.extend self other ⦃ (result : MetaObject) =>
      Extended self other result ⦄ :=
  rmcp.model.meta.MetaObject.extend_spec self other

/--
info: 'Theorems.meta.MetaObject.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.extend

/-! ## `RequestMetaObject` -/

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::new`** (Y09, intermediate: called
by Y10, Y11)

The empty map (`Self::default()`, upstream lines 409–411; the derived `Default`, line 390, of the
`MetaObject` newtype, line 244, i.e. `Map::default()`, `serde_json` `map.rs` lines 396–401).
Never fails. No premise. -/
theorem Theorems.meta.RequestMetaObject.new :
    rmcp.model.meta.RequestMetaObject.new ⦃ (result : RequestMetaObject) =>
      result.entries = [] ⦄ :=
  rmcp.model.meta.RequestMetaObject.new_spec

/--
info: 'Theorems.meta.RequestMetaObject.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.new

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::set_progress_token`** (Y13,
intermediate: called by Y10)

`"progressToken"` set to the JSON value of `token` (`NumberOrStringEncodes`), every other key
unchanged, sorted if `self` was (`self.0.insert_serialized(Self::PROGRESS_TOKEN_FIELD, token)`,
upstream lines 444–446; `insert_serialized`, lines 326–333; `model.rs` lines 349–359, 428–432).
The `expect` never panics. Premise (U). -/
theorem Theorems.meta.RequestMetaObject.set_progress_token
    (self : RequestMetaObject) (token : model.ProgressToken)
    (h_token : ∀ s, token = .String s → ExtModel.IsUtf8 s.data.val) :
    rmcp.model.meta.RequestMetaObject.set_progress_token self token ⦃
      (result : RequestMetaObject) =>
      ∃ v, NumberOrStringEncodes token v ∧ Inserted self progressTokenKey v result ⦄ :=
  rmcp.model.meta.RequestMetaObject.set_progress_token_spec self token h_token

/--
info: 'Theorems.meta.RequestMetaObject.set_progress_token' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.set_progress_token

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::protocol_version`** (Y14,
intermediate: called by Y22)

`None` if `"io.modelcontextprotocol/protocolVersion"` is absent; otherwise the decoding of the
stored value (`ProtocolVersionDecodes`: every JSON string decodes, `""` included, a known version
to its borrowed constant, any other to an owned copy; every other value `None`; S2)
(`self.0.decode_value(Self::META_KEY_PROTOCOL_VERSION)`, upstream lines 449–451;
`decode_value`, lines 319–324; `ProtocolVersion::deserialize`, `model.rs` lines 281–298).
Premise (K). -/
theorem Theorems.meta.RequestMetaObject.protocol_version
    (self : RequestMetaObject) (h_keys : KeysFit self) :
    rmcp.model.meta.RequestMetaObject.protocol_version self ⦃
      (result : Option model.ProtocolVersion) =>
      match mapLookup self protocolVersionKey with
      | none => result = none
      | some v => ProtocolVersionDecodes v result ⦄ :=
  rmcp.model.meta.RequestMetaObject.protocol_version_spec self h_keys

/--
info: 'Theorems.meta.RequestMetaObject.protocol_version' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.protocol_version

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::set_protocol_version`** (Y15,
intermediate: called by Y11)

`"io.modelcontextprotocol/protocolVersion"` set to the JSON string `t` whose bytes are
`protocol_version.as_str()`, every other key unchanged, sorted if `self` was (upstream lines
454–459: `insert(KEY.to_string(), Value::String(protocol_version.to_string()))`; `Display for
ProtocolVersion` writes the text of `self.0`, `model.rs` lines 162–166 (`impl Display`) and
213–215 (`as_str`)). Premises (U) for a borrowed version, (P) for an owned one. -/
theorem Theorems.meta.RequestMetaObject.set_protocol_version (self : RequestMetaObject)
    (protocol_version : model.ProtocolVersion)
    (h_version_utf8 : ∀ b, protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val)
    (h_version_fits : VersionFits protocol_version) :
    rmcp.model.meta.RequestMetaObject.set_protocol_version self protocol_version ⦃
      (result : RequestMetaObject) =>
      ∃ t : String, utf8Bytes t = versionBytes protocol_version ∧
        Inserted self protocolVersionKey (.String t) result ⦄ :=
  rmcp.model.meta.RequestMetaObject.set_protocol_version_spec self protocol_version h_version_utf8
    h_version_fits

/--
info: 'Theorems.meta.RequestMetaObject.set_protocol_version' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.set_protocol_version

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::set_client_info`** (Y17,
intermediate: called by Y11)

`"io.modelcontextprotocol/clientInfo"` set to the opaque outcome
`ExtModel.encodeImplementation client_info`, unopened, every other key unchanged, sorted if `self`
was (upstream lines 467–470; `insert_serialized`, lines 326–333; the `expect` never panics,
stated exception of `serde_json`). No premise. -/
theorem Theorems.meta.RequestMetaObject.set_client_info
    (self : RequestMetaObject) (client_info : model.Implementation) :
    rmcp.model.meta.RequestMetaObject.set_client_info self client_info ⦃
      (result : RequestMetaObject) =>
      Inserted self clientInfoKey (ExtModel.encodeImplementation client_info) result ⦄ :=
  rmcp.model.meta.RequestMetaObject.set_client_info_spec self client_info

/--
info: 'Theorems.meta.RequestMetaObject.set_client_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.set_client_info

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::client_capabilities`** (Y18,
intermediate: called by Y22)

`None` if `"io.modelcontextprotocol/clientCapabilities"` is absent; otherwise the opaque outcome
`ExtModel.decodeClientCapabilities v` of the stored value `v`, unopened (S3)
(`self.0.decode_value(Self::META_KEY_CLIENT_CAPABILITIES)`, upstream lines 473–475;
`decode_value`, lines 319–324; the derived `Deserialize` of `ClientCapabilities`,
`model/capabilities.rs` line 175). Premise (K). -/
theorem Theorems.meta.RequestMetaObject.client_capabilities
    (self : RequestMetaObject) (h_keys : KeysFit self) :
    rmcp.model.meta.RequestMetaObject.client_capabilities self ⦃
      (result : Option model.capabilities.ClientCapabilities) =>
      result = (mapLookup self clientCapabilitiesKey).bind ExtModel.decodeClientCapabilities ⦄ :=
  rmcp.model.meta.RequestMetaObject.client_capabilities_spec self h_keys

/--
info: 'Theorems.meta.RequestMetaObject.client_capabilities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.client_capabilities

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::set_client_capabilities`** (Y19,
intermediate: called by Y11)

`"io.modelcontextprotocol/clientCapabilities"` set to the opaque outcome
`ExtModel.encodeClientCapabilities client_capabilities`, unopened, every other key unchanged,
sorted if `self` was (upstream lines 478–481; `insert_serialized`, lines 326–333; the `expect`
never panics). No premise. -/
theorem Theorems.meta.RequestMetaObject.set_client_capabilities (self : RequestMetaObject)
    (client_capabilities : model.capabilities.ClientCapabilities) :
    rmcp.model.meta.RequestMetaObject.set_client_capabilities self client_capabilities ⦃
      (result : RequestMetaObject) =>
      Inserted self clientCapabilitiesKey
        (ExtModel.encodeClientCapabilities client_capabilities) result ⦄ :=
  rmcp.model.meta.RequestMetaObject.set_client_capabilities_spec self client_capabilities

/--
info: 'Theorems.meta.RequestMetaObject.set_client_capabilities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.set_client_capabilities

/-! ## Compositions with intermediate functions -/

/-- **Y13 + Y12** (internal: Y13 is intermediate): `set_progress_token(token)` then
`get_progress_token()` gives `Some(token)` (upstream lines 439–446). Premises (K) for `self`,
(U). -/
theorem Theorems.meta.RequestMetaObject.get_progress_token_set_progress_token
    (self : RequestMetaObject)
    (token : model.ProgressToken) (h_keys : KeysFit self)
    (h_token : ∀ s, token = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.set_progress_token self token
      rmcp.model.meta.RequestMetaObject.get_progress_token m) ⦃
      (result : Option model.ProgressToken) =>
      result = some token ⦄ :=
  rmcp.model.meta.RequestMetaObject.get_progress_token_set_progress_token self token h_keys h_token

/--
info: 'Theorems.meta.RequestMetaObject.get_progress_token_set_progress_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.get_progress_token_set_progress_token

/-- **Y15 + Y14** (internal): `set_protocol_version(pv)` then `protocol_version()` gives a version
decoded from the JSON string `t` with the bytes of `pv.as_str()` (`ProtocolVersionDecodes`: the
same text; a known text comes back as the borrowed constant, any other as an owned copy, so
`Borrowed`/`Owned` may differ from `pv`) (upstream lines 449–459). Premises
(K) for `self`, (U), (P). -/
theorem Theorems.meta.RequestMetaObject.protocol_version_set_protocol_version
    (self : RequestMetaObject)
    (protocol_version : model.ProtocolVersion) (h_keys : KeysFit self)
    (h_version_utf8 : ∀ b, protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val)
    (h_version_fits : VersionFits protocol_version) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.set_protocol_version self protocol_version
      rmcp.model.meta.RequestMetaObject.protocol_version m) ⦃
      (result : Option model.ProtocolVersion) =>
      ∃ t : String, utf8Bytes t = versionBytes protocol_version ∧
        ProtocolVersionDecodes (.String t) result ⦄ :=
  rmcp.model.meta.RequestMetaObject.protocol_version_set_protocol_version self protocol_version
    h_keys h_version_utf8 h_version_fits

/--
info: 'Theorems.meta.RequestMetaObject.protocol_version_set_protocol_version' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.protocol_version_set_protocol_version

/-- **Y17 + Y16** (internal): `set_client_info(x)` then `client_info()` is
`decodeImplementation (encodeImplementation x)` (unopened) (upstream lines 462–470). Premise (K)
for `self`. -/
theorem Theorems.meta.RequestMetaObject.client_info_set_client_info
    (self : RequestMetaObject) (client_info : model.Implementation)
    (h_keys : KeysFit self) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.set_client_info self client_info
      rmcp.model.meta.RequestMetaObject.client_info m) ⦃
      (result : Option model.Implementation) =>
      result = ExtModel.decodeImplementation (ExtModel.encodeImplementation client_info) ⦄ :=
  rmcp.model.meta.RequestMetaObject.client_info_set_client_info self client_info h_keys

/--
info: 'Theorems.meta.RequestMetaObject.client_info_set_client_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.client_info_set_client_info

/-- **Y19 + Y18** (internal): `set_client_capabilities(c)` then `client_capabilities()` is
`decodeClientCapabilities (encodeClientCapabilities c)` (unopened) (upstream lines 473–481).
Premise (K) for `self`. -/
theorem Theorems.meta.RequestMetaObject.client_capabilities_set_client_capabilities
    (self : RequestMetaObject)
    (client_capabilities : model.capabilities.ClientCapabilities) (h_keys : KeysFit self) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.set_client_capabilities self client_capabilities
      rmcp.model.meta.RequestMetaObject.client_capabilities m) ⦃
      (result : Option model.capabilities.ClientCapabilities) =>
      result = ExtModel.decodeClientCapabilities
        (ExtModel.encodeClientCapabilities client_capabilities) ⦄ :=
  rmcp.model.meta.RequestMetaObject.client_capabilities_set_client_capabilities self
    client_capabilities h_keys

/--
info: 'Theorems.meta.RequestMetaObject.client_capabilities_set_client_capabilities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.client_capabilities_set_client_capabilities

/-- **Y11 + Y14** (internal: Y14 is intermediate): after `with_client_context(protocol_version,
client_info, client_capabilities)`, `protocol_version()` is the decoding of the JSON string `t`
with the bytes of `protocol_version.as_str()` (`ProtocolVersionDecodes`: the same text, the
borrowed constant for a known version) (upstream lines 421–431, 449–459; Rust test
`is_empty_when_draft_keys_are_present`, lines 851–860). Premises (U), (P) for
`protocol_version`, those of Y11 (without them `with_client_context` fails in the model). -/
theorem Theorems.meta.RequestMetaObject.protocol_version_with_client_context
    (protocol_version : model.ProtocolVersion)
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
        ProtocolVersionDecodes (.String t) result ⦄ :=
  rmcp.model.meta.RequestMetaObject.protocol_version_with_client_context protocol_version
    client_info client_capabilities h_version_utf8 h_version_fits

/--
info: 'Theorems.meta.RequestMetaObject.protocol_version_with_client_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.protocol_version_with_client_context

/-- **Y11 + Y18** (internal: Y18 is intermediate): after `with_client_context(protocol_version,
client_info, client_capabilities)`, `client_capabilities()` is
`decodeClientCapabilities (encodeClientCapabilities client_capabilities)` (unopened; `Some` of
the argument only under the round trip as an explicit premise, "Serde outcomes" rule) (upstream
lines 421–431, 473–481; Rust test `is_empty_when_draft_keys_are_present`, lines 851–860).
Premises (U), (P) for `protocol_version`, those of Y11. -/
theorem Theorems.meta.RequestMetaObject.client_capabilities_with_client_context
    (protocol_version : model.ProtocolVersion)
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
        (ExtModel.encodeClientCapabilities client_capabilities) ⦄ :=
  rmcp.model.meta.RequestMetaObject.client_capabilities_with_client_context protocol_version
    client_info client_capabilities h_version_utf8 h_version_fits

/--
info: 'Theorems.meta.RequestMetaObject.client_capabilities_with_client_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.client_capabilities_with_client_context

/-- **Y09 + Y22, doc test** (internal: Y09 is intermediate): `RequestMetaObject::new()` then
`missing_required_keys(&ProtocolVersion::V_2025_11_25)` is empty (upstream doc test, lines
507–519; lines 409–411, 521–524; `V_2025_11_25` is `Cow::Borrowed("2025-11-25")`, `model.rs`
line 170, written here as the borrowed literal since the constant is not translated). No
premise. -/
theorem Theorems.meta.RequestMetaObject.missing_required_keys_new_v2025_11_25 :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.new
      rmcp.model.meta.RequestMetaObject.missing_required_keys m
        (.Borrowed (toStr "2025-11-25"))) ⦃ (result : alloc.vec.Vec Str) =>
      result.val = [] ⦄ :=
  rmcp.model.meta.RequestMetaObject.missing_required_keys_new_v2025_11_25

/--
info: 'Theorems.meta.RequestMetaObject.missing_required_keys_new_v2025_11_25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.missing_required_keys_new_v2025_11_25

/-- **Y09 + Y22, doc test** (internal): `RequestMetaObject::new()` then
`missing_required_keys(&ProtocolVersion::V_2026_07_28)` is exactly
`DRAFT_REQUIRED_KEYS.to_vec()`, the protocol-version key then the client-capabilities key
(upstream doc test, lines 507–519; `DRAFT_REQUIRED_KEYS`, lines 403–406; lines 409–411, 521–533;
`V_2026_07_28`, `model.rs` line 169). No premise. -/
theorem Theorems.meta.RequestMetaObject.missing_required_keys_new_v2026_07_28 :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.new
      rmcp.model.meta.RequestMetaObject.missing_required_keys m
        rmcp.model.ProtocolVersion.V_2026_07_28) ⦃ (result : alloc.vec.Vec Str) =>
      result.val.map (·.val) =
        [utf8Bytes protocolVersionKey, utf8Bytes clientCapabilitiesKey] ⦄ :=
  rmcp.model.meta.RequestMetaObject.missing_required_keys_new_v2026_07_28

/--
info: 'Theorems.meta.RequestMetaObject.missing_required_keys_new_v2026_07_28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.missing_required_keys_new_v2026_07_28
