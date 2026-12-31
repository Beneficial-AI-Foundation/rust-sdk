/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal
public import Defs.Bytes
public import Defs.Skill

@[expose] public section

/-!
# Definitions for the `meta.rs` statements (Y01–Y27)

Signed off by the spec owner (Hoang Le Truong) on 2026-11-29 (decision YS1) together with the
statements; drafted by AI (Claude Code, `claude-opus-5-5`) for the specification stage of the
`_meta` helpers (revision 4, after review rounds 1–4). The statements are in
`formal/specs/Specs/Model/Meta.lean` (top-level) and `formal/proofs/Proofs/Internal/Model/Meta.lean`
(internal); the internal-only `knownVersions` and `ProtocolVersionDecodes` are in
`formal/proofs/Proofs/Defs/Meta.lean` (same namespace, decision XS3). Since sign-off, citations
only: the `serde_json` version 1.0.157 and the line ranges of `stringOfValue` and `jsonNumberOfI64`
(pin SJ1, 2026-12-07), the `serde_json` version 1.0.158 (pin SJ2, 2026-12-31), the float rule and
the stated exceptions cited in `formal/docs/TRUSTED_BASE.md` instead of `formal/README.md` (docs
restructure, 2026-11-30), and the `serde_json` dev-dependency below, cited by its upstream line
(owner decision "Fix now, by name" of 2026-12-11).

The vocabulary of the statements Y01–Y27 about `MetaObject`, `RequestMetaObject` and
`NotificationMetaObject` of `crates/rmcp/src/model/meta.rs`: the reserved keys, the lookup of a
key in a `_meta` map, the insertion and `extend` predicates, the size and sortedness premises of a
map, the JSON value each setter stores and the value each getter reads back, and the list of
missing required keys.

**Maps.** A `MetaObject` is a `serde_json::Map<String, Value>` (`JsonObject`, `model.rs` line 45;
`meta.rs` line 247), i.e. a `BTreeMap<String, Value>`, modelled by its entries in iteration order
(`trusted/Rmcp/TypesExternal.lean`, `serde_json::Map`): in Rust ascending by key with distinct keys
(`Defs.Skill.KeysSorted`), an invariant the Lean type does not carry; with the `serde_json` feature
`preserve_order` (off in the translated configuration, `map.rs` lines 38–41) a map is an `IndexMap`
in insertion order and does not meet it. The `Number` mirror models `serde_json` without the feature
`arbitrary_precision`, which rmcp's dev-dependencies enable (`crates/rmcp/Cargo.toml`, line 243 at
upstream `7caec76`) but the translated configuration does not (the translated-configuration probe,
decision YD6). `Defs.Skill.mapLookup` is the first entry with the key, which for sorted entries is
the `BTreeMap` search (`formal/docs/TRUSTED_BASE.md`, stated exceptions of `serde_json`). The
newtypes `RequestMetaObject` and `NotificationMetaObject` (lines 393, 612) are the same map in the
translation.

**Strings.** A Rust `String` is a Lean `String`; a `&str` or `Str` is compared through its UTF-8
bytes (`Defs.utf8Bytes`, the `val` of a `Str`).

**Serde.** The values the setters store and the getters decode are described here from the
`serde` impls at `7caec76` (`model.rs` lines 281–298 `ProtocolVersion`, 349–389
`NumberOrString`, 428–432 `ProgressToken`, 2731–2748 `LoggingLevel`) and `serde_json 1.0.158`
(the `&Value` deserializer and the value serializer), independently of the trusted models of
`meta::prim` in `trusted/Rmcp/FunsExternal.lean`. The derived (de)serializers of
`Implementation` and `ClientCapabilities` appear only as the unopened opaque outcomes
`ExtModel.decodeImplementation`, `ExtModel.decodeClientCapabilities`,
`ExtModel.encodeImplementation`, `ExtModel.encodeClientCapabilities` (review rule "Serde
outcomes", decision YD1).

**Floats.** A JSON float decodes to a `NumberOrString` only through the opaque
`ExtModel.f64IntegralToI64` (`NumberOrStringDecodes`); nothing here inspects an `F64` (the float
rule of `formal/docs/TRUSTED_BASE.md`).

**Line citations.** "upstream" is `crates/rmcp/src/model/meta.rs` at origin/main `7caec76` (the
working tree, unmodified, blob `6a63784`); `model.rs` lines are upstream `7caec76` as well.
-/

namespace Defs.Meta

open Aeneas.Std
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits KeysSorted mapLookup)
open rmcp

/-- A JSON object, `serde_json::Map<String, Value>` (`JsonObject`, `model.rs` line 45); the field
of `MetaObject` (upstream line 247) and, through it, of `RequestMetaObject` (line 393) and
`NotificationMetaObject` (line 612). -/
abbrev JsonObject : Type := serde_json.map.Map String serde_json.value.Value

/-! ## Reserved keys -/

/-- `MetaObject::TRACEPARENT_FIELD` (upstream line 251). -/
def traceparentKey : String := "traceparent"

/-- `MetaObject::TRACESTATE_FIELD` (upstream line 253). -/
def tracestateKey : String := "tracestate"

/-- `MetaObject::BAGGAGE_FIELD` (upstream line 255). -/
def baggageKey : String := "baggage"

/-- `RequestMetaObject::PROGRESS_TOKEN_FIELD` (upstream line 396). -/
def progressTokenKey : String := "progressToken"

/-- `RequestMetaObject::META_KEY_PROTOCOL_VERSION` (upstream line 397). -/
def protocolVersionKey : String := "io.modelcontextprotocol/protocolVersion"

/-- `RequestMetaObject::META_KEY_CLIENT_INFO` (upstream line 398). -/
def clientInfoKey : String := "io.modelcontextprotocol/clientInfo"

/-- `RequestMetaObject::META_KEY_CLIENT_CAPABILITIES` (upstream line 399). -/
def clientCapabilitiesKey : String := "io.modelcontextprotocol/clientCapabilities"

/-- `RequestMetaObject::META_KEY_LOG_LEVEL` (upstream line 400). -/
def logLevelKey : String := "io.modelcontextprotocol/logLevel"

/-- `NotificationMetaObject::META_KEY_SUBSCRIPTION_ID` (upstream line 615). -/
def subscriptionIdKey : String := "io.modelcontextprotocol/subscriptionId"

/-- The text of `ProtocolVersion::V_2026_07_28` (`model.rs` line 169), the bound of
`missing_required_keys` (upstream line 522). -/
def draftVersion : String := "2026-07-28"

/-! ## Maps -/

/-! The lookup `Defs.Skill.mapLookup` (first entry with the key; `Map::get`, `serde_json`
`map.rs` lines 83–89, for sorted entries the only one) and the map invariant
`Defs.Skill.KeysSorted` (strictly ascending keys in the byte order of `String`, the
`BTreeMap` of the translated configuration, `map.rs` lines 38–41; not met with the feature
`preserve_order`, an `IndexMap` in insertion order) are reused from `Defs.Skill`. -/

/-- **The keys of a map are pairwise distinct**, the part of `KeysSorted` that the lookup
characterisation of `extend` needs (every Rust map meets it). -/
def KeysDistinct (m : JsonObject) : Prop :=
  (m.entries.map Prod.fst).Nodup

/-- **Every key of a map fits in a slice** (`Defs.Skill.UsizeFits`: at most `usize::MAX` UTF-8
bytes). A sufficient domain restriction, not an exact one: the model of `Map::get` borrows
(`String::as_bytes`) only the keys it compares, up to the first match, and fails only if one of
those exceeds `usize::MAX` bytes. Every Rust map meets it (a Rust `String` has at most
`isize::MAX` bytes). -/
def KeysFit (m : JsonObject) : Prop :=
  ∀ e ∈ m.entries, UsizeFits e.1

/-- **The string stored under `k`, if any, fits in a slice**, the bound under which the model of
`Value::as_str` (`String::as_str`) does not fail on it. Every Rust `String` meets it. -/
def StringAtFits (m : JsonObject) (k : String) : Prop :=
  ∀ s, mapLookup m k = some (.String s) → UsizeFits s

/-- **`new` is `old` with key `k` set to `v`** (`Map::insert(k, v)`, `serde_json` `map.rs`
lines 137–139, the old value dropped): the lookup of `k` gives `v`, every other lookup is
unchanged, and the result is sorted if `old` is (`Defs.Skill.KeysSorted`; not meaningful with
the `serde_json` feature `preserve_order`, `map.rs` lines 38–41). For sorted maps the lookups
determine the entries. -/
def Inserted (old : JsonObject) (k : String) (v : serde_json.value.Value) (new : JsonObject) :
    Prop :=
  (∀ k', mapLookup new k' = if k' = k then some v else mapLookup old k') ∧
    (KeysSorted old → KeysSorted new)

/-- **`new` is `old` extended by `other`** (`Map::extend`, `serde_json` `map.rs` lines 568–575,
`BTreeMap::extend`: each entry of `other`, in ascending key order, inserted in turn with
`BTreeMap::insert`, so a key of `other` overwrites the value of `old`): if the keys of `other`
are distinct (every Rust map), the lookup of a key of `other` gives its value in `other` and every
other lookup is that of `old`; and the result is sorted if `old` is (whatever `other`;
`Defs.Skill.KeysSorted`, not meaningful with the feature `preserve_order`, `map.rs` lines 38–41).
For sorted maps the lookups determine the entries. -/
def Extended (old other new : JsonObject) : Prop :=
  (KeysDistinct other → ∀ k, mapLookup new k = (mapLookup other k).or (mapLookup old k)) ∧
    (KeysSorted old → KeysSorted new)

/-! ## Strings -/

/-- The string of a JSON string value, `none` for every other value (`Value::as_str`,
`serde_json` `value/mod.rs` lines 519–524). -/
def stringOfValue : serde_json.value.Value → Option String
  | .String s => some s
  | _ => none

/-- The string stored under `k`: `none` if the key is absent or its value is not a JSON string
(`MetaObject::get_str`, upstream lines 263–265). -/
def stringAt (m : JsonObject) (k : String) : Option String :=
  (mapLookup m k).bind stringOfValue

/-! ## `NumberOrString` (progress token, request id) -/

/-- The JSON number `serde_json` builds from an `i64` (`Number::from(i64)`, `number.rs` lines
768–797, without `arbitrary_precision`): `NegInt(i)` for `i < 0`, otherwise `PosInt` of the same
value (the same bits, read as `u64`). Written from that `serde_json` source and checked against
it, not copied from the trusted model (it agrees with `ExtModel.numberOfI64`). -/
def jsonNumberOfI64 (i : I64) : serde_json.number.Number :=
  if i.val < 0 then .negInt i else .posInt ⟨i.bv⟩

/-- **`v` is the JSON value of `t`** (`serde_json::to_value` of `NumberOrString`, `model.rs`
lines 349–359: `Number(n)` serializes as the integer `n`, `jsonNumberOfI64`; `String(s)` as the JSON
string with the bytes of `s`). A relation because a `&str` (`Arc<str>`) is a byte list here; it
determines `v` (UTF-8 encoding is injective) and holds for some `v` exactly when the bytes of a
string token are UTF-8, as for every Rust `Arc<str>`. Written from the cited sources (and
`serde_json` `value/ser.rs` lines 92 and 168, `serialize_i64`, `serialize_str`), not copied from
the trusted model `ExtModel.encodeNumberOrString`. -/
def NumberOrStringEncodes (t : model.NumberOrString) (v : serde_json.value.Value) : Prop :=
  match t with
  | .Number i => v = .Number (jsonNumberOfI64 i)
  | .String s => ∃ str : String, utf8Bytes str = s.data.val ∧ v = .String str

/-- **`r` is the decoding of `v` as a `NumberOrString`** (`NumberOrString::deserialize(v).ok()` for
the `&Value` deserializer, `model.rs` lines 361–389, in its order: `as_i64` (a `PosInt` of at most
`i64::MAX`, or a `NegInt`), else `as_u64` (a larger `PosInt`: error "Number too large for i64", so
`none`), else `as_f64().and_then(integral_f64_to_i64)` (a float: the opaque
`ExtModel.f64IntegralToI64`, float rule; `None` there is the error "Expected an integer"); a JSON
string `s` gives `String(s.into())`; any other value is the error "Expect number or string",
`none`). A relation for the same reason as `NumberOrStringEncodes`; it determines `r`. Written from
`model.rs` lines 361–389 and 394–397 and `serde_json` `number.rs` lines 132–147 (`as_i64`), not
copied from the trusted model `ExtModel.decodeNumberOrString`. -/
def NumberOrStringDecodes (v : serde_json.value.Value) (r : Option model.NumberOrString) : Prop :=
  match v with
  | .Number (.posInt u) =>
    if (u.val : Int) ≤ I64.max then ∃ i : I64, i.val = u.val ∧ r = some (.Number i)
    else r = none
  | .Number (.negInt i) => r = some (.Number i)
  | .Number (.float f) => r = (ExtModel.f64IntegralToI64 f).map model.NumberOrString.Number
  | .String s => ∃ t : Str, t.val = utf8Bytes s ∧ r = some (.String { data := t })
  | _ => r = none

/-! ## `ProtocolVersion` -/

/-- The UTF-8 bytes of a protocol version: `ProtocolVersion::as_str` (`model.rs` lines 213–215,
`&self.0`, the `Deref` of `Cow<'static, str>`), for a borrowed and an owned text. -/
def versionBytes : model.ProtocolVersion → List U8
  | .Borrowed b => b.val
  | .Owned s => utf8Bytes s

/-- **The text of an owned protocol version fits in a slice** (`Defs.Skill.UsizeFits`), the bound
under which the model of `ProtocolVersion::as_str` (`String::borrow` of the owned `String`) does
not fail. Every Rust `String` meets it; a borrowed version needs nothing. -/
def VersionFits (pv : model.ProtocolVersion) : Prop :=
  ∀ s, pv = .Owned s → UsizeFits s

/-! ## `LoggingLevel` -/

/-- The JSON name of a log level: the variant name in lower case
(`#[serde(rename_all = "lowercase")]`, `model.rs` lines 2731–2748: the derived names are the
variant names lowercased). Written from that source, not copied from `ExtModel.loggingLevelName`. -/
def logLevelName : model.LoggingLevel → String
  | .Debug => "debug"
  | .Info => "info"
  | .Notice => "notice"
  | .Warning => "warning"
  | .Error => "error"
  | .Critical => "critical"
  | .Alert => "alert"
  | .Emergency => "emergency"

/-- The log level whose JSON name is `s`, if any (exact, case-sensitive match of the derived
variant identifier's `visit_str`, `model.rs` lines 2731–2748). Written from that source, not
copied from `ExtModel.loggingLevelOfName`. -/
def logLevelOfName (s : String) : Option model.LoggingLevel :=
  [.Debug, .Info, .Notice, .Warning, .Error, .Critical, .Alert, .Emergency].find?
    fun l => logLevelName l == s

/-- **The decoding of `v` as a `LoggingLevel`** (`LoggingLevel::deserialize(v).ok()`, the derived
enum impl on the `&Value` deserializer, `serde_json` `value/de.rs` lines 857–877
`deserialize_enum`): a JSON string names the variant; an object with exactly one entry
`(name, payload)` (lines 770–800) names it too, and a unit variant then accepts only the payload
`null` (lines 1066–1071 `unit_variant`, 953–960 `deserialize_unit`); every other value (another
name or case, an object with zero or several entries or a non-null payload, a number, `null`, a
boolean, an array) is an error, `none`. Written from the cited `serde_json` source and
`model.rs` lines 2731–2748, not copied from the trusted model of `prim::decode_logging_level`. -/
def logLevelOfValue : serde_json.value.Value → Option model.LoggingLevel
  | .String s => logLevelOfName s
  | .Object m =>
    match m.entries with
    | [(k, .Null)] => logLevelOfName k
    | _ => none
  | _ => none

/-! ## `missing_required_keys` -/

/-- **The required keys missing from `m` for a protocol version with the bytes `version`**
(`RequestMetaObject::missing_required_keys`, upstream lines 521–533): none if `version` is less than
`"2026-07-28"` in the byte order of `str` (line 522, `as_str() < as_str()`, lexicographic on the
UTF-8 bytes; S1: `"draft"` is not less, so the keys are checked, `"1.0"` is less, so none is
listed); otherwise, in this order, the protocol-version key if no JSON string is stored under it
(lines 526–528: `protocol_version()` is `None` exactly then; `model.rs` lines 281–298; S2: a stored
`""` counts as present, and the stored version is not compared with `version`) and the
client-capabilities key if the value stored under it is absent or does not decode (lines 529–531,
the opaque `ExtModel.decodeClientCapabilities`, unopened). -/
def missingRequiredKeys (m : JsonObject) (version : List U8) : List String :=
  if version < utf8Bytes draftVersion then []
  else
    (if (stringAt m protocolVersionKey).isNone then [protocolVersionKey] else []) ++
      (if ((mapLookup m clientCapabilitiesKey).bind ExtModel.decodeClientCapabilities).isNone then
        [clientCapabilitiesKey] else [])

end Defs.Meta
