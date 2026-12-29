/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Model.Meta.MetaObject
import Proofs.Model.Meta.RequestMetaObject
import Proofs.Model.Meta.NotificationMetaObject

@[expose] public section

/-!
# Public API of `crates/rmcp/src/model/meta.rs`: top-level functions

This file states only the **top-level** public functions of `meta.rs`: those that no other verified
function calls (human decision 2026-11-28). Of the 27 targets Y01–Y27 (the `pub` methods of
`MetaObject`, `RequestMetaObject` and `NotificationMetaObject`), 18 are top-level. The nine public
functions that another verified function calls are verified too: Y01 `MetaObject::new` (called by
RP23 `SubscriptionsListenResultMeta::new` of `model.rs`, decision RPD5), Y08 `MetaObject::extend`,
Y09 `RequestMetaObject::new`, Y13 `set_progress_token`, Y14 `protocol_version`, Y15
`set_protocol_version`, Y17 `set_client_info`, Y18 `client_capabilities` and Y19
`set_client_capabilities`. Their statements and the eight compositions that involve them are in
`formal/proofs/Proofs/Internal/Model/Meta.lean`. The theorem docstrings below are unchanged
signed-off text; in this module docstring the `serde_json` dev-dependency is cited by its upstream
lines (owner decision "Fix now, by name" of 2026-12-11; citation only).

One row per theorem below; the theorem is `Theorems.meta.<Statement>` without `_spec`.

| ID | Function | Statement | Guarantee | Premises | Class |
|---|---|---|---|---|---|
| Y02 | `MetaObject::get_traceparent` | `MetaObject.get_traceparent_spec` | the bytes of the JSON string stored under `traceparent`, else `None` | (K), (V) | top-level |
| Y03 | `MetaObject::set_traceparent` | `MetaObject.set_traceparent_spec` | `traceparent` set to `String(value.into())`, other keys unchanged | caller code | top-level |
| Y04 | `MetaObject::get_tracestate` | `MetaObject.get_tracestate_spec` | as Y02 for `tracestate` | (K), (V) | top-level |
| Y05 | `MetaObject::set_tracestate` | `MetaObject.set_tracestate_spec` | as Y03 for `tracestate` | caller code | top-level |
| Y06 | `MetaObject::get_baggage` | `MetaObject.get_baggage_spec` | as Y02 for `baggage` | (K), (V) | top-level |
| Y07 | `MetaObject::set_baggage` | `MetaObject.set_baggage_spec` | as Y03 for `baggage` | caller code | top-level |
| Y10 | `RequestMetaObject::with_progress_token` | `RequestMetaObject.with_progress_token_spec` | the one entry `progressToken` ↦ the JSON value of `token` | (U) | top-level |
| Y11 | `RequestMetaObject::with_client_context` | `RequestMetaObject.with_client_context_spec` | exactly the three entries capabilities, info, version (sorted), with the encoded values and the version's text | (U), (P) | top-level |
| Y12 | `RequestMetaObject::get_progress_token` | `RequestMetaObject.get_progress_token_spec` | `None` if absent, else the `NumberOrString` decoding of the stored value (S5) | (K), (V) | top-level |
| Y16 | `RequestMetaObject::client_info` | `RequestMetaObject.client_info_spec` | `decodeImplementation` of the stored value (unopened), `None` if absent | (K) | top-level |
| Y20 | `RequestMetaObject::log_level` | `RequestMetaObject.log_level_spec` | `None` if absent, else the `LoggingLevel` decoding (S4) | (K) | top-level |
| Y21 | `RequestMetaObject::set_log_level` | `RequestMetaObject.set_log_level_spec` | the log-level key set to the JSON string of the lowercase name | none | top-level |
| Y22 | `RequestMetaObject::missing_required_keys` | `RequestMetaObject.missing_required_keys_spec` | `missingRequiredKeys` (S1, S2, S3) | (K), (P) | top-level |
| Y23 | `RequestMetaObject::extend` | `RequestMetaObject.extend_spec` | as Y08 | none | top-level |
| Y24 | `NotificationMetaObject::new` | `NotificationMetaObject.new_spec` | the empty map | none | top-level |
| Y25 | `NotificationMetaObject::subscription_id` | `NotificationMetaObject.subscription_id_spec` | as Y12 for the subscription-id key (S5) | (K), (V) | top-level |
| Y26 | `NotificationMetaObject::set_subscription_id` | `NotificationMetaObject.set_subscription_id_spec` | as Y13 for the subscription-id key | (U) | top-level |
| Y27 | `NotificationMetaObject::extend` | `NotificationMetaObject.extend_spec` | as Y08 | none | top-level |
| Y03+Y02 | set, then get `traceparent` | `MetaObject.get_traceparent_set_traceparent` | reads back the bytes of `value.into()` | caller code, (K), (V) | top-level composition |
| Y05+Y04 | set, then get `tracestate` | `MetaObject.get_tracestate_set_tracestate` | as above | caller code, (K), (V) | top-level composition |
| Y07+Y06 | set, then get `baggage` | `MetaObject.get_baggage_set_baggage` | as above | caller code, (K), (V) | top-level composition |
| Y10+Y12 | `with_progress_token`, then get | `RequestMetaObject.get_progress_token_with_progress_token` | `Some(token)` | (U) | top-level composition |
| Y11+Y16 | `with_client_context`, then `client_info` | `RequestMetaObject.client_info_with_client_context` | `decodeImplementation (encodeImplementation client_info)` (unopened) | (U), (P) | top-level composition |
| Y11+Y22 | `with_client_context`, then `missing_required_keys` | `RequestMetaObject.missing_required_keys_with_client_context` | never the version key (S2); the capabilities key iff its round trip is `None` | (U), (P) | top-level composition |
| Y21+Y20 | `set_log_level`, then `log_level` | `RequestMetaObject.log_level_set_log_level` | `Some(log_level)` | (K) | top-level composition |
| Y26+Y25 | `set_subscription_id`, then get | `NotificationMetaObject.subscription_id_set_subscription_id` | `Some(subscription_id)` | (K), (U) | top-level composition |
| Y24+Y25 | `NotificationMetaObject::new`, then `subscription_id` | `NotificationMetaObject.subscription_id_new` | `None` (doc test) | none | top-level composition |

So 18 top-level targets and the 9 compositions of top-level functions: 27 statements. The other 17
are in the internal file.

## Scope and placement (top-level rule, `formal/specs/README.md`)

A target is **top-level** if no other target calls it (computed from the bodies in
`Rmcp/Funs.lean`), otherwise **intermediate**. Intermediate: Y08 `MetaObject::extend` (called by
Y23, Y27), Y09 `RequestMetaObject::new` (Y10, Y11), Y13 `set_progress_token` (Y10), Y14
`protocol_version` and Y18 `client_capabilities` (Y22), Y15 `set_protocol_version`, Y17
`set_client_info` and Y19 `set_client_capabilities` (Y11), and Y01 `MetaObject::new` (RP23
`SubscriptionsListenResultMeta::new` of `model.rs`): 9 statements and the 8 compositions that
involve one of them go to `proofs/Proofs/Internal/Model/Meta.lean`. Top-level (no target calls them;
the `RequestParamsMeta` default methods and the `GetMeta` impls that call some of them are not
targets): Y02–Y07, Y10–Y12, Y16, Y20–Y27: 18 statements and 9 compositions of top-level functions go
to `Specs/Model/Meta.lean`. Y01 `MetaObject::new` is called by no `meta.rs` target
(`RequestMetaObject::new` and `NotificationMetaObject::new` use the derived `Default`, upstream
lines 390, 609, translated as `MetaObject::default`) but by RP23
`SubscriptionsListenResultMeta::new` of `model.rs` (`Rmcp/Funs.lean` with sha256 `06c978d7…`, line
10615; decision RPD5, 2026-12-04), so it became intermediate and its statement moved unchanged to
the internal file (its docstring still reads "Y01, top-level", as signed off).

## What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). None of the targets returns a Rust `Result`; the
only failures of the models are the size and UTF-8 cases that the premises exclude (listed in each
docstring) and a failing caller `Into` conversion (caller code, premise `h_value_into`). The UTF-8
premises (U) and the size premises (V), (P) are exact; the key-size premise (K) is only sufficient
(a domain restriction met by every Rust map, see "Premises"). Every postcondition determines the
result (for Y08, Y23, Y27 only when `other` has distinct keys, as every Rust map does; for a map:
through the lookups, which determine the entries of a sorted map; `new`, `with_progress_token` and
`with_client_context` give the entries).

**Rust tests.** The unit tests of `mod tests` of `meta.rs` (upstream lines 721–862) and its doc
tests that the statements cover: `trace_context_round_trip` (lines 743–751; Y01, Y03, Y05, Y07, Y02,
Y04, Y06, through the frame clause of `Inserted`), `absent_field_is_none` (754–759; Y01, Y02, Y04,
Y06), `non_string_value_is_none` (762–767; Y02), `request_meta_derefs_to_general_helpers` (778–787;
Y09, Y03, Y02, Y13+Y12), the `subscription_id` tests `returns_none_when_absent`,
`round_trips_number_id`, `round_trips_string_id` (793–813; Y24+Y25, Y26+Y25), the
`missing_required_keys` tests `is_empty_for_pre_draft_protocols` (820–826) and
`lists_all_draft_keys_for_empty_meta` (829–835; the two Y09+Y22 doc-test compositions), the
protocol-version half of `treats_malformed_values_as_missing` (838–848; Y22, a number is not a
string), and the three doc tests (traceparent, lines 281–288; `missing_required_keys`, 507–519;
`subscription_id`, 632–637). Not covered: `trait_setter_inserts_meta_when_absent` (770–775;
`RequestParamsMeta` is not a target); the client-capabilities half of
`treats_malformed_values_as_missing` (it needs `decodeClientCapabilities .Null = none`, opaque under
decision YD1); and the capabilities half of `is_empty_when_draft_keys_are_present` (851–860; it
needs the round trip of `ClientCapabilities::default()` as a premise; the matching composition is
`missing_required_keys_with_client_context`, which states the result with the round trip unopened).
These unit and doc tests run with the `serde_json` feature `arbitrary_precision` (the `serde_json`
dev-dependency of `crates/rmcp/Cargo.toml`, lines 241–243 at upstream `7caec76`; dev-dependency
feature unification), so they check the same inputs in another serde configuration; the evidence for
the translated configuration is the probe `formal/trusted/evidence/meta-probe/` (run by
`patched-tests.yml`).

## Premises (caller must ensure)

* **caller code** (`h_value_into`): the caller's `Into<String>` conversion returns the string the
  hypothesis names (as the elicitation precedent; side effects not described).
* **(K)** `KeysFit self`: every key has at most `usize::MAX` UTF-8 bytes. A sufficient domain
  restriction, not exact: the model of `Map::get` borrows (`String::as_bytes`) only the keys it
  compares, up to the first match, and Y22 below the version bound reads no key. Every Rust map
  meets it (a Rust `String` has at most `isize::MAX` bytes). Only for targets that read the map.
* **(V)** `StringAtFits self key`: the JSON string stored under the key read, if any, has at most
  `usize::MAX` bytes (`Value::as_str`, and `String::as_str` in `NumberOrString::deserialize`);
  every Rust `String` meets it.
* **(U)** UTF-8 of a `&str` carried by an argument (review rule (ii)(a) of `ExtModel.IsUtf8`): the
  `Arc<str>` of a string token or request id, the `&'static str` of a borrowed protocol version.
  Exact: `str::to_owned`/`to_string` of non-UTF-8 bytes fails in the model; every Rust `str` is
  UTF-8.
* **(P)** `VersionFits`: the text of an owned protocol version has at most `usize::MAX` bytes
  (`ProtocolVersion::as_str`, `String::borrow`); every Rust `String` meets it.
* No sortedness premise: lookups and insertions hold for any entry list (decision XS1 precedent);
  sortedness appears only as "sorted before → sorted after" inside `Inserted` and `Extended`, and
  the lookup clause of `Extended` assumes only `KeysDistinct other` (implied by `KeysSorted`).

## Not covered

Allocation failure; the `serde_json` feature `preserve_order` (off in the translated configuration,
`map.rs` lines 38–41; with it a map is an `IndexMap` in insertion order, the `KeysSorted` clauses do
not apply and `extend`/`insert` keep insertion order); a stack overflow of the recursive
(de)serializers or of dropping a deeply nested `Value` (stated exceptions of `serde_json`,
`formal/docs/TRUSTED_BASE.md`); the `Map::get` model is a first-match lookup, equal to the
`BTreeMap` search for sorted maps only (stated exception); the `serde_json` feature
`arbitrary_precision` (not in the translated configuration, decision YD6); caller `Into` side
effects.

## Recorded behaviours S1–S5 (not bugs; decision YS2)

Classified on 2026-11-29 (decision YS2) as recorded behaviours, not bugs: they do not contradict the
documentation of `missing_required_keys`. Stated exactly, as decision YD4 required.

* **S1** (version compared as strings): `missing_required_keys_spec` (Y22) through
  `Defs.Meta.missingRequiredKeys`, whose test is `versionBytes protocol_version < utf8Bytes
  "2026-07-28"`, the lexicographic byte order (upstream line 522). So a non-date version string is
  ordered by its bytes: e.g. `"draft"` and `"2026-7-1"` are not less (keys required), `"1.0"` and
  `""` are less (nothing required). Also `missing_required_keys_with_client_context`.
* **S2** (the stored protocol version is never compared with the argument; `""` counts as
  present): `missing_required_keys_spec` (Y22: the version key is missing iff no JSON *string* is
  stored under it, `stringAt … = none`, whatever the string and whatever the argument),
  `protocol_version_spec` (Y14: every JSON string decodes, `ProtocolVersionDecodes`, `""` to
  `Cow::Owned("")`), and `missing_required_keys_with_client_context` (after `with_client_context
  pv …`, the version key is never missing, for any `pv'` passed to `missing_required_keys`).
* **S3** (serde array forms / unknown fields of `ClientCapabilities` count as present): only
  through the opaque `ExtModel.decodeClientCapabilities`, unopened, in `missing_required_keys_spec`
  (Y22), `client_capabilities_spec` (Y18) and `missing_required_keys_with_client_context`. The
  model does not say which values decode; that an array or an object with unknown fields decodes
  could enter only as an explicit domain-fact premise ("Serde outcomes" rule). No statement here
  takes one.
* **S4** (`logLevel` object form `{"debug": null}` decodes to `Some(Debug)`): `log_level_spec`
  (Y20) through `Defs.Meta.logLevelOfValue`, whose `Object` clause accepts exactly a one-entry
  object whose payload is `null`.
* **S5** (float progress tokens / request ids): `get_progress_token_spec` (Y12) and
  `subscription_id_spec` (Y25) through `Defs.Meta.NumberOrStringDecodes`, whose float clause
  concludes only `r = (ExtModel.f64IntegralToI64 f).map NumberOrString.Number` (float rule).

## Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.meta.<Type>.<function>` (compositions
keep the name of their statement), proved by its spec theorem in
`formal/proofs/Proofs/Model/Meta/{MetaObject,RequestMetaObject,NotificationMetaObject}.lean`
(function spec theorems `rmcp.model.meta.<Type>.<function>_spec`, compositions
`rmcp.model.meta.<Type>.<statement>`; with the lemmas of `Proofs.Model.Meta.Common` and the
external-model laws of `Proofs.External.Meta`), and followed by the assumptions its proof depends
on, checked by `#print axioms` under `#guard_msgs`. The restated text is that of the signed-off
statements (where the longer `Theorems` name pushes the first line over 100 characters, the
binders continue on the next line; the text is otherwise unchanged).

*Sign-off.* The 44 statements (27 in `formal/specs/Specs/Model/Meta.lean`, 17 in
`formal/proofs/Proofs/Internal/Model/Meta.lean`) and the definitions `Defs.Meta` (both files):
signed off by the spec owner (Hoang Le Truong) on 2026-11-29 (decision YS1); drafted by AI (Claude
Code, `claude-opus-5-5`), specification stage revision 4 (after review rounds 1–4).

*Linkage.* Y01, Y09, Y24 are `ORIGINAL`; the other 24 targets are `patch-09` (hunks prim, M1–M6
of `formal/trusted/patches/09-meta.patch`).

*Translated configuration* (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan
Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan Section 1). Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 `nightly-2026.12.08-0a8562f`, until 2026-12-11
`nightly-2026.11.28-b434e6e`, until 2026-11-29 `nightly-2026.11.24-fb44cb4`). The translation
(`f7cddfd`) is of upstream origin/main `7caec76` with translation patches 01–09 applied in order
(`scripts/apply-patches.sh`).

*Line citations.* "upstream line" is `crates/rmcp/src/model/meta.rs` at `7caec76` (the working
tree, unmodified); `model.rs` lines are upstream as well.

*Definitions:* `Defs.Meta` in `formal/specs/Defs/Meta.lean` and `Defs.Skill` (`mapLookup`,
`KeysSorted`, `UsizeFits`), except the internal-only `knownVersions` and `ProtocolVersionDecodes`
(Y14 and its compositions), which are in `formal/proofs/Proofs/Defs/Meta.lean` (same namespace;
decision XS3).

*Not translated, not specified:* the traits `GetMeta`, `GetExtensions` and `RequestParamsMeta`
(with its default methods) and their impls, including those that `variant_extension!` generates;
the `Deref`, `DerefMut` and `From` impls of the three newtypes; the `schemars::JsonSchema` impl and
the derived `serde` impls; `JsonRpcMessage::insert_extension` (upstream lines 700–719) and the
`pub(crate)` `RequestMetaObject::static_empty` and `NotificationMetaObject::static_empty` (lines
433–436, 622–625), excluded by decision YD3. *Translated, specified only through the statements:*
the private helpers `get_str`, `set_str`, `decode_value`, `insert_serialized` and the derived
`Default` impls (reached through the targets), and the functions of `meta::prim` (patch 09)
through their models in `trusted/Rmcp/FunsExternal.lean`.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits KeysSorted mapLookup)
open Defs.Meta
open rmcp
open rmcp.model.meta (MetaObject RequestMetaObject NotificationMetaObject)

/-! ## `MetaObject` -/

/-- **Spec theorem for `rmcp::model::meta::MetaObject::get_traceparent`** (Y02, top-level)

The bytes of the JSON string stored under `"traceparent"`; `None` if the key is absent or its
value is not a JSON string (`self.get_str(Self::TRACEPARENT_FIELD)`, upstream lines 274–276;
`get_str`, lines 263–265: `self.0.get(field).and_then(Value::as_str)`). Premises (K) and (V) (the
model of `Map::get` borrows the keys, `Value::as_str` the stored string). -/
theorem Theorems.meta.MetaObject.get_traceparent (self : MetaObject) (h_keys : KeysFit self)
    (h_value : StringAtFits self traceparentKey) :
    rmcp.model.meta.MetaObject.get_traceparent self ⦃ (result : Option Str) =>
      result.map (·.val) = (stringAt self traceparentKey).map utf8Bytes ⦄ :=
  rmcp.model.meta.MetaObject.get_traceparent_spec self h_keys h_value

/--
info: 'Theorems.meta.MetaObject.get_traceparent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.get_traceparent

/-- **Spec theorem for `rmcp::model::meta::MetaObject::set_traceparent`** (Y03, top-level)

`"traceparent"` set to the JSON string `s = value.into()`, every other key unchanged, sorted if
`self` was (`self.set_str(Self::TRACEPARENT_FIELD, value)`, upstream lines 290–292; `set_str`,
lines 268–271: `self.0.insert(field.to_string(), Value::String(value.into()))`). Premise: the
caller's conversion returns `s` (caller code). -/
theorem Theorems.meta.MetaObject.set_traceparent
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : MetaObject) (value : T0) (s : String)
    (h_value_into : coreconvertIntoT0StringInst.into value = ok s) :
    rmcp.model.meta.MetaObject.set_traceparent coreconvertIntoT0StringInst self value ⦃
      (result : MetaObject) =>
      Inserted self traceparentKey (.String s) result ⦄ :=
  rmcp.model.meta.MetaObject.set_traceparent_spec coreconvertIntoT0StringInst self value s
    h_value_into

/--
info: 'Theorems.meta.MetaObject.set_traceparent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.set_traceparent

/-- **Spec theorem for `rmcp::model::meta::MetaObject::get_tracestate`** (Y04, top-level)

As Y02 for `"tracestate"` (upstream lines 295–297; `get_str`, lines 263–265). Premises (K),
(V). -/
theorem Theorems.meta.MetaObject.get_tracestate (self : MetaObject) (h_keys : KeysFit self)
    (h_value : StringAtFits self tracestateKey) :
    rmcp.model.meta.MetaObject.get_tracestate self ⦃ (result : Option Str) =>
      result.map (·.val) = (stringAt self tracestateKey).map utf8Bytes ⦄ :=
  rmcp.model.meta.MetaObject.get_tracestate_spec self h_keys h_value

/--
info: 'Theorems.meta.MetaObject.get_tracestate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.get_tracestate

/-- **Spec theorem for `rmcp::model::meta::MetaObject::set_tracestate`** (Y05, top-level)

As Y03 for `"tracestate"` (upstream lines 300–302; `set_str`, lines 268–271). Premise: caller
code. -/
theorem Theorems.meta.MetaObject.set_tracestate
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : MetaObject) (value : T0) (s : String)
    (h_value_into : coreconvertIntoT0StringInst.into value = ok s) :
    rmcp.model.meta.MetaObject.set_tracestate coreconvertIntoT0StringInst self value ⦃
      (result : MetaObject) =>
      Inserted self tracestateKey (.String s) result ⦄ :=
  rmcp.model.meta.MetaObject.set_tracestate_spec coreconvertIntoT0StringInst self value s
    h_value_into

/--
info: 'Theorems.meta.MetaObject.set_tracestate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.set_tracestate

/-- **Spec theorem for `rmcp::model::meta::MetaObject::get_baggage`** (Y06, top-level)

As Y02 for `"baggage"` (upstream lines 305–307; `get_str`, lines 263–265). Premises (K), (V). -/
theorem Theorems.meta.MetaObject.get_baggage (self : MetaObject) (h_keys : KeysFit self)
    (h_value : StringAtFits self baggageKey) :
    rmcp.model.meta.MetaObject.get_baggage self ⦃ (result : Option Str) =>
      result.map (·.val) = (stringAt self baggageKey).map utf8Bytes ⦄ :=
  rmcp.model.meta.MetaObject.get_baggage_spec self h_keys h_value

/--
info: 'Theorems.meta.MetaObject.get_baggage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.get_baggage

/-- **Spec theorem for `rmcp::model::meta::MetaObject::set_baggage`** (Y07, top-level)

As Y03 for `"baggage"` (upstream lines 310–312; `set_str`, lines 268–271). Premise: caller
code. -/
theorem Theorems.meta.MetaObject.set_baggage
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : MetaObject) (value : T0) (s : String)
    (h_value_into : coreconvertIntoT0StringInst.into value = ok s) :
    rmcp.model.meta.MetaObject.set_baggage coreconvertIntoT0StringInst self value ⦃
      (result : MetaObject) =>
      Inserted self baggageKey (.String s) result ⦄ :=
  rmcp.model.meta.MetaObject.set_baggage_spec coreconvertIntoT0StringInst self value s h_value_into

/--
info: 'Theorems.meta.MetaObject.set_baggage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.set_baggage

/-! ## `RequestMetaObject` -/

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::with_progress_token`** (Y10,
top-level)

The map with the one entry `"progressToken"` ↦ the JSON value of `token` (an integer for
`Number(n)`, the JSON string of the bytes for `String(s)`; `NumberOrStringEncodes`)
(`Self::new()` then `set_progress_token(token)`, upstream lines 414–418; lines 409–411, 444–446;
`insert_serialized`, lines 326–333: `serde_json::to_value(value).expect(..)` then
`insert(key.to_string(), value)`; `Serialize for NumberOrString`, `model.rs` lines 349–359; the
`ProgressToken` newtype is `#[serde(transparent)]`, `model.rs` lines 428–432). The `expect` never
panics. Premise (U): the bytes of a string token are UTF-8. -/
theorem Theorems.meta.RequestMetaObject.with_progress_token (token : model.ProgressToken)
    (h_token : ∀ s, token = .String s → ExtModel.IsUtf8 s.data.val) :
    rmcp.model.meta.RequestMetaObject.with_progress_token token ⦃
      (result : RequestMetaObject) =>
      ∃ v, NumberOrStringEncodes token v ∧ result.entries = [(progressTokenKey, v)] ⦄ :=
  rmcp.model.meta.RequestMetaObject.with_progress_token_spec token h_token

/--
info: 'Theorems.meta.RequestMetaObject.with_progress_token' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.with_progress_token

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
theorem Theorems.meta.RequestMetaObject.with_client_context
    (protocol_version : model.ProtocolVersion)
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
            (protocolVersionKey, .String t)] ⦄ :=
  rmcp.model.meta.RequestMetaObject.with_client_context_spec protocol_version client_info
    client_capabilities h_version_utf8 h_version_fits

/--
info: 'Theorems.meta.RequestMetaObject.with_client_context' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.with_client_context

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::get_progress_token`** (Y12,
top-level)

`None` if `"progressToken"` is absent; otherwise the decoding of the stored value as a
`NumberOrString` (`NumberOrStringDecodes`: an integer in `i64` range, a JSON string, a float only
through the opaque `f64IntegralToI64` (S5); anything else `None`)
(`self.0.decode_value(Self::PROGRESS_TOKEN_FIELD)`, upstream lines 439–441; `decode_value`, lines
319–324: `self.0.get(key).and_then(|value| T::deserialize(value).ok())`; `NumberOrString::
deserialize`, `model.rs` lines 361–389, transparent `ProgressToken`, lines 428–432). Premises
(K), (V). -/
theorem Theorems.meta.RequestMetaObject.get_progress_token
    (self : RequestMetaObject) (h_keys : KeysFit self)
    (h_value : StringAtFits self progressTokenKey) :
    rmcp.model.meta.RequestMetaObject.get_progress_token self ⦃
      (result : Option model.ProgressToken) =>
      match mapLookup self progressTokenKey with
      | none => result = none
      | some v => NumberOrStringDecodes v result ⦄ :=
  rmcp.model.meta.RequestMetaObject.get_progress_token_spec self h_keys h_value

/--
info: 'Theorems.meta.RequestMetaObject.get_progress_token' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.get_progress_token

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::client_info`** (Y16, top-level)

`None` if `"io.modelcontextprotocol/clientInfo"` is absent; otherwise the opaque outcome
`ExtModel.decodeImplementation v` of the stored value `v`, unopened
(`self.0.decode_value(Self::META_KEY_CLIENT_INFO)`, upstream lines 462–464; `decode_value`, lines
319–324; the derived `Deserialize` of `Implementation`, `model.rs` line 1685; "Serde outcomes"
rule). Premise (K). -/
theorem Theorems.meta.RequestMetaObject.client_info
    (self : RequestMetaObject) (h_keys : KeysFit self) :
    rmcp.model.meta.RequestMetaObject.client_info self ⦃
      (result : Option model.Implementation) =>
      result = (mapLookup self clientInfoKey).bind ExtModel.decodeImplementation ⦄ :=
  rmcp.model.meta.RequestMetaObject.client_info_spec self h_keys

/--
info: 'Theorems.meta.RequestMetaObject.client_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.client_info

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::log_level`** (Y20, top-level)

`None` if `"io.modelcontextprotocol/logLevel"` is absent; otherwise the decoding of the stored
value as a `LoggingLevel` (`logLevelOfValue`: a JSON string with a lowercase variant name, or
a one-entry object `{name: null}` (S4); anything else `None`)
(`self.0.decode_value(Self::META_KEY_LOG_LEVEL)`, upstream lines 484–486; `decode_value`, lines
319–324; the derived `Deserialize`, `model.rs` lines 2731–2748). Premise (K). -/
theorem Theorems.meta.RequestMetaObject.log_level
    (self : RequestMetaObject) (h_keys : KeysFit self) :
    rmcp.model.meta.RequestMetaObject.log_level self ⦃
      (result : Option model.LoggingLevel) =>
      result = (mapLookup self logLevelKey).bind logLevelOfValue ⦄ :=
  rmcp.model.meta.RequestMetaObject.log_level_spec self h_keys

/--
info: 'Theorems.meta.RequestMetaObject.log_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.log_level

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::set_log_level`** (Y21, top-level)

`"io.modelcontextprotocol/logLevel"` set to the JSON string of the lowercase variant name, every
other key unchanged, sorted if `self` was (upstream lines 489–492; `insert_serialized`, lines
326–333; the derived `Serialize` of a unit variant is `serialize_unit_variant`, i.e. the string of
the renamed name, `model.rs` lines 2731–2748, `serde_json` `value/ser.rs` lines 188–195). No
premise. -/
theorem Theorems.meta.RequestMetaObject.set_log_level
    (self : RequestMetaObject) (log_level : model.LoggingLevel) :
    rmcp.model.meta.RequestMetaObject.set_log_level self log_level ⦃
      (result : RequestMetaObject) =>
      Inserted self logLevelKey (.String (logLevelName log_level)) result ⦄ :=
  rmcp.model.meta.RequestMetaObject.set_log_level_spec self log_level

/--
info: 'Theorems.meta.RequestMetaObject.set_log_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.set_log_level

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
theorem Theorems.meta.RequestMetaObject.missing_required_keys (self : RequestMetaObject)
    (protocol_version : model.ProtocolVersion) (h_keys : KeysFit self)
    (h_version_fits : VersionFits protocol_version) :
    rmcp.model.meta.RequestMetaObject.missing_required_keys self protocol_version ⦃
      (result : alloc.vec.Vec Str) =>
      result.val.map (·.val) =
        (missingRequiredKeys self (versionBytes protocol_version)).map utf8Bytes ⦄ :=
  rmcp.model.meta.RequestMetaObject.missing_required_keys_spec self protocol_version h_keys
    h_version_fits

/--
info: 'Theorems.meta.RequestMetaObject.missing_required_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.missing_required_keys

/-- **Spec theorem for `rmcp::model::meta::RequestMetaObject::extend`** (Y23, top-level)

As Y08 (`self.0.extend(other.0)`, upstream lines 536–538, which calls `MetaObject::extend`,
lines 315–317). No premise. -/
theorem Theorems.meta.RequestMetaObject.extend (self other : RequestMetaObject) :
    rmcp.model.meta.RequestMetaObject.extend self other ⦃ (result : RequestMetaObject) =>
      Extended self other result ⦄ :=
  rmcp.model.meta.RequestMetaObject.extend_spec self other

/--
info: 'Theorems.meta.RequestMetaObject.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.extend

/-! ## `NotificationMetaObject` -/

/-- **Spec theorem for `rmcp::model::meta::NotificationMetaObject::new`** (Y24, top-level)

The empty map (`Self::default()`, upstream lines 618–620; the derived `Default`, line 609).
Never fails. No premise. -/
theorem Theorems.meta.NotificationMetaObject.new :
    rmcp.model.meta.NotificationMetaObject.new ⦃ (result : NotificationMetaObject) =>
      result.entries = [] ⦄ :=
  rmcp.model.meta.NotificationMetaObject.new_spec

/--
info: 'Theorems.meta.NotificationMetaObject.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.NotificationMetaObject.new

/-- **Spec theorem for `rmcp::model::meta::NotificationMetaObject::subscription_id`** (Y25,
top-level)

As Y12 for `"io.modelcontextprotocol/subscriptionId"` (`RequestId` is `NumberOrString`,
`model.rs` line 422) (`self.0.decode_value(Self::META_KEY_SUBSCRIPTION_ID)`, upstream lines
639–641; `decode_value`, lines 319–324; `model.rs` lines 361–389; S5). Premises (K), (V). -/
theorem Theorems.meta.NotificationMetaObject.subscription_id
    (self : NotificationMetaObject) (h_keys : KeysFit self)
    (h_value : StringAtFits self subscriptionIdKey) :
    rmcp.model.meta.NotificationMetaObject.subscription_id self ⦃
      (result : Option model.NumberOrString) =>
      match mapLookup self subscriptionIdKey with
      | none => result = none
      | some v => NumberOrStringDecodes v result ⦄ :=
  rmcp.model.meta.NotificationMetaObject.subscription_id_spec self h_keys h_value

/--
info: 'Theorems.meta.NotificationMetaObject.subscription_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.NotificationMetaObject.subscription_id

/-- **Spec theorem for `rmcp::model::meta::NotificationMetaObject::set_subscription_id`** (Y26,
top-level)

As Y13 for `"io.modelcontextprotocol/subscriptionId"`
(`self.0.insert_serialized(Self::META_KEY_SUBSCRIPTION_ID, subscription_id)`, upstream lines
644–647; `insert_serialized`, lines 326–333; `model.rs` lines 349–359). Premise (U). -/
theorem Theorems.meta.NotificationMetaObject.set_subscription_id (self : NotificationMetaObject)
    (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    rmcp.model.meta.NotificationMetaObject.set_subscription_id self subscription_id ⦃
      (result : NotificationMetaObject) =>
      ∃ v, NumberOrStringEncodes subscription_id v ∧
        Inserted self subscriptionIdKey v result ⦄ :=
  rmcp.model.meta.NotificationMetaObject.set_subscription_id_spec self subscription_id h_id

/--
info: 'Theorems.meta.NotificationMetaObject.set_subscription_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.NotificationMetaObject.set_subscription_id

/-- **Spec theorem for `rmcp::model::meta::NotificationMetaObject::extend`** (Y27, top-level)

As Y08 (`self.0.extend(other.0)`, upstream lines 650–652). No premise. -/
theorem Theorems.meta.NotificationMetaObject.extend (self other : NotificationMetaObject) :
    rmcp.model.meta.NotificationMetaObject.extend self other ⦃
      (result : NotificationMetaObject) =>
      Extended self other result ⦄ :=
  rmcp.model.meta.NotificationMetaObject.extend_spec self other

/--
info: 'Theorems.meta.NotificationMetaObject.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.NotificationMetaObject.extend

/-! ## Compositions of top-level functions -/

/-- **Y03 + Y02**: after `set_traceparent(value)`, `get_traceparent` returns the bytes of
`value.into()` (upstream lines 274–276, 290–292; the doc test, lines 281–288). Premises:
caller code, (K) for `self`, and the stored string fits ((V) for the new map). -/
theorem Theorems.meta.MetaObject.get_traceparent_set_traceparent {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : MetaObject) (value : T0)
    (s : String) (h_value_into : coreconvertIntoT0StringInst.into value = ok s)
    (h_keys : KeysFit self) (h_s : UsizeFits s) :
    (do
      let m ← rmcp.model.meta.MetaObject.set_traceparent coreconvertIntoT0StringInst self value
      rmcp.model.meta.MetaObject.get_traceparent m) ⦃ (result : Option Str) =>
      result.map (·.val) = some (utf8Bytes s) ⦄ :=
  rmcp.model.meta.MetaObject.get_traceparent_set_traceparent coreconvertIntoT0StringInst self value
    s h_value_into h_keys h_s

/--
info: 'Theorems.meta.MetaObject.get_traceparent_set_traceparent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.get_traceparent_set_traceparent

/-- **Y05 + Y04**: after `set_tracestate(value)`, `get_tracestate` returns the bytes of
`value.into()` (upstream lines 295–302). Premises as for Y03 + Y02. -/
theorem Theorems.meta.MetaObject.get_tracestate_set_tracestate {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : MetaObject) (value : T0)
    (s : String) (h_value_into : coreconvertIntoT0StringInst.into value = ok s)
    (h_keys : KeysFit self) (h_s : UsizeFits s) :
    (do
      let m ← rmcp.model.meta.MetaObject.set_tracestate coreconvertIntoT0StringInst self value
      rmcp.model.meta.MetaObject.get_tracestate m) ⦃ (result : Option Str) =>
      result.map (·.val) = some (utf8Bytes s) ⦄ :=
  rmcp.model.meta.MetaObject.get_tracestate_set_tracestate coreconvertIntoT0StringInst self value s
    h_value_into h_keys h_s

/--
info: 'Theorems.meta.MetaObject.get_tracestate_set_tracestate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.get_tracestate_set_tracestate

/-- **Y07 + Y06**: after `set_baggage(value)`, `get_baggage` returns the bytes of `value.into()`
(upstream lines 305–312). Premises as for Y03 + Y02. -/
theorem Theorems.meta.MetaObject.get_baggage_set_baggage {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : MetaObject) (value : T0)
    (s : String) (h_value_into : coreconvertIntoT0StringInst.into value = ok s)
    (h_keys : KeysFit self) (h_s : UsizeFits s) :
    (do
      let m ← rmcp.model.meta.MetaObject.set_baggage coreconvertIntoT0StringInst self value
      rmcp.model.meta.MetaObject.get_baggage m) ⦃ (result : Option Str) =>
      result.map (·.val) = some (utf8Bytes s) ⦄ :=
  rmcp.model.meta.MetaObject.get_baggage_set_baggage coreconvertIntoT0StringInst self value s
    h_value_into h_keys h_s

/--
info: 'Theorems.meta.MetaObject.get_baggage_set_baggage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.MetaObject.get_baggage_set_baggage

/-- **Y10 + Y12**: `with_progress_token(token)` then `get_progress_token()` gives `Some(token)`
(upstream lines 414–418, 439–441; the integer and string encodings of `model.rs` lines 349–359
decode back by lines 361–389). Premise (U). -/
theorem Theorems.meta.RequestMetaObject.get_progress_token_with_progress_token
    (token : model.ProgressToken)
    (h_token : ∀ s, token = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.with_progress_token token
      rmcp.model.meta.RequestMetaObject.get_progress_token m) ⦃
      (result : Option model.ProgressToken) =>
      result = some token ⦄ :=
  rmcp.model.meta.RequestMetaObject.get_progress_token_with_progress_token token h_token

/--
info: 'Theorems.meta.RequestMetaObject.get_progress_token_with_progress_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.get_progress_token_with_progress_token

/-- **Y11 + Y16**: after `with_client_context(pv, client_info, caps)`, `client_info()` is
`decodeImplementation (encodeImplementation client_info)` (unopened; that it is
`Some(client_info)` would need the round trip as an explicit premise, "Serde outcomes" rule)
(upstream lines 421–431, 462–464). Premises (U), (P) for `protocol_version`. -/
theorem Theorems.meta.RequestMetaObject.client_info_with_client_context
    (protocol_version : model.ProtocolVersion)
    (client_info : model.Implementation)
    (client_capabilities : model.capabilities.ClientCapabilities)
    (h_version_utf8 : ∀ b, protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val)
    (h_version_fits : VersionFits protocol_version) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.with_client_context protocol_version client_info
        client_capabilities
      rmcp.model.meta.RequestMetaObject.client_info m) ⦃
      (result : Option model.Implementation) =>
      result = ExtModel.decodeImplementation (ExtModel.encodeImplementation client_info) ⦄ :=
  rmcp.model.meta.RequestMetaObject.client_info_with_client_context protocol_version client_info
    client_capabilities h_version_utf8 h_version_fits

/--
info: 'Theorems.meta.RequestMetaObject.client_info_with_client_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.client_info_with_client_context

/-- **Y11 + Y22**: after `with_client_context(protocol_version, client_info, caps)`,
`missing_required_keys(version)` never lists the protocol-version key, whatever `protocol_version`
and `version` (S2); for a `version` not less than `"2026-07-28"` in byte order (S1) it lists the
client-capabilities key exactly when `decodeClientCapabilities (encodeClientCapabilities caps)` is
`None` (unopened, S3) (upstream lines 421–431, 521–533; Rust test
`is_empty_when_draft_keys_are_present`, lines 851–860, under the round trip of
`ClientCapabilities::default()`). Premises (U), (P) for `protocol_version`, (P) for `version`. -/
theorem Theorems.meta.RequestMetaObject.missing_required_keys_with_client_context
    (protocol_version : model.ProtocolVersion)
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
        else [] ⦄ :=
  rmcp.model.meta.RequestMetaObject.missing_required_keys_with_client_context protocol_version
    client_info client_capabilities version h_version_utf8 h_version_fits h_fits

/--
info: 'Theorems.meta.RequestMetaObject.missing_required_keys_with_client_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.missing_required_keys_with_client_context

/-- **Y21 + Y20**: `set_log_level(log_level)` then `log_level()` gives `Some(log_level)`
(upstream lines 484–492; the variant name decodes back, `model.rs` lines 2731–2748). Premise (K)
for `self`. -/
theorem Theorems.meta.RequestMetaObject.log_level_set_log_level
    (self : RequestMetaObject) (log_level : model.LoggingLevel)
    (h_keys : KeysFit self) :
    (do
      let m ← rmcp.model.meta.RequestMetaObject.set_log_level self log_level
      rmcp.model.meta.RequestMetaObject.log_level m) ⦃
      (result : Option model.LoggingLevel) =>
      result = some log_level ⦄ :=
  rmcp.model.meta.RequestMetaObject.log_level_set_log_level self log_level h_keys

/--
info: 'Theorems.meta.RequestMetaObject.log_level_set_log_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.RequestMetaObject.log_level_set_log_level

/-- **Y26 + Y25**: `set_subscription_id(id)` then `subscription_id()` gives `Some(id)` (upstream
lines 639–647; the doc test, lines 632–637). Premises (K) for `self`, (U). -/
theorem Theorems.meta.NotificationMetaObject.subscription_id_set_subscription_id
    (self : NotificationMetaObject)
    (subscription_id : model.NumberOrString) (h_keys : KeysFit self)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← rmcp.model.meta.NotificationMetaObject.set_subscription_id self subscription_id
      rmcp.model.meta.NotificationMetaObject.subscription_id m) ⦃
      (result : Option model.NumberOrString) =>
      result = some subscription_id ⦄ :=
  rmcp.model.meta.NotificationMetaObject.subscription_id_set_subscription_id self subscription_id
    h_keys h_id

/--
info: 'Theorems.meta.NotificationMetaObject.subscription_id_set_subscription_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.NotificationMetaObject.subscription_id_set_subscription_id

/-- **Y24 + Y25, doc test**: `NotificationMetaObject::new()` then `subscription_id()` is `None`
(upstream doc test, lines 632–637; lines 618–620, 639–641). No premise. -/
theorem Theorems.meta.NotificationMetaObject.subscription_id_new :
    (do
      let m ← rmcp.model.meta.NotificationMetaObject.new
      rmcp.model.meta.NotificationMetaObject.subscription_id m) ⦃
      (result : Option model.NumberOrString) =>
      result = none ⦄ :=
  rmcp.model.meta.NotificationMetaObject.subscription_id_new

/--
info: 'Theorems.meta.NotificationMetaObject.subscription_id_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.meta.NotificationMetaObject.subscription_id_new
