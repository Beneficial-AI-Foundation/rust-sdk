/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Proofs.Model.NumberOrString
public import Proofs.Model.Completion
public import Proofs.Model.Subscriptions
public import Proofs.Model.Initialization

@[expose] public section

/-!
# Internal spec file for crates/rmcp/src/model.rs (M06, M07; F07, F14; Z03a; I01, I02, I04a,
I04b, I16a, I17a, I16, I17, I31)

These are guarantees about crate-internal (`pub(crate)`) functions (M06, M07) and about the
intermediate public functions F07 `CompletionInfo::new` and F14 `CompleteResult::new` (called by
other verified functions) with the statements that mention them, and about the private,
patch-only helper Z03a `SubscriptionFilter::accepted_uris`, and about the intermediate, private or
patch-only functions of the initialization and discovery API (I01, I02, I04a, I04b, I16a, I17a,
I16, I17, I31), kept out of `formal/specs/`, which holds only the top-level public API (human
decisions 2026-11-24, 2026-11-28); the top-level public functions of `model.rs` are in
`formal/specs/Specs/Model.lean`. Index of all guarantees: `formal/specs/README.md`.

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| M06 | `NumberOrString::numeric_string_value` | number: `None`; string: (a) | none |
| M07 | `NumberOrString::matches_response_id` | `true` iff (b) | none |
| F07 | `CompletionInfo::new` | at most 100 values: `Ok {values, None, None}`; more: `Err` (c) | none |
| F07 | `…::new` at 100, 101 values | `Ok {values, None, None}`; `Err` (c) at 101 | length |
| F14 | `CompleteResult::new` | `{Some(COMPLETE), completion, None}`, text `"complete"` (R11) | none |
| F12 ∘ F07 | `new(v)?.validate()` | `Ok(())` for every `Ok` of F07 | successful call |
| Z03a | `SubscriptionFilter::accepted_uris` (patch 16) | `requested` filtered by membership in `accepted` | none |
| I01 | `Default for ProtocolVersion` | `V_2026_07_28` (`LATEST`), text `"2026-07-28"` (IR4, bug H49) | none |
| I02 | `ProtocolVersion::as_str` | the version's bytes; owned text over `usize::MAX` bytes: fails (Lean only, `_fail`) | (d) |
| I04a | `ProtocolVersion::count_known_up_to` (patch 17) | the number of known texts `≤ max` | none |
| I04b | `ProtocolVersion::known_at_most` (patch 17) | `true` iff `index < 5` and the `index`-th known text `≤ max` | none |
| I16a | `server_info_from_meta` (private) | `decodeImplementationOwned` of the value under the key, `None` if absent (IR5); `_fail`, `_of_keys_fit` | (e) |
| I17a | `set_server_info_on_meta` (private) | the key set to `encodeImplementation info` (`Inserted`) | none |
| I16 | `DiscoverResult::server_info` | `None` without meta, else as I16a (IR5); `_fail`, `_of_keys_fit` | (e) |
| I17 | `DiscoverResult::set_server_info` | meta created if absent, the key set to `encodeImplementation info` | none |
| I31 | `Implementation::from_build_env` | `rmcp 3.10.0`, the optional fields `None` (IR3, bug H48) | none |
| I16 ∘ I17 | `set_server_info`, then `server_info` | `decodeImplementationOwned (encodeImplementation info)` (IR8) | every key fits |

Each row says that the call does not panic and that its result satisfies the guarantee. (a) the
value of its bytes under `Defs.parseI64` (the grammar of `i64::from_str`: an optional `+` or `-`,
then one or more ASCII digits, in the `i64` range), `None` if rejected. (b) the two ids are equal,
or `self` is `Number(n)` and the response id is a string whose `Defs.parseI64` value is `n`.
(c) the message `"Too many completion values: <n> (max: 100)"`, `n` the number of values in
decimal (`"Too many completion values: 101 (max: 100)"` at 101). (d) `Defs.Meta.VersionFits self`
(an owned text has at most `usize::MAX` bytes), its negation for `as_str_fail`. (e) the keys
that the lookup borrows before the key `"io.modelcontextprotocol/serverInfo"` fit
(`Defs.Skill.UsizeFits`; the exact success condition), its negation for the `_fail` companions,
`Defs.Meta.KeysFit` for the `_of_keys_fit` corollaries.

The I rows are the statements of the initialization and discovery API (signed off 2026-12-02,
decision IS1; proved in `Proofs/Model/Initialization.lean`) about functions that another target
calls or that are private or patch-only: I01 `Default for ProtocolVersion` (called by I05, I07,
I23, I24), I02 `as_str` (I03, I04, I04b; also by `meta.rs` Y15, Y22), I16 `server_info` (I22), I17
`set_server_info` (I18, I19), I31 `from_build_env` (I07, I23, I24, I29); the patch-only I04a, I04b
(hunk K1 of translation patch 17, patched lines 274–284, reached from I04 only) and the private
I16a `server_info_from_meta` (hunk D1, patched 1516–1519) and I17a `set_server_info_on_meta` (hunk
D2, patched 1521–1524), with their failure companions, the corollaries under "every key fits" and
the composition I16 ∘ I17. Each is restated as `Theorems.model.<Type>.<name>` (the spec theorem's
name without `_spec`; `Theorems.model.server_info_from_meta` for the functions at module level).
The top-level statements, the premises in full, the external models
(`prim::implementation_from_value`, `prim::implementation_to_value` of patch 17, the `Cow`/`String`
deref, the `str` order, `Map::get`, `Map::insert`, `Option::get_or_insert_default`) and the bugs
(IR3 = H48, IR4 = H49, IR10 = H50, decision IS2) and recorded behaviours are in
`formal/specs/Specs/Model.lean`, section "Initialization and discovery API (I01–I35)".

The F rows are the statements of the completion API (signed off 2026-12-01, decision FS1; proved
in `Proofs/Model/Completion.lean`) that mention an intermediate public function: F07
`CompletionInfo::new` (upstream lines 3603–3616, patched 3605–3617, through hunk F1 of translation
patch 15), called by F08 `with_all_values` and F09 `with_pagination`, and F14
`CompleteResult::new` (upstream lines 3695–3701, `ORIGINAL`), called by F13 `Default`. Each is
restated as `Theorems.model.<Type>.<name>` (the spec theorem's name without `_spec`). Premises
"length": `values.len()` is 100, resp. 101; "successful call": the statement takes `new values =
ok (.Ok info)` as a hypothesis, covers only successful calls and does not show that any call
succeeds. The top-level statements, the premises in full, the external models (F07: the model of
`prim::too_many_values_message`, patch 15; F14: none) and the bugs and recorded behaviours (R11:
nothing in the SDK calls `validate`; `new` wraps any `CompletionInfo`) are in
`formal/specs/Specs/Model.lean`, section "Completion API (F01–F21)".

The Z03a row is the statement of the subscription filter API (signed off 2026-12-02, decision
ZS1; proved in `Proofs/Model/Subscriptions.lean`) about the private helper `accepted_uris`, which
exists only in the patched copy (hunk S1 of translation patch 16, patched lines 2302–2310 of
`.llbc/work/crates/rmcp/src/model.rs`; no upstream line) and is called by Z03
`SubscriptionFilter::intersection` through the generated closure `intersection.closure.closure`.
It is restated as `Theorems.model.SubscriptionFilter.accepted_uris`. It uses the models of
`PartialEq` and `Clone` of `String` (`formal/trusted/Rmcp/FunsExternal.lean`) and, from the
Aeneas library, `<[T]>::contains`, the slice iterator and `Vec::push`. The top-level statements,
the premises, the external models and the recorded behaviours ZR1–ZR11 (decision ZS2; ZR1 is
about Z03a) are in `formal/specs/Specs/Model.lean`, section "Subscription filter API (Z01–Z13)".

Restated from `formal/specs/Specs/Model.lean` on 2026-11-24, when `formal/specs/` was restricted
to the public API; the statements and their `#print axioms` checks are unchanged. Each is a
theorem `Theorems.model.NumberOrString.<function>` proved by the spec theorem in
`Proofs/Model/NumberOrString.lean`. Signed off by the spec owner on 2026-11-24 (S24/S25 spec
cycle, `STATUS.md` at 9047c72).

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (widened for
Phase 2, plan Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan
Section 1). Aeneas `nightly-2026.11.28-b434e6e` (until 2026-11-29 `nightly-2026.11.24-fb44cb4`,
until 2026-11-24 `nightly-2026.08.20-5d08da4`). Line numbers refer to upstream `7caec76`, unmodified
(plan Section 13).

Definitions used: `Defs.JsonRpc` (`numericValue`) and `Defs.IntParse` (`Defs.parseI64`, through
`numericValue`), both in the `Defs` library (`formal/specs/Defs/`); F14 uses
`Defs.Task.resultTypeBytes`, `Defs.Task.resultTypeComplete` and `Defs.utf8Bytes`.

External models used (`trusted/Rmcp/FunsExternal.lean`): the models of the `Arc` deref (line
718), `str::parse` (line 985), `i64::from_str` (line 971, through the S27 deferred law
`Theorems.External.I64.Insts.CoreStrTraitsFromStrParseIntError.from_str_eq_parseI64` in
`Proofs/Internal/External.lean`) and `Result::ok` (`core.result.Result.ok`, line 785); M07 also
uses `Option`'s `PartialEq` (line 768) and the `Arc<str>` `PartialEq` (line 737), which calls the
`str` equality `Str.Insts.CoreCmpPartialEqStr.eq` (line 692), and the derived `PartialEq` of
`NumberOrString` (translated from line 304; no statement is about it). No statement reaches a
native-code assumption.

Statements here, in Rust source order: I01 (line 156), I02 (213, with `as_str_fail`), I04a,
I04b (patched 274–284), M06 (line 322), M07 (330), I16a (1497, with its `_fail` and
`_of_keys_fit`), I17a (1502), I16 (1523, idem), I17 (1528), I31 (1721) and the composition
I16 ∘ I17 (the order of the signed-off draft); then F07 `new_spec`,
`new_of_length_eq_100`, `new_of_length_eq_101`, F14 `new_spec` and the composition `new_validate`
(the order of the signed-off draft); then Z03a `accepted_uris_spec` (patched lines 2302–2310).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs.JsonRpc
open Defs (utf8Bytes)
open Defs.Skill (mapLookup UsizeFits)
open Defs.Meta (versionBytes VersionFits KeysFit Inserted)

/-! ## Initialization and discovery API (I01–I35): `ProtocolVersion` (I01, I02, I04a, I04b) -/

namespace rmcp.model.ProtocolVersion

/-- **Spec theorem for `rmcp::model::ProtocolVersion::default`** (I01, intermediate)

`ProtocolVersion::default()` is `Self::LATEST` (upstream lines 156–160), which is
`V_2026_07_28` (line 176), the borrowed text `"2026-07-28"` (line 169). Never fails. No premise.
This version has no handshake (it is `NO_INITIALIZE`, line 183; see `has_initialize`).
Placement: intermediate (called by `InitializeRequestParams::new`,
`InitializeResult::new` and the `Default` impls of both), `Internal`. -/
theorem _root_.Theorems.model.ProtocolVersion.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ProtocolVersion) =>
      result = V_2026_07_28 ∧ result = LATEST ∧ versionBytes result = utf8Bytes "2026-07-28" ⦄ :=
  rmcp.model.ProtocolVersion.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.ProtocolVersion.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::ProtocolVersion::as_str`** (I02, intermediate)

The UTF-8 bytes of the version's text (`&self.0`, upstream lines 213–215, the `Deref` of
`Cow<'static, str>`: the borrowed `&str`, or the owned `String` borrowed as `&str`). Premise:
`VersionFits self` (an owned text has at most `usize::MAX` bytes; every Rust `String` does; the
exact success condition of the model of `String::borrow`). Placement: intermediate (called by
`has_initialize`, `known_up_to`, the patch-only `known_at_most`, and `meta.rs`), `Internal`. -/
theorem _root_.Theorems.model.ProtocolVersion.as_str
    (self : model.ProtocolVersion) (h_fits : VersionFits self) :
    as_str self ⦃ (result : Str) =>
      result.val = versionBytes self ⦄ :=
  rmcp.model.ProtocolVersion.as_str_spec self h_fits

/--
info: 'Theorems.model.ProtocolVersion.as_str' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.as_str

/-- **I02 failure companion (Lean only)**: an owned text of more than `usize::MAX` UTF-8 bytes
makes `as_str` fail with `maximumSizeExceeded` (the model of `String::borrow`, which no Rust
`String` reaches). Placement: `Internal`. -/
theorem _root_.Theorems.model.ProtocolVersion.as_str_fail
    (self : model.ProtocolVersion) (h_fits : ¬ VersionFits self) :
    as_str self = fail .maximumSizeExceeded :=
  rmcp.model.ProtocolVersion.as_str_fail self h_fits

/--
info: 'Theorems.model.ProtocolVersion.as_str_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.as_str_fail

/-- **Spec theorem for `rmcp::model::ProtocolVersion::count_known_up_to`** (I04a, private,
patch-only)

The number of known version texts (`"2024-11-05"`, `"2025-03-26"`, `"2025-06-18"`,
`"2025-11-25"`, `"2026-07-28"`, `KNOWN_VERSIONS`, upstream lines 204–210) whose UTF-8 bytes are
lexicographically `≤` the bytes `max` (patched lines 274–280: `count` from 0, incremented while
`known_at_most(count, max)`; hunk K1 of translation patch 17). The loop stops at the first text
above `max` or after five; as the list is strictly ascending, that is the number of texts `≤ max`.
Any bytes `max` (no UTF-8 premise). No premise. Placement: patch-only, reached from
`known_up_to` only; `Internal`. -/
theorem _root_.Theorems.model.ProtocolVersion.count_known_up_to (max : Str) :
    count_known_up_to max ⦃ (result : Std.Usize) =>
      result.val =
        (["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25", "2026-07-28"].filter
          (fun t => decide (utf8Bytes t ≤ max.val))).length ⦄ :=
  rmcp.model.ProtocolVersion.count_known_up_to_spec max

/--
info: 'Theorems.model.ProtocolVersion.count_known_up_to' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.count_known_up_to

/-- **Spec theorem for `rmcp::model::ProtocolVersion::known_at_most`** (I04b, private,
patch-only)

`true` exactly when `index` is a position of `KNOWN_VERSIONS` (five entries, upstream lines
204–210) and that entry's text is lexicographically `≤` the bytes `max` (patched lines 282–284:
`index < Self::KNOWN_VERSIONS.len() && Self::KNOWN_VERSIONS[index].as_str() <= max`, the index
checked first, so no out-of-bounds access). No premise. Placement: patch-only, reached from
`count_known_up_to` only; `Internal`. -/
theorem _root_.Theorems.model.ProtocolVersion.known_at_most (index : Std.Usize) (max : Str) :
    known_at_most index max ⦃ (result : Bool) =>
      result =
        match KNOWN_VERSIONS.val[index.val]? with
        | some v => decide (versionBytes v ≤ max.val)
        | none => false ⦄ :=
  rmcp.model.ProtocolVersion.known_at_most_spec index max

/--
info: 'Theorems.model.ProtocolVersion.known_at_most' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.known_at_most

end rmcp.model.ProtocolVersion

/-- M06 `numeric_string_value`: `None` for a numeric id; for a string id, the value of its bytes
under `Defs.parseI64` (the `i64::from_str` grammar), `None` if rejected. -/
theorem Theorems.model.NumberOrString.numeric_string_value (self : model.NumberOrString) :
    rmcp.model.NumberOrString.numeric_string_value self ⦃ (result : Option I64) =>
      result.map (·.val) = numericValue self ⦄ :=
  rmcp.model.NumberOrString.numeric_string_value_spec self

/--
info: 'Theorems.model.NumberOrString.numeric_string_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.NumberOrString.numeric_string_value

/-- M07 `matches_response_id`: `true` iff the ids are equal, or `self` is a number `n` and the
response id is a string whose `Defs.parseI64` value is `n`. -/
theorem Theorems.model.NumberOrString.matches_response_id
    (self response_id : model.NumberOrString) :
    rmcp.model.NumberOrString.matches_response_id self response_id ⦃ (result : Bool) =>
      (result = true ↔
        self = response_id ∨
          ∃ n : I64, self = .Number n ∧ numericValue response_id = some n.val) ⦄ :=
  rmcp.model.NumberOrString.matches_response_id_spec self response_id

/--
info: 'Theorems.model.NumberOrString.matches_response_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.NumberOrString.matches_response_id

/-! ## Initialization and discovery API (I01–I35): I16a, I17a, I16, I17, I31, I16 ∘ I17 -/

namespace rmcp.model

/-- **Spec theorem for `rmcp::model::server_info_from_meta`** (I16a, private)

`None` if `meta` has no key `"io.modelcontextprotocol/serverInfo"` (`SERVER_INFO_META_KEY`, upstream
line 1495); otherwise the opaque outcome `ExtModel.decodeImplementationOwned v` of the stored value
`v`, unopened (upstream lines 1497–1500:
`meta.get(KEY).and_then(|value| serde_json::from_value(value.clone()).ok())`; patched lines
1516–1519, hunk D1, the same expression in `prim::implementation_from_value`, patched lines
3713–3715). A value that does not decode also gives `None` (recorded behaviour IR5). Premise (K),
reached keys fit: every key that the lookup borrows before the first key equal to
`"io.modelcontextprotocol/serverInfo"` has at most `usize::MAX` UTF-8 bytes (the model of
`Map::get`, `ExtModel.HashMap.find`, borrows each key as `&str` in entry order until one has the
bytes of the literal; the `Borrow<str>` model of `String` fails above `Usize.max` bytes). It is
exactly the success condition; `server_info_from_meta_fail` is the other case, and
`server_info_from_meta_spec_of_keys_fit` restates this under "every key fits". The `takeWhile` order
is the entry-list order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where
`Map::get` is a `BTreeMap` search); the premise is a Lean-only size condition, met by every Rust map
(no Rust `String` exceeds `usize::MAX` bytes). Placement: private (called by
`DiscoverResult::server_info`), `Internal` (patch-17, hunk D1). -/
theorem _root_.Theorems.model.server_info_from_meta («meta» : model.meta.MetaObject)
    (h_keys : ∀ e ∈ «meta».entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), UsizeFits e.1) :
    server_info_from_meta «meta» ⦃ (result : Option model.Implementation) =>
      result =
        (mapLookup «meta» "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ :=
  rmcp.model.server_info_from_meta_spec «meta» h_keys

/--
info: 'Theorems.model.server_info_from_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.server_info_from_meta

/-- **I16a failure companion (Lean only)**: if a key that the lookup borrows before the first key
equal to `"io.modelcontextprotocol/serverInfo"` has more than `usize::MAX` UTF-8 bytes,
`server_info_from_meta` fails with `maximumSizeExceeded` (the `Borrow<str>` model of `String` on
that key, in `meta.get(KEY)`, upstream line 1498; patched line 1517). With
`server_info_from_meta_spec` this covers every input. The `takeWhile` order is the entry-list order
of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where `Map::get` is a `BTreeMap`
search); the premise is a Lean-only size condition, met by every Rust map (no Rust `String` exceeds
`usize::MAX` bytes). Placement: `Internal` (patch-17, hunk D1). -/
theorem _root_.Theorems.model.server_info_from_meta_fail («meta» : model.meta.MetaObject)
    (h_big : ∃ e ∈ «meta».entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), ¬ UsizeFits e.1) :
    server_info_from_meta «meta» = fail .maximumSizeExceeded :=
  rmcp.model.server_info_from_meta_fail «meta» h_big

/--
info: 'Theorems.model.server_info_from_meta_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.server_info_from_meta_fail

/-- **I16a under "every key fits"**: when every key of `meta` has at most `usize::MAX` UTF-8
bytes (`KeysFit`, met by every Rust map), `server_info_from_meta` returns `None` if `meta` has no
key `"io.modelcontextprotocol/serverInfo"`, and otherwise the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (a value that does not
decode also gives `None`, recorded behaviour IR5; upstream lines 1497–1500, patched lines
1516–1519, hunk D1). A corollary of `server_info_from_meta_spec`: the premise implies its premise
(the `takeWhile` entries are entries of `meta`). Placement: `Internal` (patch-17, hunk D1). -/
theorem _root_.Theorems.model.server_info_from_meta_of_keys_fit («meta» : model.meta.MetaObject)
    (h_keys : KeysFit «meta») :
    server_info_from_meta «meta» ⦃ (result : Option model.Implementation) =>
      result =
        (mapLookup «meta» "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ :=
  rmcp.model.server_info_from_meta_spec_of_keys_fit «meta» h_keys

/--
info: 'Theorems.model.server_info_from_meta_of_keys_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.server_info_from_meta_of_keys_fit

/-- **Spec theorem for `rmcp::model::set_server_info_on_meta`** (I17a, private)

`meta` with the key `"io.modelcontextprotocol/serverInfo"` (`SERVER_INFO_META_KEY`, upstream line
1495) set to the opaque outcome `ExtModel.encodeImplementation server_info`, unopened, every other
key unchanged, sorted if `meta` was (`Inserted`; upstream lines 1502–1506:
`serde_json::to_value(server_info).expect(..)`, then `meta.insert(KEY.to_owned(), value)`, an
earlier value replaced; patched lines 1521–1524, hunk D2, the same expression in
`prim::implementation_to_value`, patched lines 3717–3719). The `expect` never panics (`to_value` of
an `Implementation` is `Ok`). `Inserted` determines the entries for a sorted map (every Rust
`BTreeMap`); the entry order of an unsorted map, which exists only in Lean, is not stated. No
premise. Placement: private (called by `DiscoverResult::set_server_info`), `Internal` (patch-17,
hunk D2). -/
theorem _root_.Theorems.model.set_server_info_on_meta («meta» : model.meta.MetaObject)
    (server_info : model.Implementation) :
    set_server_info_on_meta «meta» server_info ⦃ (result : model.meta.MetaObject) =>
      Inserted «meta» "io.modelcontextprotocol/serverInfo"
        (ExtModel.encodeImplementation server_info) result ⦄ :=
  rmcp.model.set_server_info_on_meta_spec «meta» server_info

/--
info: 'Theorems.model.set_server_info_on_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.set_server_info_on_meta

end rmcp.model

namespace rmcp.model.DiscoverResult

/-- **Spec theorem for `rmcp::model::DiscoverResult::server_info`** (I16, intermediate)

`None` if `self.meta` is `None` (the `?` of upstream line 1524); otherwise `None` if the map has no
key `"io.modelcontextprotocol/serverInfo"`, and else the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (`server_info_from_meta`,
upstream lines 1497–1500, `serde_json::from_value(value.clone()).ok()`; patched through hunk D1). An
absent meta, an absent key and a value that does not decode all give `None` (recorded behaviour
IR5). Premise (K), reached keys fit, on `self.meta = Some(m)` only: every key of `m` that the lookup
borrows before the first key equal to `"io.modelcontextprotocol/serverInfo"` has at most
`usize::MAX` UTF-8 bytes (as `server_info_from_meta_spec`). It is exactly the success condition;
`server_info_fail` is the other case, and `server_info_spec_of_keys_fit` restates this under "every
key fits". The `takeWhile` order is the entry-list order of the Lean model `ExtModel.HashMap.find`,
with no meaning in Rust (where `Map::get` is a `BTreeMap` search); the premise is a Lean-only size
condition, met by every Rust map (no Rust `String` exceeds `usize::MAX` bytes). Placement:
intermediate (called by `ServerPeerInfo::from_discover_result`), `Internal` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.server_info (self : model.DiscoverResult)
    (h_keys : ∀ m, self.meta = some m →
      ∀ e ∈ m.entries.takeWhile
        (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), UsizeFits e.1) :
    server_info self ⦃ (result : Option model.Implementation) =>
      result =
        (self.meta.bind fun m => mapLookup m "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ :=
  rmcp.model.DiscoverResult.server_info_spec self h_keys

/--
info: 'Theorems.model.DiscoverResult.server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.server_info

/-- **I16 failure companion (Lean only)**: if `self.meta` is `Some(m)` and a key of `m` that the
lookup borrows before the first key equal to `"io.modelcontextprotocol/serverInfo"` has more than
`usize::MAX` UTF-8 bytes, `server_info` fails with `maximumSizeExceeded` (through
`server_info_from_meta`, upstream lines 1523–1525, 1497–1500; the `Borrow<str>` model of `String` on
that key). With `server_info_spec` this covers every input. The `takeWhile` order is the entry-list
order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where `Map::get` is a
`BTreeMap` search); the premise is a Lean-only size condition, met by every Rust map (no Rust
`String` exceeds `usize::MAX` bytes). Placement: `Internal` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.server_info_fail
    (self : model.DiscoverResult) (m : model.meta.MetaObject)
    (h_meta : self.meta = some m)
    (h_big : ∃ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), ¬ UsizeFits e.1) :
    server_info self = fail .maximumSizeExceeded :=
  rmcp.model.DiscoverResult.server_info_fail self m h_meta h_big

/--
info: 'Theorems.model.DiscoverResult.server_info_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.server_info_fail

/-- **I16 under "every key fits"**: when `self.meta`, if present, has every key of at most
`usize::MAX` UTF-8 bytes (`KeysFit`, met by every Rust map), `server_info` returns `None` if
`self.meta` is `None` or has no key `"io.modelcontextprotocol/serverInfo"`, and otherwise the
opaque outcome `ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (a value
that does not decode also gives `None`, recorded behaviour IR5; upstream lines 1523–1525,
1497–1500; patched through hunk D1). A corollary of `server_info_spec`: the premise implies its
premise (the `takeWhile` entries are entries of the map). Placement: `Internal` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.server_info_of_keys_fit (self : model.DiscoverResult)
    (h_keys : ∀ m, self.meta = some m → KeysFit m) :
    server_info self ⦃ (result : Option model.Implementation) =>
      result =
        (self.meta.bind fun m => mapLookup m "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ :=
  rmcp.model.DiscoverResult.server_info_spec_of_keys_fit self h_keys

/--
info: 'Theorems.model.DiscoverResult.server_info_of_keys_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.server_info_of_keys_fit

/-- **Spec theorem for `rmcp::model::DiscoverResult::set_server_info`** (I17, intermediate)

`self` with `meta := Some(m)`, every other field unchanged, where `m` is: if `self.meta` is `None`,
the map with the one entry `"io.modelcontextprotocol/serverInfo"` ↦
`ExtModel.encodeImplementation server_info`; if it is `Some(old)`, `old` with that key set to that
value (an earlier value replaced), every other key unchanged, sorted if `old` was (`Inserted`)
(upstream lines 1528–1530:
`set_server_info_on_meta(self.meta.get_or_insert_default(), server_info)`; lines 1502–1506; patched
through hunk D2). The encoding is the opaque outcome of `serde_json::to_value`, unopened; the
`expect` never panics. `Inserted` determines the entries for a sorted map (every Rust `BTreeMap`);
the entry order of an unsorted map, which exists only in Lean, is not stated. No premise. Placement:
intermediate (called by `with_server_info` and `from_server_info`), `Internal` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.set_server_info
    (self : model.DiscoverResult) (server_info : model.Implementation) :
    set_server_info self server_info ⦃ (result : model.DiscoverResult) =>
      ∃ m : model.meta.MetaObject, result = { self with «meta» := some m } ∧
        match self.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo", ExtModel.encodeImplementation server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_info) m ⦄ :=
  rmcp.model.DiscoverResult.set_server_info_spec self server_info

/--
info: 'Theorems.model.DiscoverResult.set_server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.set_server_info

end rmcp.model.DiscoverResult

namespace rmcp.model.Implementation

/-- **Spec theorem for `rmcp::model::Implementation::from_build_env`** (I31, intermediate)

Exactly the struct of upstream lines 1721–1730: name `"rmcp"` (`env!("CARGO_CRATE_NAME")`) and
version `"3.10.0"` (`env!("CARGO_PKG_VERSION")`, the workspace version at `7caec76`), both expanded
when rmcp itself is compiled and recorded by the translation as literals (IR3, bug H48);
`title`, `description`, `icons` and `website_url` are `None`. Never fails (`to_owned` of two
UTF-8 literals). No premise. Placement: intermediate (called by `InitializeResult::new`, the
`Default` impls of `InitializeResult`, `InitializeRequestParams` and `Implementation`),
`Internal`. -/
theorem _root_.Theorems.model.Implementation.from_build_env :
    from_build_env ⦃ (result : model.Implementation) =>
      result =
        { «name» := "rmcp", title := none, version := "3.10.0", description := none,
          icons := none, website_url := none } ⦄ :=
  rmcp.model.Implementation.from_build_env_spec

/--
info: 'Theorems.model.Implementation.from_build_env' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.from_build_env

end rmcp.model.Implementation

namespace rmcp.model.DiscoverResult

/-- **`set_server_info`, then `server_info`** (I17, I16; patch-02 test
`i17_discover_result_server_info`): reading back the server information just stored gives the
opaque round trip
`ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info)`, unopened
(upstream lines 1528–1530, 1523–1525, 1497–1506; patched through hunks D1, D2). That it is
`Some(server_info)` is tested in Rust, not stated here (recorded behaviour IR8;
`server_info_with_server_info_of_decode_encode` states it for a value that round-trips). Premise
(KF): the meta of `self`, if present, satisfies `KeysFit` (every key at most `usize::MAX` UTF-8
bytes, met by every Rust map; the inserted key fits; the order of the written map is not stated
by `Inserted`, so the composition takes (KF) instead of the reached-keys premise of
`server_info_spec`). Placement: composition of intermediate functions, `Internal` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.server_info_set_server_info
    (self : model.DiscoverResult)
    (server_info : model.Implementation) (h_keys : ∀ m, self.meta = some m → KeysFit m) :
    (do
      let r ← set_server_info self server_info
      DiscoverResult.server_info r) ⦃ (result : Option model.Implementation) =>
      result =
        ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) ⦄ :=
  rmcp.model.DiscoverResult.server_info_set_server_info self server_info h_keys

/--
info: 'Theorems.model.DiscoverResult.server_info_set_server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.server_info_set_server_info

end rmcp.model.DiscoverResult

/-! ## Completion API: the statements about F07 and F14 -/

namespace rmcp.model.CompletionInfo

/-- **Spec theorem for `rmcp::model::CompletionInfo::new`** (F07)

`Ok {values, total: None, has_more: None}` exactly when there are at most `MAX_VALUES = 100` values
(line 3600; the check `values.len() > Self::MAX_VALUES`, line 3604; lines 3611–3615); otherwise
`Err` of `"Too many completion values: <n> (max: 100)"` with `n = values.len()` in decimal (lines
3605–3609; through `prim::too_many_values_message`, hunk F1 of patch 15, whose model is that text).
Upstream lines 3603–3616; patched lines 3605–3617 (check 3606, `prim` call 3607–3610, `Ok`
3612–3616; `prim` 3667–3671). No premise. Placement: called by F08 and F09, `Internal`. -/
theorem _root_.Theorems.model.CompletionInfo.new (values : alloc.vec.Vec String) :
    new values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      match result with
      | .Ok info =>
        values.val.length ≤ 100 ∧ info = { values, total := none, has_more := none }
      | .Err message =>
        100 < values.val.length ∧
          message = "Too many completion values: " ++ toString values.val.length ++
            " (max: 100)" ⦄ :=
  rmcp.model.CompletionInfo.new_spec values

/--
info: 'Theorems.model.CompletionInfo.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.new

/-- **F07 at 100 values**: accepted, `Ok {values, None, None}` (the largest accepted length).
Placement: mentions F07, `Internal`. -/
theorem _root_.Theorems.model.CompletionInfo.new_of_length_eq_100
    (values : alloc.vec.Vec String) (h_length : values.val.length = 100) :
    new values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      result = .Ok { values, total := none, has_more := none } ⦄ :=
  rmcp.model.CompletionInfo.new_of_length_eq_100 values h_length

/--
info: 'Theorems.model.CompletionInfo.new_of_length_eq_100' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.new_of_length_eq_100

/-- **F07 at 101 values**: rejected with exactly `"Too many completion values: 101 (max: 100)"`
(the Rust test `f15_completion_info_new`). Placement: mentions F07, `Internal`. -/
theorem _root_.Theorems.model.CompletionInfo.new_of_length_eq_101
    (values : alloc.vec.Vec String) (h_length : values.val.length = 101) :
    new values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      result = .Err "Too many completion values: 101 (max: 100)" ⦄ :=
  rmcp.model.CompletionInfo.new_of_length_eq_101 values h_length

/--
info: 'Theorems.model.CompletionInfo.new_of_length_eq_101' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.new_of_length_eq_101

end rmcp.model.CompletionInfo

namespace rmcp.model.CompleteResult

/-- **Spec theorem for `rmcp::model::CompleteResult::new`** (F14)

`{result_type: Some(ResultType::COMPLETE), completion, meta: None}` (lines 3695–3701, struct
3696–3700), the completion unchanged (not validated, R11); the text of the result type is
`"complete"` (line 1033; `Defs.Task.resultTypeBytes`, as Q12/Q14). No premise. Placement: called
by F13, `Internal`. -/
theorem _root_.Theorems.model.CompleteResult.new (completion : model.CompletionInfo) :
    new completion ⦃ (result : model.CompleteResult) =>
      result = { result_type := some model.ResultType.COMPLETE, completion, «meta» := none } ∧
      result.result_type.map Defs.Task.resultTypeBytes =
        some (Defs.utf8Bytes Defs.Task.resultTypeComplete) ⦄ :=
  rmcp.model.CompleteResult.new_spec completion

/--
info: 'Theorems.model.CompleteResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompleteResult.new

end rmcp.model.CompleteResult

namespace rmcp.model.CompletionInfo

/-- **F12 after F07**: every `CompletionInfo` that `new` returns passes `validate` (lines 3604,
3654: the same bound). It covers only successful calls and does not show that any call succeeds
(`new_spec` says when one does). Placement: mentions F07, `Internal`. -/
theorem _root_.Theorems.model.CompletionInfo.new_validate
    (values : alloc.vec.Vec String) (info : model.CompletionInfo)
    (h_new : new values = ok (.Ok info)) :
    validate info ⦃ (result : core.result.Result Unit String) =>
      result = .Ok () ⦄ :=
  rmcp.model.CompletionInfo.new_validate values info h_new

/--
info: 'Theorems.model.CompletionInfo.new_validate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.new_validate

end rmcp.model.CompletionInfo

/-! ## Subscription filter API: the statement about Z03a -/

namespace rmcp.model.SubscriptionFilter

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::accepted_uris`** (Z03a, private,
patch-only)

The URIs of `requested` that `accepted` contains, in `requested`'s order and with its duplicates
(patched lines 2302–2310: a loop pushing `uri.clone()` for each `uri` of `requested` with
`accepted.contains(uri)`; `<[String]>::contains` compares by string equality). It never fails: the
result has at most as many elements as `requested`, a slice. URI membership is `String` equality,
i.e. UTF-8 byte equality (a Lean `String` is a byte array with a validity proof; the model of
`PartialEq for String` is `ok (decide (a = b))`, trusted
`alloc.string.String.Insts.CoreCmpPartialEqString.eq`, `FunsExternal.lean` line 597;
`<[String]>::contains` is the library `List.anyM (eq x)`, `Aeneas/Std/SliceIter.lean` lines 42–44).
No premise. Placement: private, reached from Z03 only; `formal/proofs/Proofs/Internal/Model.lean`
(patch-16, hunk S1). -/
theorem _root_.Theorems.model.SubscriptionFilter.accepted_uris (requested accepted : Slice String) :
    accepted_uris requested accepted ⦃ (result : alloc.vec.Vec String) =>
      result.val = requested.val.filter (fun uri => decide (uri ∈ accepted.val)) ⦄ :=
  rmcp.model.SubscriptionFilter.accepted_uris_spec requested accepted

/--
info: 'Theorems.model.SubscriptionFilter.accepted_uris' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.accepted_uris

end rmcp.model.SubscriptionFilter
