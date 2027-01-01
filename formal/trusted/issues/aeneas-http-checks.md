# Translation blockers of the HTTP `Host` and `Origin` checks (HV01–HV11)

Status: **worked around** by translation patch 27 (`formal/trusted/patches/27-http-checks.patch`;
human decisions HVD1 and HVD2 of 2026-12-17: scope HV01–HV11 and the trust base, signed off
by HVD6). **No upstream issue filed** as of 2026-12-17; the drafts below are not filed. Measured
2026-12-17 with Aeneas `nightly-2026.12.08-0a8562f`, Charon 0.1.338, Rust `nightly-2026-11-25`,
Lean `v4.36.0`. The crate measurement translates the copy of upstream `7caec76` with patches 01–26
and patch 27 without one hunk (or one part of a hunk), with the start points and options of
`scripts/aeneas-translate.sh`. Each standalone reproducer is a one-file crate (`[package] name =
"repro"`, `edition = "2024"`, no dependency unless its marker names one, an empty `[workspace]`),
translated as `scripts/aeneas-issues.sh` runs it; each was run on 2026-12-17 with the result
stated. Line numbers of `tower.rs` below are those of upstream `7caec76` (blob `35f0ecf`).

Measurement (2026-12-17), per hunk of patch 27:

- D (the field `session_store : Option<Arc<dyn SessionStore>>`, line 295): without it, also without
  any other hunk, Charon panics while it extracts the vtable of `SessionStore`
  ("`region parameter 'life0/#1 ('life0/#1/1) out of range when instantiating args=[dyn [Binder {
  value: Trait(..::SessionStore), bound_vars: [] }] + '{erased}]`", "Thread panicked when extracting
  item `rmcp::transport::streamable_http_server::session::store::SessionStore::VTableDef`",
  `session/store.rs` 115:1), and the script stops with "charon reported errors" (exit 1, before
  Aeneas): Issue 1. With `SessionStore` opaque in the Charon settings instead of the hunk, Charon
  passes and Aeneas stops with "Dynamic trait types are not supported yet" on
  `StreamableHttpServerConfig` and on the trait (exit 2): Issue 2. Every target but HV01, HV02 and
  HV03 takes or returns the configuration.
- H1, V1, V2, the seven `tracing` events: with the events of one of the three functions inline,
  Aeneas reports "Detected groups of mixed mutually recursive definitions" on the callsite statics
  of `tracing-0.1.45` and "Mixed declaration groups (..) are not supported yet", leaves the function
  untranslated and stops with an exception (exit 2): Issue 3, the symptom recorded for patch 22
  (hunks S1, V1; [`aeneas-handler.md`](aeneas-handler.md)), here with a reproducer.
- H1, V2, `HeaderMap::get`: with `headers.get(HOST)` or `headers.get(ORIGIN)` inline the translation
  passes, but its templates ask for five more external functions and two more types (the generic
  `HeaderMap::get`, the sealed trait methods `as_str`, `find` and `try_entry` of `HeaderName`, the
  constant, `map::Entry` and `TryEntryError`). Not an Aeneas issue: a choice for a smaller trust
  base, as hunk V2 of patch 23 for `get_header` (whose reproducer `transport-1` shows a further
  obstacle to that generic method). No reproducer.
- B1, B2, the boxed bodies: with `Full::from(..).boxed()` or `Full::new(..).boxed()` inline the
  translation passes, but the templates ask for seven more external functions (nine for B1) and
  three more types, among them `Full::poll_frame`, `Context` and `Frame` of the asynchronous body
  trait. Not an Aeneas issue: `prim::text_body` of patch 23 (hunk V3) is already modelled (TRD2). B1
  also writes `to_owned` for `to_string`, which would need the blanket `ToString` and the `Display`
  of `str` (as patch 12, [`aeneas-content.md`](aeneas-content.md), Issue 1). No reproducer.
- S1, S2, the chain `into_iter().map(Into::into).collect()` of the two list setters (lines 359 and
  371): without one of them Aeneas reports "Unimplemented" on the `FnMut` and `FnOnce` instances of
  the function item `Into::into` and stops (exit 1); the setter is not generated: `Funs.lean` leaves
  it out and `FunsExternal_Template.lean` declares it as an `axiom` (no `sorry`): Issue 4, as
  hunk S3 of patch 16 (`subscriptions-5`, [`aeneas-subscriptions.md`](aeneas-subscriptions.md)).

## Issue 1 (Charon): the vtable of a trait with `async_trait` methods (hunk D)

**Effect here.** `StreamableHttpServerConfig` holds `Option<Arc<dyn SessionStore>>`.
`SessionStore` is an `#[async_trait]` trait, whose methods have lifetime parameters bound in `where`
clauses (`'life0: 'async_trait`). Charon panics when it extracts the vtable type of the trait
object. Worked around by hunk D: the field holds `prim::SharedSessionStore`, a newtype of the same
`Arc` in the module `prim`, which is opaque in the Charon settings, and which the Lean side models
as an abstract type (HVD2).

<!-- repro: id=http-checks-1 patch=27 hunk=D crate=repro edition=2024
     expect="out of range when instantiating args"
     expect="Thread panicked when extracting item" -->
**Reproducer** (whole-crate translation):

```rust
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;

pub trait Store: Send + Sync + 'static {
    fn load<'life0, 'async_trait>(
        &'life0 self,
    ) -> Pin<Box<dyn Future<Output = bool> + Send + 'async_trait>>
    where
        'life0: 'async_trait,
        Self: 'async_trait;
}

pub struct Config {
    pub store: Option<Arc<dyn Store>>,
    pub hosts: Vec<String>,
}

pub fn disable(mut config: Config) -> Config {
    config.hosts.clear();
    config
}
```

Result: Charon exit 0 with the warnings "region parameter `'life0/#1` .. out of range when
instantiating args=[..]" and "Thread panicked when extracting item `repro::Store::VTableDef`";
Aeneas exit 2 ("Dynamic trait types are not supported yet", then an exception)
(`scripts/aeneas-issues.sh http-checks-1`: STILL PRESENT). With the `Arc` in a newtype of an opaque
module (`mod prim { pub struct Shared(std::sync::Arc<dyn super::Store>); }`, `--opaque
crate::prim`; the form of hunk D) Charon and Aeneas exit 0 (2026-12-17, run by hand with the same
bundle).

**Retire when:** this reproducer and `http-checks-2` are both FIXED; then the field can keep its
type, and the translation has a type of trait objects, which needs a review of the models.

**Draft issue text** (not filed):

> **Charon panics on the vtable of a dyn-safe trait whose method bounds its own lifetime**
>
> For `pub trait Store { fn load<'life0, 'async_trait>(&'life0 self) -> Pin<Box<dyn Future<Output =
> bool> + Send + 'async_trait>> where 'life0: 'async_trait, Self: 'async_trait; }` (the expansion of
> `#[async_trait]`) and a use of `dyn Store`, `charon cargo --preset=aeneas` (0.1.338) panics in
> `rustc_type_ir/src/binder.rs`: "region parameter `'life0/#1` ('life0/#1/1) out of range when
> instantiating args=[dyn [..] + '{erased}]", and reports `Store::VTableDef` as not extracted.
> Expected: the vtable type, or a clear "not supported" error.

## Issue 2 (Aeneas): a trait object in a field (hunk D)

**Effect here.** Were Issue 1 fixed, or the trait opaque, the field would still be a trait object,
which Aeneas does not translate. The same limitation as `tool-router-1`
([`aeneas-tool-router.md`](aeneas-tool-router.md)) and `modelrest-1`
([`aeneas-modelrest.md`](aeneas-modelrest.md)), here for a user trait behind `Arc`.

<!-- repro: id=http-checks-2 patch=27 hunk=D crate=repro edition=2024
     expect="Dynamic trait types are not supported yet" -->
**Reproducer** (whole-crate translation):

```rust
use std::sync::Arc;

pub trait Store {
    fn load(&self) -> bool;
}

pub struct Config {
    pub store: Option<Arc<dyn Store>>,
    pub hosts: Vec<String>,
}

pub fn disable(mut config: Config) -> Config {
    config.hosts.clear();
    config
}
```

Result: Charon exit 0, Aeneas exit 2, "Dynamic trait types are not supported yet" on `Config`
(`scripts/aeneas-issues.sh http-checks-2`: STILL PRESENT); the same with `--opaque crate::Store`
(2026-12-17, run by hand).

**Retire when:** as Issue 1. Draft issue text: as `tool-router-1` (not filed).

## Issue 3 (Aeneas): a `tracing` event inline (hunks H1, V1, V2, W)

**Effect here.** `parse_host_header` (lines 1318, 1323–1326, 1334), `validate_dns_rebinding_headers`
(1347–1350) and `validate_origin_header` (1370, 1374–1377, 1381–1384) log each refusal with
`tracing::warn!`. The macro expands to a callsite static that refers to its metadata and back,
which Aeneas rejects. Worked around by hunks H1, V1 and V2: each event moves into a function of the
opaque module `prim`, with `target:` set to the module path of `tower.rs`, so level, target, message
and fields stay; the Lean model is `ok ()` (the side effect a stated exception).

<!-- repro: id=http-checks-3 patch=27 hunk=H1,V1,V2,W crate=repro edition=2024 deps=tracing=0.1.45
     expect="Detected groups of mixed mutually recursive definitions"
     expect="Mixed declaration groups" -->
**Reproducer** (whole-crate translation):

```rust
pub fn check(host: &str) -> bool {
    if host.is_empty() {
        tracing::warn!(host = host, "rejected");
        return false;
    }
    true
}
```

Result: Charon exit 0, Aeneas exit 1, "Detected groups of mixed mutually recursive definitions"
(the callsite static and its metadata) and "Mixed declaration groups (..) are not supported yet"
(`scripts/aeneas-issues.sh http-checks-3`: STILL PRESENT). With the event in an opaque module (`mod
prim { pub(super) fn warn_rejected(host: &str) { tracing::warn!(target: "repro", host = host,
"rejected"); } }`, `--opaque crate::prim`; the form of the hunks) Charon and Aeneas exit 0
(2026-12-17, run by hand with the same bundle).

**Retire when:** never by this reproducer alone: a translated `tracing` event would bring the
externals of `tracing-core` (callsites, dispatchers) with it. When it is FIXED, measure the
templates of a re-translation with the events inline before removing the hunks.

**Draft issue text** (not filed):

> **`tracing` events: mixed declaration groups (a callsite static and its metadata)**
>
> `tracing::warn!(host = host, "rejected")` (tracing 0.1.45) in a function body makes Aeneas report
> "Detected groups of mixed mutually recursive definitions" for `__CALLSITE` and `__CALLSITE::META`,
> each a static whose initialiser refers to the other, and "Mixed declaration groups .. are not
> supported yet". Expected: a way to translate the surrounding function, for example by treating
> such statics as opaque.

## Issue 4 (Aeneas): `Into::into` as a function value (hunks S1, S2)

**Effect here.** `with_allowed_hosts` and `with_allowed_origins` build their lists with
`.into_iter().map(Into::into).collect()`. The same as `subscriptions-5` (patch 16, hunk S3).
Worked around by hunks S1 and S2: a `for` loop that pushes `x.into()`.

<!-- repro: id=http-checks-4 patch=27 hunk=S1,S2 crate=repro edition=2024
     expect="\[Error\] Unimplemented"
     expect="core::convert::Into::\{impl core::ops::function::FnOnce" -->
**Reproducer** (whole-crate translation):

```rust
pub fn strings(items: impl IntoIterator<Item = impl Into<String>>) -> Vec<String> {
    items.into_iter().map(Into::into).collect()
}
```

Result: Charon exit 0, Aeneas exit 1, "Unimplemented" on the `FnMut` and `FnOnce` instances of
`Into::into` (`scripts/aeneas-issues.sh http-checks-4`: STILL PRESENT). With a closure
(`.map(|item| item.into())`) Aeneas exits 0 but generates `Iterator` instances with the fields
`map` and `collect`, which the library structure lacks (`subscriptions-2`); with the loop (the form
of the hunks) both exit 0 without a warning (2026-12-17, run by hand with the same bundle).

**Retire when:** this reproducer, `subscriptions-5` and `subscriptions-2` are FIXED and a
re-translation with the chains inline builds. Draft issue text: as `subscriptions-5` (not filed).

## The protocol-header checks (PH01–PH11, hunks J, T, W, F, M, H, K, A, N, L1, L2, G)

Status: **worked around** by the further hunks of translation patch 27 (human decisions PHD1–PHD4 of
2026-12-18: scope PH01–PH11, the trust base and the hunks accepted for review; signed off on
2026-12-19, PHD15). **No upstream issue filed**; the drafts below are not filed (PHD3: filed later).
Measured 2026-12-18 and 2026-12-19 with the same toolchain as above: the copy with patches 01–26 and
the final patch 27 without one hunk (or one part of a hunk), translated with
`scripts/aeneas-translate.sh`. Line numbers of `tower.rs` are those of upstream `7caec76`.

Measurement, per hunk:

- J (the serialized error body of PH05, PH06, PH07, lines 618, 631, 973): with
  `serde_json::to_vec(&err)` and the boxed body inline, Aeneas reports "Could not match the
  contexts" on the derived `Serialize` of `JsonRpcError` and `ErrorData` (`model.rs` 591, 652) and
  stops (exit 1): Issue 5.
- T (the tail of PH11 after its `initialize` branch, lines 1043–1058): inline, Charon reports 64
  warnings "Could not compute the value of .. FlatMapSerializer .. (Can't compute Self::Type0)" for
  the `#[serde(flatten)]` fields that `serde_json::to_value(message)` serializes, and the script
  stops with "charon reported errors" (exit 1): Issue 6. The rest of the tail
  (`mcp_headers::validate_request_headers`) is not covered (PHD1).
- W (the `tracing` event of PH01, lines 655–659): inline, Issue 3 again ("Detected groups of mixed
  mutually recursive definitions", "Mixed declaration groups", exit 1).
- F (the three `format!` of PH01 and PH02, lines 662–664, 694–697, 713–715): inline, each one alone
  or all three, the translation passes (exit 0), but the templates ask for `alloc::fmt::format`, the
  `Display` of `str`, `String`, `Cow<str>` and `&T`, the `Borrow` of `&T`, the `Join` of `[&str]`
  and `core::hint::must_use`. Not
  an Aeneas issue: a smaller trust base, as the `format!` of TR14 (patch 23). No reproducer.
- M (`request.get_meta()`, lines 472, 567, 573, 682, 777): inline, Aeneas reports "Dynamic trait
  types are not supported yet" on the trait `AnyClone` of `model/extension.rs` (282–287), whose
  objects `Extensions::get` downcasts, and stops (exit 1): Issue 7.
- H (the `MCP-Protocol-Version` reads of PH01, PH02, PH03, PH08 and PH11): the closure `|value|
  value.to_str().ok()` passed to `Option::and_then` (lines 685, 997) makes Aeneas report "Can't end
  abstraction .. as it is set as non-endable" (exit 1): Issue 8; hence the `match`. The header
  fallback of PH08 (lines 576–582) inline, also written as a `match` without closures, makes Aeneas
  stop with the fatal "Can't get the list of fields of this adt" for the opaque `serde_json::Value`
  that `Value::String(..)` builds (exit 2): Issue 9. With only `headers.get(..)` or
  `headers.contains_key(..)` inline the translation passes, but the generic `HeaderMap` methods and
  the sealed `AsHeaderName` impls need models (as hunk V2 of patch 23); a smaller trust base, no
  reproducer.
- K (the variant tests and the message analysis): `matches!(&request.request,
  ClientRequest::InitializeRequest(_))` inline in PH02, PH03 and PH04 gives "Internal error, please
  file an issue" at each of the three places (exit 1): Issue 10. In PH08, the let-chain of lines
  538–546 inline followed by the second use of `message` gives "Unreachable" (exit 1); the
  `matches!` with a nested `matches!` guard of lines 554–558 "Nested borrows are not supported yet";
  the `matches!` guard of lines 562–570 "Not implemented"; the `match message` of lines 572–575
  "Internal error". In PH11, the `initialize` branch inline in the `match message` of lines
  1003–1041 followed by the use of `message` in the tail gives "Unreachable". Issue 10 and Issue 11
  reproduce these shapes standalone, the nested guard with another message (the crate of Issue 10
  gives "Internal error" for it, rmcp "Nested borrows"). Two forms of PH08 have no standalone
  reproducer: the guard of lines 562–570 ("Not implemented") and the `match message` of lines
  572–575 ("Internal error"); the analogous small crates translate (PHD7: re-checked at the next
  upgrade).
- A (the `Mcp-Method` values of the `initialize` branch of PH11, lines 1014–1031): inline, the
  translation passes, but `get_all`, `GetAll::iter`, `ValueIter::next`, `HeaderValue::from_static`
  and `as_bytes`, the `PartialEq` of `&HeaderValue`, the sealed `&str` impl of `AsHeaderName` and
  the `format!` externals need models.
  A smaller trust base (PHD3 keeps A), no reproducer. With `take(2)` in `prim::header_values`
  (PHD7: the original reads at most two values) the translation is the same but for the `Source:`
  lines (below).
- N (the body of PH10, line 594): inline, the translation passes, but `Full::new`, `BodyExt::boxed`,
  `Full::poll_frame`, three `Buf` methods of `Bytes`, `From<&'static str> for Bytes` and the types
  `Full`, `Frame` and `Context` need models; `prim::static_text_body` of patch 23 has one (TRD2).
  As B1 and B2, no reproducer.
- L1 (PH08, line 535) and L2 (`service.rs` line 205, `uses_legacy_lifecycle`, which PH08 calls):
  a method passed as a function item (`message_has_per_request_protocol_version`,
  `ProtocolVersion::has_initialize`) to `Option::is_some_and` and `Option::is_none_or` makes
  Aeneas report "Unimplemented" on the `FnOnce` instance of the function item (exit 1): Issue 12,
  as Issue 4.
- G (the comparisons of PH01 and PH02, lines 654 and 710, added at the translation stage; PHD5,
  signed off by PHD15): with `!=` on `&str` the translation passes (exit 0), but Aeneas gives the 16
  `PartialEq` instance records it emits the field `ne`, among them the derived instances of
  `NumberOrString` and `AddressClass` that the unmodified source translates too, so
  `scripts/check-original-linkage.sh` fails on these two blocks ("DIFFERS in committed Funs.lean",
  exit 1), and the `ne` of `bool`, `char`, `String` against `str` and `Arc` need models. Not an
  Aeneas issue: as patch 06 hunk H9 (decision AD3) and patch 16 hunk S2
  ([`aeneas-subscriptions.md`](aeneas-subscriptions.md), "Not an Aeneas issue"). No reproducer.
- The `allow` of the two closures of PH08 (PHD7, PHD9, 2026-12-19):
  `#[allow(clippy::redundant_closure, reason = "..")]` on just the two `let` statements, with
  `take(2)` in A: `scripts/aeneas-translate.sh` exit 0, "all 689 targets defined in Funs.lean; no
  sorry"; against the translation with one function-level `#[allow]` and without `take(2)`,
  `Funs.lean`, `Types.lean` and `translation.json` differ only in the `Source:` lines and line
  fields of the items after line 898 of `tower.rs` (moved by 5 lines); `Funs.lean` sha256
  `9f7208003b1a3e33de8622254b68ba75726ef58b2aec01537202db2c3685cfea`.

## Issue 5 (Aeneas): `serde_json::to_vec` of a derived `Serialize` with a `Cow` field (hunk J)

**Effect here.** `ErrorData::message` is a `Cow<'static, str>` and `JsonRpcError::id` an `Option`
with `skip_serializing_if`; the derived `Serialize` impls do not translate. Worked around by hunk J:
`prim::jsonrpc_error_body` serializes in the opaque module, its model is the opaque
`ExtModel.jsonRpcErrorBody` (PHD2).

<!-- repro: id=http-checks-5 patch=27 hunk=J crate=repro edition=2024
     deps="serde==1.0.230,serde_derive==1.0.230,serde_json==1.0.158"
     expect="Could not match the contexts" -->
**Reproducer** (whole-crate translation):

```rust
use serde_derive::Serialize;
use std::borrow::Cow;

#[derive(Serialize)]
pub struct Error {
    pub message: Cow<'static, str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<u32>,
}

pub fn body(err: &Error) -> Vec<u8> {
    serde_json::to_vec(err).expect("serialize")
}
```

Result: Charon exit 0, Aeneas exit 1, "Could not match the contexts" (2026-12-19, run by hand with
the pinned bundle).

**Retire when:** FIXED, and a re-translation with the bodies inline asks for no model of serde
that the trust base does not have (the bytes of the body stay opaque under TRD2 otherwise).

**Draft issue text** (not filed):

> **"Could not match the contexts" on a derived `Serialize` with a `Cow<'static, str>` field**
>
> `#[derive(Serialize)] struct Error { message: Cow<'static, str>, #[serde(skip_serializing_if =
> "Option::is_none")] id: Option<u32> }` and `serde_json::to_vec(err)` (serde_json 1.0.158): Aeneas
> stops with "Could not match the contexts" in the derived `serialize`. Expected: a translation, or
> a "not supported" error that names the construct.

## Issue 6 (Charon): `#[serde(flatten)]` under `serde_json::to_value` (hunk T)

**Effect here.** The request envelopes flatten their params; `serde_json::to_value(message)` of
PH11 reaches `FlatMapSerializer`, whose associated types Charon cannot compute. Worked around by
hunk T: the tail moves into `prim::body_headers_check`, modelled relative to the opaque
`ExtModel.toolsCallName` and `ExtModel.standardHeadersOutcome` (PHD2).

<!-- repro: id=http-checks-6 patch=27 hunk=T crate=repro edition=2024
     deps="serde==1.0.230,serde_derive==1.0.230,serde_json==1.0.158"
     charon='--opaque serde_json --opaque serde_core --exclude serde'
     expect="Can't compute Self::Type0"
     expect="Could not lookup type declaration" -->
**Reproducer** (whole-crate translation, with the `serde` options of the rmcp translation):

```rust
use serde_derive::Serialize;

#[derive(Serialize)]
pub struct Params {
    pub name: String,
}

#[derive(Serialize)]
pub struct Request {
    pub method: String,
    #[serde(flatten)]
    pub params: Params,
}

pub fn method(request: &Request) -> bool {
    serde_json::to_value(request).is_ok()
}
```

Result: Charon exit 0 with 16 warnings "Could not compute the value of
impl_Serializer_for_FlatMapSerializer<..>::.. (Can't compute Self::Type0)", Aeneas exit 1, "Could
not lookup type declaration" (2026-12-19, run by hand). In rmcp the same warnings (64) make
`scripts/aeneas-translate.sh` stop before Aeneas.

**Retire when:** FIXED, and `mcp_headers::validate_request_headers` is in scope (PHD1 leaves it
out); until then the tail stays opaque.

**Draft issue text** (not filed):

> **Charon cannot compute the associated types of `FlatMapSerializer`**
>
> A derived `Serialize` with `#[serde(flatten)]` serialized by `serde_json::to_value` (with
> `--opaque serde_json --opaque serde_core --exclude serde`) gives "Could not compute the value of
> impl_Serializer_for_FlatMapSerializer<..>::Error .. type_error(\"Can't compute Self::Type0\")" and
> Aeneas then "Could not lookup type declaration". Expected: the associated types of the impl.

## Issue 7 (Aeneas): `Extensions::get`, a downcast of a trait object (hunk M)

**Effect here.** `get_meta` reads the `_meta` through `Extensions::get::<RequestMetaObject>()`,
which downcasts a `Box<dyn AnyClone + Send + Sync>`. The same limitation as Issue 2. Worked around
by hunk M: `prim::request_meta`, modelled with the opaque `ExtModel.extensionsRequestMeta` (PHD2).

<!-- repro: id=http-checks-7 patch=27 hunk=M crate=repro edition=2024
     expect="Dynamic trait types are not supported yet" -->
**Reproducer** (whole-crate translation):

```rust
use std::any::Any;

pub struct Extensions {
    pub item: Option<Box<dyn Any + Send + Sync>>,
}

pub fn get(extensions: &Extensions) -> Option<&u32> {
    extensions.item.as_ref().and_then(|boxed| boxed.downcast_ref())
}
```

Result: Charon exit 0, Aeneas exit 2, "Dynamic trait types are not supported yet" (the closure
also gives Issue 8's "Can't end abstraction"), then the fatal `Not_found` ("Could not find: type
name: repro::Extensions") (2026-12-19, `scripts/aeneas-issues.sh http-checks-7`).

**Retire when:** this reproducer and `http-checks-2` are FIXED, and `Extensions` gets a model of its
map (MHD2 makes it abstract). Draft issue text: as `http-checks-2` (not filed).

## Issue 8 (Aeneas): a closure that returns a borrow from its argument (hunk H)

**Effect here.** `.and_then(|value| value.to_str().ok())` on an `Option<&HeaderValue>` (lines 685,
997 and the fallback of PH08). Worked around by hunk H: a `match` in PH02 and PH11, the fallback in
`prim::header_protocol_version`.

<!-- repro: id=http-checks-8 patch=27 hunk=H crate=repro edition=2024
     expect="Can't end abstraction [0-9]+ as it is set as non-endable" -->
**Reproducer** (whole-crate translation):

```rust
pub struct Value(pub Vec<u8>);

impl Value {
    pub fn to_str(&self) -> Result<&str, ()> {
        std::str::from_utf8(&self.0).map_err(|_| ())
    }
}

pub fn text(value: Option<&Value>) -> Option<&str> {
    value.and_then(|value| value.to_str().ok())
}
```

Result: Charon exit 0, Aeneas exit 1, "Can't end abstraction 10 as it is set as non-endable"
(2026-12-19, run by hand). With a `match` (the form of the hunk) both exit 0.

**Retire when:** FIXED and a re-translation with the closures inline builds.

**Draft issue text** (not filed):

> **"Can't end abstraction" for a closure that returns a borrow of its reference argument**
>
> `value.and_then(|value| value.to_str().ok())` with `value: Option<&Value>` and `fn to_str(&self)
> -> Result<&str, ()>`: Aeneas stops with "Can't end abstraction N as it is set as non-endable".
> Expected: a translation (the closure's region is that of its argument).

## Issue 9 (Aeneas): building a `serde_json::Value` of the opaque crate (hunk H)

**Effect here.** The header fallback of PH08 builds `serde_json::Value::String(..)` for
`serde_json::from_value`; `serde_json` is opaque in the rmcp translation, and Aeneas stops on the
constructor of its type. Worked around by hunk H: `prim::header_protocol_version`, modelled exactly
with the decoder of patch 09.

<!-- repro: id=http-checks-9 patch=27 hunk=H crate=repro edition=2024
     deps="serde==1.0.230,serde_derive==1.0.230,serde_json==1.0.158"
     charon='--opaque serde_json --opaque serde_core --exclude serde'
     expect="Can't get the list of fields of this adt" -->
**Reproducer** (whole-crate translation, with the `serde` options of the rmcp translation):

```rust
pub fn decode(s: &str) -> Option<String> {
    serde_json::from_value(serde_json::Value::String(s.to_owned())).ok()
}
```

Result: Charon exit 0, Aeneas exit 2, the fatal exception "Can't get the list of fields of this
adt" for `serde_json::value::Value` (2026-12-19, run by hand).

**Retire when:** FIXED (or the type has a transparent model) and a re-translation with the fallback
inline builds.

**Draft issue text** (not filed):

> **Fatal "Can't get the list of fields of this adt" for a variant constructor of an opaque type**
>
> With `--opaque serde_json`, `serde_json::Value::String(s.to_owned())` makes Aeneas raise
> `Invalid_argument("Can't get the list of fields of this adt: ..")` in
> `TypesUtils.type_decl_get_fields`. Expected: an error that names the opaque type, or the
> constructor as an external function.

## Issue 10 (Aeneas): variant tests on an enum with `Cow` payloads (hunk K)

**Effect here.** `ClientRequest` is an enum whose payloads hold `Cow<'static, str>` values;
`matches!` on a borrow of it, a let-chain on it followed by another use of the message, and match
guards on it do not translate (the forms listed in the measurement). Worked around by hunk K: the
private functions `is_initialize_request`, `is_discover_request`, `request_of`,
`initialize_version`, `standard_headers_request_id` and `validate_initialize_method_header`, and
closures over the request option. The reproducers use the shapes `Msg<R>`, `Req<R>`, `Inner` and
`Version(Cow<'static, str>)` for `ClientJsonRpcMessage`, `JsonRpcRequest`, `ClientRequest` and the
version; without the `Cow` the same functions translate.

<!-- repro: id=http-checks-10 patch=27 hunk=K crate=repro edition=2024
     expect="Internal error, please file an issue" -->
**Reproducer** (whole-crate translation; the form of PH02, PH03, PH04):

```rust
use std::borrow::Cow;

pub struct Version(pub Cow<'static, str>);
pub enum Inner { A(Version), B(u32) }
pub struct Req<R> { pub id: u32, pub request: R }
pub enum Msg<R> { Request(Req<R>), Note(u32) }

pub fn check(m: &Msg<Inner>) -> Result<(), u32> {
    let Msg::Request(r) = m else { return Ok(()) };
    if matches!(&r.request, Inner::A(_)) {
        return Ok(());
    }
    Err(r.id)
}
```

Result: Charon exit 0, Aeneas exit 1, "Internal error, please file an issue" (2026-12-19, run by
hand). The nested guard `matches!(m, Some(Msg::Request(r)) if matches!(&r.request, Inner::A(_)))`
(the form of lines 554–558) gives the same "Internal error" standalone; in rmcp it gives "Nested
borrows are not supported yet".

## Issue 11 (Aeneas): a let-chain on a borrowed enum, then another use of it (hunk K)

<!-- repro: id=http-checks-11 patch=27 hunk=K crate=repro edition=2024
     expect="\[Error\] Unreachable" -->
**Reproducer** (whole-crate translation; the form of PH08, lines 538–547, and of PH11):

```rust
use std::borrow::Cow;

pub struct Version(pub Cow<'static, str>);
pub enum Inner { A(Version), B(u32) }
pub struct Req<R> { pub id: u32, pub request: R }
pub enum Msg<R> { Request(Req<R>), Note(u32) }

fn callee(m: &Msg<Inner>) -> Result<(), u32> {
    let Msg::Request(r) = m else { return Ok(()) };
    if r.id == 0 { Err(2) } else { Ok(()) }
}

fn check_text(s: &str) -> Result<(), u32> {
    if s.is_empty() { Err(1) } else { Ok(()) }
}

pub fn reuse(m: &Msg<Inner>) -> Result<(), u32> {
    if let Msg::Request(r) = m
        && let Inner::A(v) = &r.request
    {
        check_text(&v.0)?;
    }
    callee(m)?;
    Ok(())
}
```

Result: Charon exit 0, Aeneas exit 1, "Unreachable" at the call of `callee` (2026-12-19, run by
hand).

**Retire when (Issues 10, 11):** both reproducers are FIXED and a re-translation of PH02–PH04, PH08
and PH11 with the original forms builds (the two PH08 forms without a reproducer are measured then).

**Draft issue text** (not filed):

> **Pattern matches on a borrowed enum with `Cow<'static, str>` payloads**
>
> For `enum Inner { A(Version), B(u32) }` with `struct Version(Cow<'static, str>)` inside `enum
> Msg<R> { Request(Req<R>), Note(u32) }`: `matches!(&r.request, Inner::A(_))` after `let
> Msg::Request(r) = m else { .. }` gives "Internal error, please file an issue"; a let-chain `if let
> Msg::Request(r) = m && let Inner::A(v) = &r.request { .. }` followed by another use of `m` gives
> "Unreachable". The same code with a `u32` payload instead of the `Cow` translates. Expected: a
> translation.

## Issue 12 (Aeneas): a method as a function value (hunks L1, L2)

**Effect here.** `message.is_some_and(message_has_per_request_protocol_version)` (line 535) and
`protocol_version.is_none_or(ProtocolVersion::has_initialize)` (`service.rs` line 205). The same
limitation as Issue 4, for a function and a method of the crate. Worked around by hunks L1 and L2:
a closure that calls it; the closure is what clippy's `redundant_closure` flags, so the patch adds
`#[allow(clippy::redundant_closure, reason = "..")]` on just the two `let` statements of
`is_legacy_request` whose closures clippy flags, L1's and the one of hunk K there (PHD9; L2's
closure calls a method; its lint, `redundant_closure_for_method_calls`, is pedantic and not
enabled).

<!-- repro: id=http-checks-12 patch=27 hunk=L1,L2 crate=repro edition=2024
     expect="\[Error\] Unimplemented" -->
**Reproducer** (whole-crate translation):

```rust
pub struct Version(pub u32);

impl Version {
    pub fn is_old(&self) -> bool {
        self.0 < 3
    }
}

pub fn legacy(version: Option<&Version>) -> bool {
    version.is_none_or(Version::is_old)
}
```

Result: Charon exit 0, Aeneas exit 1, "Unimplemented" on the `FnOnce` instance of `Version::is_old`
(2026-12-19, run by hand). With the closure `|version| version.is_old()` both exit 0.

**Retire when:** FIXED and a re-translation with the function items builds. Draft issue text: as
`subscriptions-5` (not filed).

## Last run

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `http-checks-1`, `http-checks-2`, `http-checks-3`,
`http-checks-4`, `http-checks-5`, `http-checks-6`, `http-checks-7`, `http-checks-8`,
`http-checks-9`, `http-checks-10`, `http-checks-11` and `http-checks-12` STILL PRESENT, the same
verdict, with the same Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f`
the same day. Per hunk: no retirement candidate. The hunks that no reproducer names, B1, B2, F, A, N
and G, were measured on 2026-12-29 with this toolchain by re-translating without each (record only,
human decision of 2026-12-29): the translation succeeds without each, but the `lake build` then
fails on the externals the hunk avoids (B1, B2 and N: the functions of the header and the types
`Context`, `Frame`, `Full`, 7 errors each; F: `alloc::fmt::format` with `Display`, `Borrow` and
`Join` instances, 24 errors; A: the externals of the header and, from its `!=`, the five `ne`, which
the header of patch 27 names only under G, 4 errors; G: the five `ne`, 7 errors, while its header's
reason, the `ne` field in every `PartialEq` instance record, is not reached, as the build fails
first), so each is kept; no retirement candidate (`../evidence/README.md`, "Hunk-deletion trials of
2026-12-29 (step 8, Aeneas nightly-2026.12.24-e70d34e)").

Pin bump SJ2 (2026-12-31): the markers of `http-checks-5`, `http-checks-6` and `http-checks-9` move
from `serde_json==1.0.157` to `serde_json==1.0.158` (as the draft text of Issue 5);
`scripts/aeneas-issues.sh http-checks-5 http-checks-6 http-checks-9` with
`nightly-2026.12.24-e70d34e`, once with the markers of 1.0.157 and once with those of 1.0.158 (the
locks resolving that version): STILL PRESENT in both runs, Charon exit 0 and Aeneas exit 1, 1 and 2,
the same messages. The marker change follows the standing rule SJ2a for pin bumps
(`../../docs/DECISIONS.md`, row SJ2a). Re-run in SJ2 fix round 1 (2026-12-31):
`scripts/aeneas-issues.sh` on the nine reproducers the bump moved (these three, `initialization-4`
and five of `aeneas-param-headers.md`), once at `ae0162d0` with the markers of 1.0.157 and once at
`6c0f2ca7` with those of 1.0.158 (the locks resolving that version), exit 0 each: the same verdicts
(all STILL PRESENT), Charon and Aeneas exit codes and messages (the logs compared with paths,
version strings, progress output (cargo's status lines included) and timings normalised); per hunk
in both runs: J and T keep, H
not decided (`http-checks-8` was not in the run); no retirement candidate.

Before 2026-12-29: `scripts/aeneas-issues.sh http-checks-1 .. http-checks-12` (the twelve IDs;
2026-12-19, pinned bundle `nightly-2026.12.08-0a8562f`, exit 0; again after translation review round
1, exit 0, the same outcomes, `http-checks-7` with Aeneas exit 2): all twelve STILL PRESENT; per
hunk: keep patch 27 D (`http-checks-1`, `http-checks-2`), H1, V1, V2 and W (`http-checks-3`), S1, S2
(`http-checks-4`), J (`http-checks-5`), T (`http-checks-6`), M (`http-checks-7`), H
(`http-checks-8`, `http-checks-9`), K (`http-checks-10`, `http-checks-11`), L1 and L2
(`http-checks-12`); no retirement candidate. B1, B2, F, A and N have no reproducer (a smaller trust
base, not an error), nor G (the linkage check, not an error); two of the PH08 forms of hunk K have
none either (see the measurement).
