# Translation blockers of the HTTP `Host` and `Origin` checks (HV01–HV11)

Status: **worked around** by translation patch 27 (`formal/trusted/patches/27-http-checks.patch`;
human decisions HVD1 and HVD2 of 2026-12-17: scope HV01–HV11 and the trust base, in translation
review). **No upstream issue filed** as of 2026-12-17; the drafts below are not filed. Measured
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

## Issue 3 (Aeneas): a `tracing` event inline (hunks H1, V1, V2)

**Effect here.** `parse_host_header` (lines 1318, 1323–1326, 1334), `validate_dns_rebinding_headers`
(1347–1350) and `validate_origin_header` (1370, 1374–1377, 1381–1384) log each refusal with
`tracing::warn!`. The macro expands to a callsite static that refers to its metadata and back,
which Aeneas rejects. Worked around by hunks H1, V1 and V2: each event moves into a function of the
opaque module `prim`, with `target:` set to the module path of `tower.rs`, so level, target, message
and fields stay; the Lean model is `ok ()` (the side effect a stated exception).

<!-- repro: id=http-checks-3 patch=27 hunk=H1,V1,V2 crate=repro edition=2024 deps=tracing=0.1.45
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

## Last run

`scripts/aeneas-issues.sh http-checks-1 http-checks-2 http-checks-3 http-checks-4` (2026-12-17,
pinned bundle `nightly-2026.12.08-0a8562f`, exit 0): all four STILL PRESENT; per hunk: keep patch 27
D (`http-checks-1`, `http-checks-2`), H1, V1, V2 (`http-checks-3`) and S1, S2 (`http-checks-4`); no
retirement candidate. B1 and B2 have no reproducer (a smaller trust base, not an error).
