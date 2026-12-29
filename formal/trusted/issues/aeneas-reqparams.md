# Translation blockers of the request/notification parameter builders of `model.rs` (RP01–RP43)

Status: **worked around** by translation patch 20 (`formal/trusted/patches/20-reqparams.patch`,
human decision RPD1, 2026-12-04: adopted as drafted; scope RP01–RP43 by RPD2 and RPD3, linkage of
RP26, RP27 by lead decision RPD4). **No upstream issue filed** as of 2026-12-04; the drafts below
are not filed. Measured 2026-12-04 with Aeneas `nightly-2026.11.28-b434e6e`, Charon 0.1.329, Rust
`nightly-2026-11-25`, Lean `v4.36.0`. The crate measurements translate the copy of upstream
`7caec76` with patches 01–19 (`scripts/apply-patches.sh`) with the options of
`scripts/aeneas-translate.sh` and the RP start points (45 measured, including the `Deref` and
`DerefMut` impls of `SubscriptionsListenResultMeta`, which RPD2 left out; 43 targets). The
standalone reproducers are one-file crates (`[package] name = "mini"`, `edition = "2021"`,
dependencies `serde = "1"` and `serde_json = "1"` (1.0.154), an empty `[workspace]`), translated by
`scripts/aeneas-issues.sh` with `--opaque serde_json --opaque serde_core --exclude serde`; their
sources are below.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `reqparams-1` and `reqparams-2` STILL PRESENT, the same
verdict, with the same Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f`
the same day. The workaround is still needed.

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `reqparams-1`, `reqparams-2` STILL PRESENT, the same verdict
as with `nightly-2026.11.28-b434e6e`. The workaround is still needed.

Of the 45 start points measured, 39 translate from the unmodified source (37 of the 43 targets,
and the two `Deref` impls left out by RPD2). Two need no hunk but reach the
patch-17 helpers (RP26, RP27 `SubscriptionsListenResultMeta::{server_info, set_server_info}`, which
call `server_info_from_meta` and `set_server_info_on_meta`; without patch 17 those stop Aeneas,
`initialization-4`). Four need patch 20: RP23 `SubscriptionsListenResultMeta::new` and RP25
`set_subscription_id` (Issue 2, hunk S1), RP24 `subscription_id` (Issue 1, hunk S2), and RP29
`SubscriptionsListenResult::complete`, which calls RP23.

## Issue 1 (Charon): reading the discriminant of an opaque enum in a local `Deserialize` impl

**Effect here.** `SubscriptionsListenResultMeta::subscription_id` (RP24) calls
`RequestId::deserialize(value).ok()` on a `&Value`. That reaches the hand-written
`impl<'de> Deserialize<'de> for NumberOrString` (`model.rs` lines 361–390 at `7caec76`), whose body
deserializes a `serde_json::Value` and `match`es on it. `serde_json` is opaque in the rmcp settings,
so Charon warns "reading the discriminant of an opaque enum. Add `--include
serde_json::value::Value` to the `charon` arguments to translate this enum." at line 382 of the
patch-01..19 copy of `model.rs` (upstream line 367, the `match value`) and flags the LLBC with
`has_errors`, so `scripts/aeneas-translate.sh` stops ("charon reported errors"). The same expression
on the same deserializer is the opaque `meta::prim::decode_request_id` of patch 09 (hunk M4,
`meta-7` of `aeneas-meta.md`; `meta-1` until 2026-12-29); hunk S2 moves it, unchanged, into
`prim::request_id_from_value`. Making `serde_json` transparent is not an option (it is opaque by
plan Section 4; its models cite it).

<!-- repro: id=reqparams-1 patch=20 hunk=S2 crate=mini edition=2021 deps=serde=1,serde_json=1.0.154 cargo="--config profile.dev.overflow-checks=true" charon="--opaque serde_json --opaque serde_core --exclude serde" expect="reading the discriminant of an opaque enum" -->
**Reproducer** (with `--opaque serde_json --opaque serde_core --exclude serde`):

```rust
use serde::{Deserialize, Deserializer};
use serde_json::Value;

pub enum Id {
    Number(i64),
    Text(String),
}

impl<'de> Deserialize<'de> for Id {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value: Value = Deserialize::deserialize(deserializer)?;
        match value {
            Value::String(s) => Ok(Id::Text(s)),
            _ => Err(serde::de::Error::custom("expected a string")),
        }
    }
}

pub fn decode(value: &Value) -> Option<Id> {
    Id::deserialize(value).ok()
}
```

Charon: the warning above at the `match value`, and the LLBC flagged with errors.

**Draft issue (Charon).** *Title:* reading the discriminant of an enum of an opaque crate fails the
crate. *Body:* the reproducer above; expected: a `match` on a value of an opaque enum either
translated (the variants are public and the enum is not `#[non_exhaustive]`) or the function marked
opaque, without failing the whole crate; actual: the warning and `has_errors`. Versions as above.

## Issue 2 (Aeneas): building variants of `serde_json::Value` of the opaque crate

**Effect here.** RP23 `SubscriptionsListenResultMeta::new` and RP25 `set_subscription_id` call
`subscription_id.into_json_value()` (`model.rs` lines 314–319 at `7caec76`), which builds
`Value::Number(serde_json::Number::from(n))` or `Value::String(s.to_string())`. Charon passes;
Aeneas aborts with the fatal `Invalid_argument("Can't get the list of fields of this adt: …
serde_json … Value …")` (exit 2), as `meta-4` (patch 09 hunks M2, M5), `tool-1` (patch 11) and
`toolcall-3` (patch 19). Hunk S1 moves the call, unchanged, into `prim::request_id_to_value`.
Retiring S1 needs more than this issue fixed: `into_json_value` also calls `s.to_string()` on an
`Arc<str>`, i.e. `ToString` through `Display` and the Aeneas `core::fmt::Formatter`, which carries
no written text (as `content-1`, patch 12 hunk C1), so S1 retires only when `reqparams-2` (and
`meta-4`) and `content-1` are FIXED, or `ToString` through `Display for Arc<str>` gets an exact
model. The reproducer below keeps the `Arc<str>` form of the upstream code.

<!-- repro: id=reqparams-2 patch=20 hunk=S1 crate=mini edition=2021 deps=serde=1,serde_json=1.0.154 cargo="--config profile.dev.overflow-checks=true" charon="--opaque serde_json --opaque serde_core --exclude serde" expect="Can't get the list of fields of this adt"
     note="S1 also needs content-1 FIXED (ToString of Arc<str> through the Aeneas Formatter);
     see patches/README.md row 20" -->
**Reproducer** (with `--opaque serde_json --opaque serde_core --exclude serde`):

```rust
use serde_json::Value;
use std::sync::Arc;

pub enum Id {
    Number(i64),
    Text(Arc<str>),
}

impl Id {
    pub fn into_json_value(self) -> Value {
        match self {
            Id::Number(n) => Value::Number(serde_json::Number::from(n)),
            Id::Text(s) => Value::String(s.to_string()),
        }
    }
}
```

Aeneas: the fatal error above, exit 2.

**Draft issue (Aeneas).** As `meta-4` (`aeneas-meta.md`, Issue 4); not filed separately.

## Measured, no hunk needed
- Hunk S2 keeps the closure `|value| prim::request_id_from_value(value)`: with the function item
  `.and_then(prim::request_id_from_value)` instead, Aeneas reports "Unimplemented" and "Internal
  error: please file an issue" and exits 1 (measured 2026-12-04; as `meta-2`, Issue 2 of
  `aeneas-meta.md`, and hunk D1 of patch 17), so `#[allow(clippy::redundant_closure)]` stays on the
  method.

- The `Deref` and `DerefMut` impls of `SubscriptionsListenResultMeta` translate unmodified (`ok
  self`, and the pair with the identity back-function); they are not targets (human decisions RPD2,
  RPD3, 2026-12-04).
- The `Default` impls that `paginated_result!` generates for `ListResourcesResult`,
  `ListResourceTemplatesResult` and `ListPromptsResult` (RP05, RP09, RP32) translate unmodified, as
  do `with_all_items`, `with_ttl_ms` and `with_cache_scope` of each expansion.
- The `f64` fields of `ProgressNotificationParam` (RP02, RP03) are only moved (`F64` abstract,
  decision XD3; as OD5).
