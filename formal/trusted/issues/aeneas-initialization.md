# Translation blockers of the `model.rs` initialization and discovery API (I01–I35)

Status: **worked around** by translation patch 17 (`formal/trusted/patches/17-initialization.patch`,
adopted by human decision ID1, 2026-12-02). **No upstream issue filed** as of 2026-12-02; the drafts
below are not filed. Measured 2026-12-02 with Aeneas `nightly-2026.11.28-b434e6e` (the pin until
2026-12-11), Charon 0.1.329, Rust `nightly-2026-11-25`, Lean `v4.36.0`. The crate measurement
translates the copy of upstream `7caec76` with patches 01–16 (`scripts/apply-patches.sh`) and the 35
start points I01–I35, with the options of `scripts/aeneas-translate.sh`. The standalone reproducers
are one-file crates (`[package] name = "repro"`, `edition = "2024"`, an empty `[workspace]`; no
dependency unless `deps` says otherwise), translated as `scripts/aeneas-issues.sh` runs them
(`charon cargo --preset=aeneas --dest-file <id>.llbc <charon>`, then `aeneas -backend lean -dest out
<id>.llbc`, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`; on macOS `DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`);
the scratch directories that held them are not kept. Each was run on 2026-12-02 with the result
stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `initialization-1`, `initialization-2`, `initialization-3`,
`initialization-4` and `initialization-5` STILL PRESENT, the same verdict, with the same Charon and
Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f` the same day. The workaround is
still needed. The hunks of the patch that no reproducer names were re-measured on 2026-12-29 with
this toolchain by re-translating without each (record only, human decision of 2026-12-29), with the
results of 2026-12-12: D1 still needed (Aeneas exit 2 on the derived `Deserialize` visitors, then
the fatal "Can't get the list of fields of this adt"); D2 translates without it, but the template
gains the six externals of the header and the `lake build` fails (8 errors), so it is kept; no
retirement candidate (`../evidence/README.md`, "Hunk-deletion trials of 2026-12-29 (step 8, Aeneas
nightly-2026.12.24-e70d34e)").

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `initialization-1`, `initialization-2`, `initialization-3`,
`initialization-4`, `initialization-5` STILL PRESENT, the same verdict as with
`nightly-2026.11.28-b434e6e`. The workaround is still needed. The hunks of the patch that no
reproducer names were re-measured on 2026-12-12 with the same toolchain by re-translating without
each (human decision AU7; record only, human decision AU10): D1 still needed (Aeneas exit 2:
"Internal error", "Inconsistent projection" and "Unimplemented" on the derived `Deserialize`
visitors, then the fatal "Can't get the list of fields of this adt"); D2 translates without it, but
the template gains the six externals of the header and the `lake build` fails (8 errors), so it is
kept; no retirement candidate (`../evidence/README.md`, "Hunk-deletion trials of 2026-12-12 (AU7)").

Measurement (2026-12-02). With the unmodified `model.rs` and the 35 start points, Charon exits 0
and Aeneas exits 2: "Internal error: please file an issue" and "Inconsistent projection" (a
`PtrMetadata` projection of a `&[u8]`) in the field visitors of the derived `Deserialize` of
`Implementation`, `Icon` and `IconTheme` (`model.rs` lines 1618, 1638, 1687 of the patched copy),
"Unimplemented" on their `deserialize`, reached through `serde_json::from_value` in the private
`server_info_from_meta` (I16, I22; Issue 2), "Internal error, please file an issue" on the
`take_while` closure of `ProtocolVersion::known_up_to` (I04, `model.rs` lines 268:24-268:66;
Issue 1), then the fatal `Invalid_argument("Can't get the list of fields of this adt ...")` on the
opaque enum `serde_core::de::Unexpected` (from `InterpExpressions.eval_rvalue_aggregate`); no file
is written. With hunks D1 and D2 (the two `serde_json` calls in the opaque module `prim`) and the
upstream `known_up_to`, only Issue 1 remains. With patch 17 (also hunk K1) Charon and Aeneas exit 0,
the 35 targets have real bodies, and the template declares two new externals, the two `prim`
wrappers, with models in the section "`model.rs` initialization and discovery API" of
`formal/trusted/Rmcp/FunsExternal.lean`. Without hunk D2 alone, Aeneas also exits 0, but the
derived `Serialize` impls of `Implementation`, `Icon` and `IconTheme` are translated and the
template declares six externals with no exact model (the generic `serde_json::to_value`, the
`Serialize` of `String`, `Option` and `Vec`, the default `SerializeStruct::skip_field` and the
`Debug` of `serde_json::Error`); D2 keeps the reviewed opaque encoding of patch 09.

## Issue 1 (Aeneas): internal error on the `take_while` closure (hunk K1)

**Effect here.** I04 `ProtocolVersion::known_up_to` (`model.rs` lines 263–269 at `7caec76`)
counts `Self::KNOWN_VERSIONS.iter().take_while(|version| version.as_str() <= max.as_str())`. Aeneas
stops on the closure's `FnMut::call_mut` (its argument is `&&ProtocolVersion`, and
`ProtocolVersion` holds a `Cow<'static, str>`) with "Internal error, please file an issue", and
then on `known_up_to` itself. Loops written in place of the chain hit nested borrows as long as
the loop state holds a borrow of a value that holds a borrow (Issue 1b); hunk K1 therefore moves
the loop into a private helper `count_known_up_to(max: &str)` whose state is the index and the
`&str`, and reads the constant only in a second, loop-free helper `known_at_most(index, max)`.

<!-- repro: id=initialization-1 patch=17 hunk=K1 crate=repro edition=2024
     expect="Internal error, please file an issue"
     expect="Could not translate the body of function 'repro::\{repro::ProtocolVersion\}::known_up_to" -->
**Reproducer** (whole-crate translation):

```rust
use std::borrow::Cow;

pub struct ProtocolVersion(Cow<'static, str>);

impl ProtocolVersion {
    pub const A: Self = Self(Cow::Borrowed("2024-11-05"));
    pub const B: Self = Self(Cow::Borrowed("2025-03-26"));
    pub const KNOWN_VERSIONS: &[Self] = &[Self::A, Self::B];

    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub fn known_up_to(max: &Self) -> &'static [Self] {
        let count = Self::KNOWN_VERSIONS
            .iter()
            .take_while(|version| version.as_str() <= max.as_str())
            .count();
        &Self::KNOWN_VERSIONS[..count]
    }
}
```

Result: Charon exit 0, Aeneas exit 1: "Internal error, please file an issue" at `src/lib.rs` lines
17:24-17:66 (the closure), "Could not translate the body of function
'repro::{repro::ProtocolVersion}::known_up_to::{impl core::ops::function::FnMut<(&'_3 &'_1
repro::ProtocolVersion,), bool> ...}::call_mut", then "Internal error, please file an issue" at lines 14:4-20:5 for `known_up_to`.

**Retire when:** this reproducer is FIXED; then hunk K1 can go back to the upstream chain
(`initialization-2` and `initialization-3` are alternative forms, not the upstream code).

**Draft issue text** (not filed): "Internal error on a `take_while` closure over
`slice::Iter<'_, T>` where `T` holds a `Cow<'static, str>`. Reproducer above (no dependency).
Expected: a translation of the closure and of the caller (the `take_while` and `count` of the
library, or a clear 'unsupported' message naming the construct)."

### Issue 1b (Aeneas): nested borrows in the loop forms (alternative forms, not adopted)

<!-- repro: id=initialization-2 patch=none crate=repro edition=2024
     note="a while loop over the &[Self] constant (state: the index); hunk K1 reads the constant only in the loop-free helper known_at_most"
     expect="Found a case of unsupported nested borrows" -->
**Reproducer** (the loop reads the constant `&[Self]`; `max` is converted to `&str` first):

```rust
use std::borrow::Cow;

pub struct ProtocolVersion(Cow<'static, str>);

impl ProtocolVersion {
    pub const A: Self = Self(Cow::Borrowed("2024-11-05"));
    pub const B: Self = Self(Cow::Borrowed("2025-03-26"));
    pub const KNOWN_VERSIONS: &[Self] = &[Self::A, Self::B];

    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub fn known_up_to(max: &Self) -> &'static [Self] {
        let max = max.as_str();
        let mut count = 0;
        while count < Self::KNOWN_VERSIONS.len() && Self::KNOWN_VERSIONS[count].as_str() <= max {
            count += 1;
        }
        &Self::KNOWN_VERSIONS[..count]
    }
}
```

Result: Charon exit 0, Aeneas exit 1: "Found a case of unsupported nested borrows" for
`known_up_to`. The same with a `for version in Self::KNOWN_VERSIONS` loop and `break`, with the
loop over `let versions = Self::KNOWN_VERSIONS`, and with the loop and the comparison in one
helper `count_known_up_to(max: &str)`.

<!-- repro: id=initialization-3 patch=none crate=repro edition=2024
     note="the loop of hunk K1 in known_up_to itself, over a &str borrowed from the &Self argument; hunk K1 moves it into the helper count_known_up_to"
     expect="Could not match the contexts" -->
**Reproducer** (the loop of hunk K1 inside `known_up_to`, its `&str` borrowed from `max: &Self`):

```rust
use std::borrow::Cow;

pub struct ProtocolVersion(Cow<'static, str>);

impl ProtocolVersion {
    pub const A: Self = Self(Cow::Borrowed("2024-11-05"));
    pub const B: Self = Self(Cow::Borrowed("2025-03-26"));
    pub const KNOWN_VERSIONS: &[Self] = &[Self::A, Self::B];

    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub fn known_up_to(max: &Self) -> &'static [Self] {
        let max = max.as_str();
        let mut count = 0;
        while Self::known_at_most(count, max) {
            count += 1;
        }
        &Self::KNOWN_VERSIONS[..count]
    }

    fn known_at_most(index: usize, max: &str) -> bool {
        index < Self::KNOWN_VERSIONS.len() && Self::KNOWN_VERSIONS[index].as_str() <= max
    }
}
```

Result: Charon exit 0, Aeneas exit 1: "Could not match the contexts" at the loop. With the loop in
the separate function `count_known_up_to(max: &str) -> usize` (hunk K1) Aeneas exits 0.

## Issue 2 (Aeneas): the derived `Deserialize` visitors do not translate (hunks D1, D2)

**Effect here.** `DiscoverResult::server_info` (I16), and through it
`ServerPeerInfo::from_discover_result` (I22), call the private `server_info_from_meta`, which
decodes with `serde_json::from_value(value.clone()).ok()`; `DiscoverResult::set_server_info` (I17),
and through it I18 and I19, call `set_server_info_on_meta`, which encodes with
`serde_json::to_value(server_info).expect(..)`. `from_value::<Implementation>` makes Charon
translate the derived `Deserialize` of `Implementation`, `Icon` and `IconTheme`, on whose visitors
Aeneas fails (measurement above). Even if they translated, the generic `serde_json::from_value` and
`to_value` (opaque crate `serde_json`) would need models over an arbitrary `Deserialize` or
`Serialize` instance, which the trusted base does not have (patch 09 wraps the same serde calls of
`meta.rs` for this reason). Worked around by hunks D1 and D2: the two original expressions in the
opaque module `rmcp::model::prim` (of patch 15), modelled as `ok` of an opaque outcome.

<!-- repro: id=initialization-4 patch=none crate=repro edition=2024
     deps="serde==1.0.230,serde_derive==1.0.230,serde_json==1.0.158"
     charon="--opaque serde_json --opaque serde_core --exclude serde"
     note="hunks D1 and D2 stay while serde_json and serde_core are opaque (no model of the generic from_value/to_value), as the serde prim wrappers of patch 09; this reproducer shows the Aeneas errors on the derived visitors"
     expect="Inconsistent projection" expect="Unimplemented" -->
**Reproducer** (whole-crate translation; dependencies `serde = "=1.0.230"`, `serde_derive =
"=1.0.230"` (the derive macro without the `derive` feature of `serde`, which the `deps` field cannot
enable) and `serde_json = "=1.0.158"`, the versions of the rmcp translation):

```rust
use serde_derive::Deserialize;
use serde_json::Value;

#[derive(Deserialize)]
pub struct Implementation {
    pub name: String,
    pub title: Option<String>,
}

pub fn decode(value: &Value) -> Option<Implementation> {
    serde_json::from_value(value.clone()).ok()
}
```

Result: Charon exit 0, Aeneas exit 1: "Internal error: please file an issue" and "Ignoring the
body of '...Visitor... visit_...'", "Inconsistent projection: - pe:
Generated_Expressions.PtrMetadata" (a `&[u8]`), and "Unimplemented" for
`repro::_::{impl serde_core::de::Deserialize<'de> for repro::Implementation}::deserialize`.
Measured on 2026-12-02 with `serde_json = "=1.0.154"`, the pin then; re-run on 2026-12-07 with
`serde_json = "=1.0.157"` (pin bump SJ1; `scripts/aeneas-issues.sh initialization-4`, the bundle
above, the lock resolving `serde_json 1.0.157`): STILL PRESENT, Charon exit 0, Aeneas exit 1, the
same messages. `serde`, `serde_core` and `serde_derive` 1.0.229 were then yanked from crates.io, and
with `=1.0.229` Charon exits 1 (cargo: "failed to select a version for the requirement `serde =
"=1.0.229"`, version 1.0.229 is yanked"); re-run on 2026-12-09 with `serde`/`serde_derive`
`=1.0.230` (pin bump SP1; the lock resolving `serde`, `serde_core`, `serde_derive` 1.0.230 and
`serde_json 1.0.157`): STILL PRESENT, Charon exit 0, Aeneas exit 1, the same messages. Re-run on
2026-12-31 with `serde_json = "=1.0.158"` (pin bump SJ2; `scripts/aeneas-issues.sh
initialization-4`, bundle `nightly-2026.12.24-e70d34e`, the lock resolving `serde_json 1.0.158`, and
once more with the marker of 1.0.157 as a control): STILL PRESENT, Charon exit 0, Aeneas exit 1, the
same messages in both runs. The marker change follows the standing rule SJ2a for pin bumps
(`../../docs/DECISIONS.md`, row SJ2a); `initialization-4` names no hunk (`patch=none`), so it enters
no per-hunk summary. Re-run in SJ2 fix round 1 (2026-12-31) with the other eight reproducers the
bump moved (`scripts/aeneas-issues.sh`, once at `ae0162d0` with the marker of 1.0.157 and once at
`6c0f2ca7` with that of 1.0.158, the locks resolving that version, exit 0 each): STILL PRESENT,
Charon exit 0, Aeneas exit 1, the same messages in both runs.

**Retire when:** never by an Aeneas fix alone: D1 and D2 stay while `serde_json` and `serde_core`
are opaque (as the serde wrappers of patch 09).

**Draft issue text** (not filed): "Derived `serde::Deserialize` of a struct with `String` and
`Option<String>` fields (serde 1.0.230, `serde_json`/`serde_core` opaque, `serde` excluded): the
field visitor's `visit_bytes` fails with 'Inconsistent projection' (`PtrMetadata` of a `&[u8]`),
and `deserialize` with 'Unimplemented'; in a larger crate the translation then stops with
`Invalid_argument("Can't get the list of fields of this adt")` for the opaque enum
`serde_core::de::Unexpected`. Reproducer above."

## Issue 3 (Aeneas): a function item passed to `Option::and_then` (the closure of hunk D1)

**Effect here.** Hunk D1 calls the new `prim` function through the closure `|value|
prim::implementation_from_value(value)`, as upstream had a closure there, with
`#[allow(clippy::redundant_closure)]`; clippy (`-D warnings`) asks for the function item, which
Aeneas cannot translate (the `FnOnce` impl of a function item with a higher-ranked lifetime), as
Issue 2 of [`aeneas-task.md`](aeneas-task.md) and Issue 1 of [`aeneas-prompt.md`](aeneas-prompt.md).

<!-- repro: id=initialization-5 patch=none crate=repro edition=2024
     charon="--opaque repro::prim"
     note="the function-item form of the closure of hunk D1, not adopted; hunk D1 keeps the closure with #[allow(clippy::redundant_closure)]"
     expect="Could not translate the function signature of 'repro::prim::\{impl core::ops::function::FnOnce" -->
**Reproducer** (whole-crate translation, `prim` opaque as in rmcp):

```rust
pub struct Meta(pub Vec<(u32, u32)>);

mod prim {
    pub(super) fn decode(value: &u32) -> Option<u64> {
        Some(*value as u64)
    }
}

fn get(meta: &Meta, key: u32) -> Option<&u32> {
    match meta.0.first() {
        Some((k, v)) if *k == key => Some(v),
        _ => None,
    }
}

pub fn server_info(meta: &Meta) -> Option<u64> {
    get(meta, 1).and_then(prim::decode)
}
```

Result: Charon exit 0, Aeneas exit 1: "Unimplemented" and "Could not translate the function
signature of 'repro::prim::{impl core::ops::function::FnOnce<(&'_0 u32,),
core::option::Option<u64>> for for<'_0_1> repro::prim::decode<'_0_1>}::call_once'", then
"Unimplemented" in `server_info`, whose body is generated as `sorry`.
