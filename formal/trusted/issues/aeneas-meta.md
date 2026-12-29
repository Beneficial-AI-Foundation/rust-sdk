# Translation blockers of the `_meta` helpers of `meta.rs` (Y01–Y27)

Status: **worked around** by translation patch 09 (`formal/trusted/patches/09-meta.patch`, human
decisions YD1 and YD2, 2026-11-29). **No upstream issue filed** as of 2026-11-29; the drafts below
are not filed. Measured 2026-11-29 with Aeneas `nightly-2026.11.24-fb44cb4` (the pin then),
Charon 0.1.324, Rust `nightly-2026-09-17`, Lean `v4.36.0`. The crate measurements translate the
copy of upstream `7caec76` with patches 01–08 (`scripts/apply-patches.sh`) with the options of
`scripts/aeneas-translate.sh`. The standalone reproducers are one-file crates (`[package] name =
"mini"`, `edition = "2021"`, dependencies `serde = "1"` and `serde_json = "1"` (1.0.154), an empty
`[workspace]`), translated with the bundle's
`charon cargo --preset=aeneas --dest-file mini.llbc [--opaque serde_json --opaque serde_core --exclude serde] -- --config profile.dev.overflow-checks=true`
and `aeneas -backend lean -dest out mini.llbc` (`RUSTUP_TOOLCHAIN=nightly-2026-09-17`; on macOS
`DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`); their sources are below (the scratch directories that held
them are not kept). Every reproducer was re-run on 2026-11-29 with the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `meta-2`, `meta-3`, `meta-4` and `meta-5` STILL PRESENT, the
same verdict, with the same Charon and Aeneas exit codes, as in a run with
`nightly-2026.12.08-0a8562f` the same day. `meta-1` FIXED: Charon 0.1.343 includes Charon PR #1721
("Fix incorrect binder handling"), which closed Charon issue #1717 ("could not find region"); Charon
and Aeneas exit 0, and the closure of `decode` calls `deserialize` of the `Deserialize` instance
with the deserializer instance of `&Value`. The per-hunk summary therefore named hunk M4 a
retirement candidate. The in-context trial (patch 09 with only M4 reverted: the generic
`decode_value` and `insert_serialized` of upstream and their eleven callers, the module `prim` kept,
the Charon settings unchanged) shows M4 still needed: Charon exits 0 but flags the LLBC with
"reading the discriminant of an opaque enum" at `model.rs` 382 (the `Deserialize` of
`NumberOrString`, as `reqparams-1`), so `scripts/aeneas-translate.sh` stops with exit 1 before
Aeneas; Aeneas run by hand on that LLBC exits 2, with "Unimplemented", "Inconsistent projection",
"Internal error" and "Improperly typed constant value" errors, ignores the bodies of the derived
`Deserialize` visitors of `Implementation`, `Icon`, `ClientCapabilities`, `RootsCapabilities`,
`SamplingCapability`, `ElicitationCapability` and `FormElicitationCapability`, and stops on "Can't
get the list of fields of this adt" (`serde_core::de::Unexpected`): the reasons in the header of
patch 09 other than the region error. M4 stays while `serde_json` and `serde_core` are opaque
(record: `../evidence/README.md`, "Aeneas upgrade of 2026-12-29"). Since then (AU13b) `meta-1` is
`patch=none`, and the new reproducer `meta-7` of Issue 7 (the generic `decode` of Issue 1 called
with the `Deserialize` impl of `reqparams-1`, which matches on the opaque `Value`) names M4: STILL
PRESENT with `nightly-2026.12.24-e70d34e` (Charon exit 0, Aeneas exit 1) and with
`nightly-2026.12.08-0a8562f` (the same exit codes, with the four region warnings of Issue 1 as
well), both run 2026-12-29, so the per-hunk summary keeps M4. Issue 6 (no standalone reproducer) was
not re-run by the script; its hunk M3, the only hunk of the patch that no reproducer names, was
re-measured in context on 2026-12-29 with this toolchain by re-translating without it (record only,
human decision of 2026-12-29): Issue 6 is still present, as on 2026-12-12 (the translation succeeds,
but the `lake build` fails with 10 errors: the type `serde_json::map::IntoIter` unknown, `collect`,
`all`, `any` not fields of `Iterator`), so M3 is kept; no retirement candidate
(`../evidence/README.md`, "Hunk-deletion trials of 2026-12-29 (step 8, Aeneas
nightly-2026.12.24-e70d34e)"). The other workarounds are still needed.

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `meta-1`, `meta-2`, `meta-3`, `meta-4`, `meta-5` STILL
PRESENT, the same verdict as with `nightly-2026.11.28-b434e6e`. Issue 6 (no standalone reproducer)
was not re-run by the script; its hunk M3 was re-measured in context on 2026-12-12: still present.
The workaround is still needed. The hunks of the patch that no reproducer names were re-measured on
2026-12-12 with the same toolchain by re-translating without each (human decision AU7; record only,
human decision AU10): M3 translates without it, but the `lake build` fails (10 errors: the type
`serde_json::map::IntoIter` unknown, `collect`, `all`, `any` not fields of `Iterator`), so it is
kept (Issue 6, still present, and no model of the type `serde_json::map::IntoIter`); no retirement
candidate under step 8 (`../evidence/README.md`, "Hunk-deletion trials of 2026-12-12 (AU7)").

**Still present with `nightly-2026.11.28-b434e6e`** (re-run 2026-11-29 for the Aeneas upgrade,
human decision AU1; Charon 0.1.329, Rust `nightly-2026-11-25`, Lean `v4.36.0`): the standalone
reproducers of Issues 1–5 give the same result (four "could not find region" warnings;
"Unimplemented"; "Can't end abstraction"; the fatal "Can't get the list of fields", exit 2;
"Nested borrows"). Issue 6 has no standalone reproducer and was not re-run. Patch 09 is still
needed.

## Issue 1 (Charon): `T::deserialize(&Value)` with `T: for<'de> Deserialize<'de>` loses a region

**Effect here.** `MetaObject::decode_value` (private; reached from Y12, Y14, Y16, Y18, Y20, Y22,
Y25) is generic over `T: for<'de> Deserialize<'de>`. Charon warns "Unexpected error: could not find
region '2_0" and flags the LLBC with errors; the derived `Deserialize` impls it pulls in then stop
Aeneas in several ways ("Unimplemented", "Inconsistent projection" on `PtrMetadata`, "Internal
error" in `visit_map`, "Unexpected error" reading the discriminant of `serde_json::Value`,
"Improperly typed constant value" for an `f64` constant, and finally "Can't get the list of fields"
of `serde_core::de::Unexpected`). Worked around by the opaque wrappers `prim::decode_*` and the
decoder closure parameter of `decode_value` (hunk M4); the `Serialize` side likewise by
`prim::encode_*`.

<!-- repro: id=meta-1 patch=none crate=mini edition=2021 deps=serde=1,serde_json=1.0.154
     note="FIXED by Charon 0.1.343 (Charon issue #1717, PR #1721); hunk M4 depends on meta-7"
     cargo="--config profile.dev.overflow-checks=true"
     charon="--opaque serde_json --opaque serde_core --exclude serde"
     expect="could not find region" -->
**Reproducer** (with `--opaque serde_json --opaque serde_core --exclude serde`):

```rust
use serde::Deserialize;
use serde_json::Value;

pub fn decode<T>(v: Option<&Value>) -> Option<T>
where
    T: for<'de> Deserialize<'de>,
{
    v.and_then(|value| T::deserialize(value).ok())
}
```

Charon: `warning: Unexpected error: could not find region '2_0` (four times, once `'1_0`), the LLBC
flagged with errors (Aeneas itself exits 0 on this small crate). Fixed in Charon 0.1.343 (Charon
PR #1721, which closed Charon issue #1717): `meta-1` FIXED with `nightly-2026.12.24-e70d34e`
(2026-12-29). Since then its marker is `patch=none` (AU13b): hunk M4 is still needed for the reason
of Issue 7 (`meta-7`).

**Draft issue (Charon).** *Title:* "could not find region" for a higher-ranked `Deserialize` bound
called on a reference. *Body:* the reproducer above; expected: the call `T::deserialize::<'_>(value)`
with the late-bound `'de` instantiated to the lifetime of `value`; actual: the warnings above and
`has_errors`. Versions as above.

## Issue 2 (Aeneas): a function item with a late-bound lifetime used as `FnOnce`

**Effect here.** `get_str` (private; Y02, Y04, Y06) is `self.0.get(field).and_then(Value::as_str)`.
Worked around by a `match` (hunk M1).

<!-- repro: id=meta-2 patch=09 hunk=M1 crate=mini edition=2021 deps=serde=1,serde_json=1.0.154 cargo="--config profile.dev.overflow-checks=true" expect="\[Error\] Unimplemented" -->
**Reproducer:**

```rust
pub struct V(pub String);
impl V {
    pub fn as_str(&self) -> Option<&str> { Some(&self.0) }
}
pub fn fn_item(o: Option<&V>) -> Option<&str> {
    o.and_then(V::as_str)
}
```

Aeneas: `[Error] Unimplemented` (four times) and `[Warn ] Could not translate the function signature
of 'mini::{mini::V}::{impl core::ops::function::FnOnce<(&'_0 mini::V,), core::option::Option<&'_0
str>> for for<'_0_1> mini::{mini::V}::as_str<'_0_1>}::call_once because of previous error`.

**Draft issue (Aeneas).** *Title:* "Unimplemented" for a function item with a late-bound lifetime
passed as `FnOnce`. *Body:* the reproducer; expected: the closure shim `call_once` translated as a
call of `as_str`; actual: as above.

## Issue 3 (Aeneas): a closure whose result borrows from its argument

**Effect here.** The closure form `self.0.get(field).and_then(|v| v.as_str())` of `get_str`, tried
instead of issue 2, fails too. Worked around by a `match` (hunk M1).

<!-- repro: id=meta-3 patch=none
     note="alternative form not adopted (a closure for the match of hunk M1 of patch 09);
     retirement of M1 depends on meta-2"
     crate=mini edition=2021 deps=serde=1,serde_json=1.0.154
     cargo="--config profile.dev.overflow-checks=true" expect="Can't end abstraction" -->
**Reproducer:**

```rust
pub struct V(pub String);
impl V {
    pub fn as_str(&self) -> Option<&str> { Some(&self.0) }
}
pub fn closure_borrow(o: Option<&V>) -> Option<&str> {
    o.and_then(|v| v.as_str())
}
```

Aeneas: `[Error] Can't end abstraction 4 as it is set as non-endable`, exit 1.

**Draft issue (Aeneas).** *Title:* "Can't end abstraction … non-endable" for a closure returning a
borrow of its argument (`Option::and_then(|v| v.as_str())`). *Body:* the reproducer; expected: the
closure's region tied to the argument's; actual: as above.

## Issue 4 (Aeneas): building a variant of an enum of an opaque crate

**Effect here.** `set_str` (private; Y03, Y05, Y07) and `set_protocol_version` (Y15) build
`Value::String(..)`; with `serde_json` opaque (signatures only) Aeneas aborts. Worked around by the
opaque wrapper `prim::string_value` (hunks M2, M5) and, in the Lean models, by the hand-written
mirror of `Value` (decision YD1).

<!-- repro: id=meta-4 patch=09 hunk=M2,M5 crate=mini edition=2021 deps=serde=1,serde_json=1.0.154 cargo="--config profile.dev.overflow-checks=true" charon="--opaque serde_json --opaque serde_core --exclude serde" expect="Can't get the list of fields of this adt" -->
**Reproducer** (with `--opaque serde_json --opaque serde_core --exclude serde`):

```rust
pub fn string_value(x: String) -> serde_json::Value {
    serde_json::Value::String(x)
}
```

Aeneas: `Fatal error: exception Invalid_argument("Can't get the list of fields of this adt: …
serde_json::value::Value …")` raised at `Charon__TypesUtils.type_decl_get_fields`
(`charon-ml/src/TypesUtils.ml` lines 84–86), exit 2.

**Draft issue (Aeneas).** *Title:* fatal "Can't get the list of fields of this adt" when constructing
a variant of an opaque enum. *Body:* the reproducer; expected: a call of the constructor of the
external type (whose definition the user provides in `TypesExternal.lean`) or a clean error
message; actual: an uncaught exception.

## Issue 5 (Aeneas): two pushes of `const &str` items into a `Vec<&'static str>`

**Effect here.** `missing_required_keys` (Y22) pushes `Self::META_KEY_PROTOCOL_VERSION` and
`Self::META_KEY_CLIENT_CAPABILITIES` conditionally. Worked around by binding the constants to locals
first (hunk M6).

<!-- repro: id=meta-5 patch=09 hunk=M6 crate=mini edition=2021 deps=serde=1,serde_json=1.0.154 cargo="--config profile.dev.overflow-checks=true" expect="Nested borrows are not supported yet" -->
**Reproducer:**

```rust
const A: &str = "a";
const B: &str = "b";
pub fn f(x: bool, y: bool) -> Vec<&'static str> {
    let mut v = Vec::new();
    if x { v.push(A); }
    if y { v.push(B); }
    v
}
```

Aeneas: `[Error] Nested borrows are not supported yet`, exit 1. With string literals instead of the
constants, or with a single push, it translates.

**Draft issue (Aeneas).** *Title:* "Nested borrows are not supported yet" for conditional pushes of
`const &'static str` items. *Body:* the reproducer and the two variants that translate.

## Issue 6 (Aeneas): `Iterator` instance of `serde_json::map::IntoIter` with fields `all`/`any`

**Effect here.** `MetaObject::extend` (Y08; Y23, Y27 call it) is `self.0.extend(other.0)`.
Measured 2026-11-29 on a scratch clone whose patch 09 keeps this line (every other hunk as
committed): `scripts/aeneas-translate.sh` exits 0, but the generated `Funs.lean` holds the instance
`serde_json.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPairStringValue` (`Iterator` of
`serde_json::map::IntoIter`, `map.rs` line 579, from the macro at line 1129) with the fields `all`
and `any`, which the `Iterator` structure of the Aeneas library does not have, over the type
`serde_json.map.IntoIter`, which no external model declares; `lake build Rmcp` fails with "Unknown
identifier `serde_json.map.IntoIter`", "`all` is not a field of structure
`core.iter.traits.iterator.Iterator`", the same for `any`, and "impl_def: could not resolve
recursive fields: [next]" (as for patch 08's `Map`/`Zip` adapters, `aeneas-elicitation-schema.md`).
Worked around by the opaque wrapper `prim::extend_map` (hunk M3). **No standalone reproducer**:
the one-file crate `pub fn extend_map(map: &mut serde_json::Map<String, serde_json::Value>, other:
serde_json::Map<String, serde_json::Value>) { map.extend(other); }` translates without this
instance (Aeneas exit 0).

**Draft issue (Aeneas).** As the patch-08 draft "Iterator instances of std adapters with fields the
library structure lacks"; add `serde_json::map::IntoIter` as a further instance.

## Issue 7 (Charon): `T::deserialize(&Value)` reaching a `match` on the opaque `Value`

**Effect here.** The other reason of hunk M4, left once Issue 1 was fixed (Charon 0.1.343): the
generic `decode_value` of upstream (`meta.rs` lines 319–324) instantiates `T::deserialize` on a
`&Value` with the `Deserialize` impls of the `_meta` fields (`insert_serialized`, lines 326–333, is
the `Serialize` side, `serde_json::to_value`); the one of `NumberOrString` (`model.rs` line 382 of
the patched copy) deserializes a `Value` and `match`es on it, and `serde_json` is opaque in the rmcp
settings, so Charon warns "reading the discriminant of an opaque enum" and flags the LLBC with
errors (as `reqparams-1` of `aeneas-reqparams.md`, Issue 1), and `scripts/aeneas-translate.sh` stops
before Aeneas. Worked around by the opaque wrappers `prim::decode_*` (hunk M4). The reproducer is
the generic `decode` of Issue 1 called with the type and `Deserialize` impl of `reqparams-1`,
translated from `decode_id` only (`--start-from mini::decode_id`), so that the impl is reached only
through `decode::<Id>` and `T::deserialize`, as in upstream's path. The trigger is the `match` on
the opaque `Value` in the impl reached through the generic decode, the same trigger as
`reqparams-1`, so the two change verdict together; that `T::deserialize` reaches such an impl in
rmcp is shown by the in-context trial. It does not cover M4's further failures in context, which
come after this one (Aeneas run by hand on the flagged LLBC of the in-context trial: the derived
`Deserialize` visitors, `visit_map`, and the fatal "Can't get the list of fields of this adt" on
`serde_core::de::Unexpected`), so M4's retirement still needs the in-context trial even when this
reproducer is FIXED.

<!-- repro: id=meta-7 patch=09 hunk=M4 crate=mini edition=2021 deps=serde=1,serde_json=1.0.154
     cargo="--config profile.dev.overflow-checks=true"
     charon="--opaque serde_json --opaque serde_core --exclude serde --start-from mini::decode_id"
     expect="reading the discriminant of an opaque enum" -->
**Reproducer** (with `--opaque serde_json --opaque serde_core --exclude serde` and
`--start-from mini::decode_id`):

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

pub fn decode<T>(v: Option<&Value>) -> Option<T>
where
    T: for<'de> Deserialize<'de>,
{
    v.and_then(|value| T::deserialize(value).ok())
}

pub fn decode_id(v: Option<&Value>) -> Option<Id> {
    decode::<Id>(v)
}
```
