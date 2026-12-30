# Translation blockers of the `capabilities.rs` builders (J01–J47)

Status: **worked around** by translation patch 14 (`formal/trusted/patches/14-capabilities.patch`;
human decision JD1, 2026-12-01). **No upstream issue filed** as of 2026-12-01; the drafts below are
not filed. Measured 2026-12-01 with Aeneas `nightly-2026.11.28-b434e6e` (the pin until 2026-12-11),
Charon 0.1.329, Rust `nightly-2026-11-25`, Lean `v4.36.0`. The crate measurement translates the copy
of upstream `7caec76` with patches 01–13 (`scripts/apply-patches.sh`) and the start points of the
candidate targets, with the options of `scripts/aeneas-translate.sh`. The standalone reproducers are
one-file crates (`[package] name = "repro"`, `edition = "2024"`, no dependency, an empty
`[workspace]`), translated as `scripts/aeneas-issues.sh` runs them
(`charon cargo --preset=aeneas --dest-file <id>.llbc`, then
`aeneas -backend lean -dest out <id>.llbc`, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`; on macOS
`DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`); the scratch directories that held them are not kept. Each
reproducer was run on 2026-12-01 with `scripts/aeneas-issues.sh` and the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `capabilities-1` and `capabilities-2` STILL PRESENT, the same
verdict, with the same Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f`
the same day. The workaround is still needed.

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `capabilities-1`, `capabilities-2` STILL PRESENT, the same
verdict as with `nightly-2026.11.28-b434e6e`. The workaround is still needed.

Measurement (2026-12-01). With the unmodified `capabilities.rs` and the 47 start points of J01–J47,
Charon exits 0 and Aeneas exits 1: "Arrow types are not supported yet" for
`ServerCapabilitiesBuilder::enable_tasks` (lines 448–453) and
`ClientCapabilitiesBuilder::enable_tasks` (lines 502–507), which are not generated (Issue 1); the
other 45 targets translate. With hunk C1 of patch 14 (the closure `|| ExtensionCapabilities::new()`)
both translate, but call the blanket `ToString` of `str` (Issue 2, the gap of Issue 1 of
[`aeneas-content.md`](aeneas-content.md)), which has no exact model; with hunk C2 (`to_owned`)
Aeneas exits 0, all 47 targets have a real body and no `sorry`.

Not worked around (not targets of this cycle, human decision JD3): `ServerCapabilities::skills`
(lines 258–261), and through it `supports_skills` and `supports_directory_read` (lines 264–271),
make Aeneas abort ("Fatal error: exception Invalid_argument("Can't get the list of fields of this
adt" for the opaque enum `serde_json::value::Value`), the construction of `Value::Object` as
[`aeneas-tool.md`](aeneas-tool.md) Issue 1 and `meta-4`) after "Unimplemented" and "Inconsistent
projection" in the derived `Deserialize` of `SkillsCapability` (`skill.rs` line 34, reached through
`serde_json::from_value`); `ServerCapabilitiesBuilder::{enable_skills,
enable_skills_with_directory_read}` reach the private `enable_skills_with` (lines 468–476), whose
`let Ok(Value::Object(settings)) = serde_json::to_value(skills) else { unreachable!(..) }` makes
Charon flag the LLBC ("reading the discriminant of an opaque enum", line 469). Both are serde, which
is opaque in the translation; they need a `prim` wrapper and a model, not an Aeneas fix, so they get
no reproducer here.

## Issue 1 (Aeneas): an associated function item passed as `FnOnce` (hunk C1)

**Effect here.** J30 `ServerCapabilitiesBuilder::enable_tasks` and J44
`ClientCapabilitiesBuilder::enable_tasks` (`capabilities.rs` lines 450 and 504 upstream) create
the extension map with `self.extensions.get_or_insert_with(ExtensionCapabilities::new)`: the path
of the inherent associated function `BTreeMap::<String, JsonObject>::new` (through the type alias
`ExtensionCapabilities`), used where `Option::get_or_insert_with` expects an `FnOnce() -> T`.
Aeneas reports "Arrow types are not supported yet" and drops both targets. The same message stops
a variant constructor used as a function (hunk 2 of patch 03, no issue file); patch 13 (Issue 1 of
[`aeneas-prompt.md`](aeneas-prompt.md)) records "Unimplemented" for a trait-method item and patch 10
(Issue 2 of [`aeneas-task.md`](aeneas-task.md)) a name clash for plain function items. Worked
around by hunk C1: the closure `|| ExtensionCapabilities::new()`, which captures nothing and calls
the same function once, only when the option is `None`, with
`#[allow(clippy::redundant_closure)]` (clippy flags the closure otherwise).

<!-- repro: id=capabilities-1 patch=14 hunk=C1 crate=repro edition=2024
     expect="Arrow types are not supported yet" -->
**Reproducer** (whole-crate translation):

```rust
use std::collections::BTreeMap;

pub fn ensure(mut map: Option<BTreeMap<u8, u8>>) -> Option<BTreeMap<u8, u8>> {
    map.get_or_insert_with(BTreeMap::new).insert(1, 2);
    map
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh capabilities-1`: STILL PRESENT):
"Arrow types are not supported yet" for `ensure` (`src/lib.rs` lines 3:0-6:1), which is not
generated. The same crate with `map.get_or_insert_with(|| BTreeMap::new())` (hunk C1) gives
Charon and Aeneas exit 0, a closure instance
`ensure.closure.Insts.CoreOpsFunctionFnOnceTupleBTreeMapU8U8Global` whose `call_once` is
`alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U8 Std.U8`, and a definition of `ensure`.

**Retire when:** Aeneas translates a function item passed as `FnOnce` (the reproducer gives Aeneas
exit 0 and a definition of `ensure`); then delete hunk C1.

**Draft issue text** (not filed).

> *"Arrow types are not supported yet" for an associated function item passed as `FnOnce`
> (`Option::get_or_insert_with(BTreeMap::new)`)*
>
> With Aeneas `nightly-2026.11.28-b434e6e` and Charon 0.1.329, passing the path of an associated
> function (`BTreeMap::new`) where a closure is expected makes Aeneas fail with "Arrow types are
> not supported yet", and the calling function is not generated (exit 1). Minimal crate: the
> function above, `charon cargo --preset=aeneas`, then `aeneas -backend lean`. Expected: the
> function item translated as an `FnOnce` instance whose `call_once` calls the function, as Aeneas
> already does for the equivalent closure `|| BTreeMap::new()`.

## Issue 2 (Aeneas library gap): `str::to_string` goes through `Display` (hunk C2)

**Effect here.** J30 and J44 build the key with `super::TASKS_EXTENSION_ID.to_string()` (a
`&'static str` constant). As for B21 (Issue 1 of [`aeneas-content.md`](aeneas-content.md), the
reproducer `content-1`), the translation calls the blanket `alloc.string.ToString.Blanket.to_string
Str.Insts.CoreFmtDisplay`, whose `Display::fmt` of `str` writes through the opaque
`core::fmt::Formatter`: no exact model. Worked around by hunk C2: `to_owned`, which has the
reviewed model `Str.Insts.AllocBorrowToOwnedString.to_owned` (`ToString` for `str` is specialised
to `String::from`, which is `to_owned`, `alloc/src/string.rs` lines 3160–3194 and 3350–3358 of
`nightly-2026-11-25`).

<!-- repro: id=capabilities-2 patch=14 hunk=C2 crate=repro edition=2024
     expect="ToString\.Blanket\.to_string" expect="core::fmt::Display<str>" -->
**Reproducer** (whole-crate translation; a constant, as in J30 and J44):

```rust
pub const KEY: &str = "io.modelcontextprotocol/tasks";

pub fn key() -> String {
    KEY.to_string()
}
```

Result: Charon exit 0, Aeneas exit 0 (`scripts/aeneas-issues.sh capabilities-2`: STILL PRESENT);
the generated Lean calls `alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay` and
declares the externals `alloc.string.ToString.Blanket.to_string` and `Str.Insts.CoreFmtDisplay.fmt`
(name pattern `core::fmt::{core::fmt::Display<str>}::fmt`) without a model, as `content-1`.

**Retire when:** `content-1` and this reproducer are FIXED (the Aeneas library models `ToString`
for `str`); then delete hunk C2. With Issue 1 also fixed, patch 14 is deleted and J30, J44 become
`ORIGINAL`.

**Draft issue text**: the text of Issue 1 of [`aeneas-content.md`](aeneas-content.md) (one
upstream issue covers both).

## Last run

`scripts/aeneas-issues.sh capabilities-1 capabilities-2` (2026-12-01, pinned bundle): both STILL
PRESENT; per hunk: keep patch 14 C1 and C2 (no retirement candidate).
