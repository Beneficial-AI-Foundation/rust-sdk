# Translation blockers of the `prompt.rs` builders (P01–P14)

Status: **worked around** by translation patch 13 (`formal/trusted/patches/13-prompt.patch`;
human decision PD1, 2026-11-30). **No upstream issue filed** as of 2026-11-30; the
draft below is not filed. Measured 2026-11-30 with Aeneas `nightly-2026.11.28-b434e6e` (the pin
until 2026-12-11), Charon 0.1.329, Rust `nightly-2026-11-25`, Lean `v4.36.0`. The crate measurement
translates the copy of upstream `7caec76` with patches 01–12 (`scripts/apply-patches.sh`) and the 14
start points of P01–P14, with the options of `scripts/aeneas-translate.sh`. The standalone
reproducers are one-file crates (`[package] name = "repro"`, `edition = "2024"`, no dependency, an
empty `[workspace]`), translated as `scripts/aeneas-issues.sh` runs them
(`charon cargo --preset=aeneas --dest-file <id>.llbc`, then
`aeneas -backend lean -dest out <id>.llbc`, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`; on macOS
`DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`); the scratch directories that held them are not kept. The
reproducer was run on 2026-11-30 with the result stated, and the same crate with the closure of hunk
P1 by hand with the same commands.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `prompt-1` STILL PRESENT, the same verdict, with the same
Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f` the same day. The
workaround is still needed.

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `prompt-1` STILL PRESENT, the same verdict as with
`nightly-2026.11.28-b434e6e`. The workaround is still needed.

Measurement (2026-11-30). With the unmodified `prompt.rs` and the 14 start points, Charon
translates (exit 0) but Aeneas exits 1: "Unimplemented" and "Internal error: please file an
issue" at `core/src/convert/mod.rs` line 455 (the declaration of `Into::into`), "Could not
translate the function signature of
'core::convert::Into::{impl core::ops::function::FnOnce<(Self,), T> for TraitClause0::into}::call_once'",
used at `prompt.rs` lines 41 and 56 (the two `description.map(Into::into)`), and
"Unimplemented" for P01 `Prompt::new` (lines 29–46) and P02 `Prompt::from_raw` (lines 48–61),
which are not generated. The other twelve targets translate. With hunk P1 of patch 13 (the
closure `|d| d.into()` in both places), Aeneas exits 0, all 14 targets have a real body, no
`sorry`, and `lake build` succeeds with no new external: the closures become the generated
instances `model.prompt.Prompt.new.closure.Insts.CoreOpsFunctionFnOnceTupleDString` and
`model.prompt.Prompt.from_raw.closure.Insts.CoreOpsFunctionFnOnceTupleT1String`, whose
`call_once` is the caller's `Into` instance applied to the argument, passed to the library's
`core.option.Option.map`; P12 `new_resource` reaches the `String::new` model of the `content.rs`
section (decision BD2), P11 `new_text` the translated B17 `ContentBlock::text`.

## Issue 1 (Aeneas): the trait method `Into::into` passed as `FnOnce` (hunk P1)

**Effect here.** P01 `Prompt::new` and P02 `Prompt::from_raw` (`prompt.rs` lines 41 and 56
upstream) convert the optional description with `description.map(Into::into)`: the path of a
trait method, generic over the caller's `Into<String>` instance, used where `Option::map` expects
an `FnOnce(D) -> String`. Aeneas cannot translate the compiler-provided `FnOnce` impl of that
function item (above) and drops both targets. Patch 09 (hunk M1, Issue 2 of
[`aeneas-meta.md`](aeneas-meta.md)) records the same "Unimplemented" for an inherent method item
with a late-bound lifetime (`Value::as_str`), and patch 10 (Issue 2 of
[`aeneas-task.md`](aeneas-task.md)) a name clash for two plain function items; here the item is a
trait method with no lifetime. Worked around by hunk P1: the closure `|d| d.into()`, which calls
the same `Into::into` of the same instance on the same value.

<!-- repro: id=prompt-1 patch=13 hunk=P1 crate=repro edition=2024
     expect="\[Error\] Unimplemented"
     expect="core::convert::Into::\{impl core::ops::function::FnOnce" -->
**Reproducer** (whole-crate translation):

```rust
pub fn describe<D: Into<String>>(description: Option<D>) -> Option<String> {
    description.map(Into::into)
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh prompt-1`: STILL PRESENT):
"Unimplemented" at `core/src/convert/mod.rs` lines 455:4-455:23, "Could not translate the function
signature of 'core::convert::Into::{impl core::ops::function::FnOnce<(Self,), T> for
TraitClause0::into}::call_once'" (name pattern
`core::convert::Into::{core::ops::function::FnOnce<@, (@Self), @T>}::call_once`), "Internal
error: please file an issue", the same for the trait instance, and "Unimplemented" for
`describe` itself (`src/lib.rs` lines 1:0-3:1), which is not generated. The same crate with
`description.map(|d| d.into())` (hunk P1) gives Charon and Aeneas exit 0 and

```lean
def describe
  {D : Type _} (coreconvertIntoDStringInst : core.convert.Into D String)
  (description : Option D) :
  Result (Option String)
  := do
  core.option.Option.map
    (describe.closure.Insts.CoreOpsFunctionFnOnceTupleDString
    coreconvertIntoDStringInst) description ()
```

with `call_once` of the closure instance equal to `coreconvertIntoDStringInst.into tupled_args`.

**Retire when:** Aeneas translates the `FnOnce` impl of a trait-method item (the reproducer
gives Aeneas exit 0 and a definition of `describe`); then delete hunk P1 (and patch 13), and
P01 and P02 become `ORIGINAL`.

**Draft issue text** (not filed).

> *"Unimplemented" for a trait method item passed as `FnOnce` (`Option::map(Into::into)`)*
>
> With Aeneas `nightly-2026.11.28-b434e6e` and Charon 0.1.329, passing the trait method path
> `Into::into` where a closure is expected (`description.map(Into::into)` with
> `D: Into<String>`) makes Aeneas fail on the compiler-provided impl
> `core::convert::Into::{impl FnOnce<(Self,), T> for TraitClause0::into}::call_once`
> ("Unimplemented", then "Internal error: please file an issue"), and the calling function is
> not generated (exit 1). Minimal crate: the function above, `charon cargo --preset=aeneas`, then
> `aeneas -backend lean`. Expected: the shim `call_once` translated as a call of the trait
> clause's `into`, as Aeneas already does for the equivalent closure `|d| d.into()`.
