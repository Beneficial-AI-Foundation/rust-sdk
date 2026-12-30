# Translation blockers of the `model.rs` completion API (F01–F21)

Status: **worked around** by translation patch 15 (`formal/trusted/patches/15-completion.patch`,
human decision FD1, 2026-12-01) for Issue 1; Issue 2 is not worked around: the function it concerns,
`CompletionContext::argument_names`, is not a target (human decision FD2, 2026-12-01). **No upstream
issue filed** as of 2026-12-01; the drafts below are not filed. Measured 2026-12-01 with Aeneas
`nightly-2026.11.28-b434e6e` (the pin until 2026-12-11), Charon 0.1.329, Rust `nightly-2026-11-25`,
Lean `v4.36.0`. The crate measurement translates the copy of upstream `7caec76` with patches 01–14
(`scripts/apply-patches.sh`) and the 22 candidate start points (F01–F21 and `argument_names`), with
the options of `scripts/aeneas-translate.sh`. The standalone reproducers are one-file crates
(`[package] name = "repro"`, `edition = "2024"`, no dependency, an empty `[workspace]`), translated
as `scripts/aeneas-issues.sh` runs them (`charon cargo --preset=aeneas --dest-file <id>.llbc
<charon>`, then `aeneas -backend lean -dest out <id>.llbc`, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`;
on macOS `DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`); the scratch directories that held them are not
kept. Both were run on 2026-12-01 with the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `completion-1` and `completion-2` STILL PRESENT, the same
verdict, with the same Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f`
the same day. The workaround is still needed.

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `completion-1`, `completion-2` STILL PRESENT, the same
verdict as with `nightly-2026.11.28-b434e6e`. The workaround is still needed.

Measurement (2026-12-01). With the unmodified `model.rs` and the 22 start points, Charon exits 0 and
Aeneas exits 1 with three errors, all in `argument_names` (Issue 2): "Can't end abstraction 16 as it
is set as non-endable" at its two closures (`model.rs` lines 3537 and 3538 at `7caec76`), then
"Internal error, please file an issue" for the function itself (lines 3533–3539); the generated
`Funs.lean` has `sorry` bodies for the two closure instances and the function. Every other candidate
translates with a real body. `CompletionInfo::new` (F07) and `CompletionInfo::validate` (F12)
translate their `format!` to `alloc.fmt.format` of a `core.fmt.Arguments` built by
`core.fmt.Arguments.new` from two `core.fmt.rt.Argument.new_display Usize.Insts.CoreFmtDisplay`
(Issue 1). Without the `argument_names` start point and with patch 15, Charon and Aeneas exit 0, all
21 targets have real bodies, and the template declares exactly one new external,
`rmcp::model::prim::too_many_values_message`, which has an exact model (section "`model.rs`
completion API" of `formal/trusted/Rmcp/FunsExternal.lean`).

## Issue 1 (Aeneas library gap): `format!` text has no model (hunk F1)

**Effect here.** F07 `CompletionInfo::new` and F12 `CompletionInfo::validate` (`model.rs` lines
3603–3616 and 3653–3662 at `7caec76`) return `Err(format!("Too many completion values: {} (max:
{})", len, Self::MAX_VALUES))`. Charon expands the macro to
`alloc::fmt::format(Arguments::new(template, [Argument::new_display(&len),
Argument::new_display(&MAX_VALUES)]))`. In the Aeneas library (`Aeneas/Std/Core/Fmt.lean`)
`core.fmt.Arguments` and `core.fmt.rt.Argument` are `Unit` ("TODO: this is a simplistic model") and
`Argument.new_display` ignores its value, so the external `alloc.fmt.format : core.fmt.Arguments →
Result String` receives no information about the values and no exact model of the message exists (an
`opaque` constant would leave the `Err` text of F07, F08, F09 and F12 unspecified). Worked around by
hunk F1, which moves the original `format!` into the opaque `prim::too_many_values_message(len,
max)`, modelled exactly with the decimal text of `Display for usize`, as hunk E1 of patch 08
(`titles_mismatch_message`) and `prim::wrap_sentinel` of patch 07 did.

<!-- repro: id=completion-1 patch=15 hunk=F1 crate=repro edition=2024 check=manual
     expect="axiom alloc\.fmt\.format\b" -->
**Reproducer** (whole-crate translation):

```rust
pub fn message(len: usize, max: usize) -> String {
    format!("Too many completion values: {} (max: {})", len, max)
}
```

Result (2026-12-01, `scripts/aeneas-issues.sh completion-1` with the marker above: STILL PRESENT):
Charon exit 0, Aeneas exit 0; the generated Lean builds the arguments with
`core.fmt.rt.Argument.new_display Usize.Insts.CoreFmtDisplay len` (and `max`), passes
`core.fmt.Arguments.new` of them to `alloc.fmt.format`, and declares `alloc.fmt.format :
core.fmt.Arguments → Result String` and `core.hint.must_use` as externals without a model.

The marker matches only the external declaration `axiom alloc.fmt.format`: Charon emits the calls to
`alloc.fmt.format` and `core.fmt.rt.Argument.new_display` whatever the library models, so a pattern
on the calls could never report FIXED. A library model of `alloc::fmt::format` alone does not retire
hunk F1, since it is exact only if `core.fmt.Arguments` keeps the pieces and the arguments; hence
`check=manual`: when the declaration is gone, `scripts/aeneas-issues.sh` reports MANUAL, not FIXED.
Before hunk F1 can go, inspect `Aeneas/Std/Core/Fmt.lean` of the Aeneas library (today
`core.fmt.Arguments` is `Unit`, line 50, and `core.fmt.Arguments.new` ignores its arguments, lines
58–62) and check that the model of `alloc.fmt.format` of such `Arguments` yields the decimal text.

**Retire when:** the Aeneas library models `core::fmt::Arguments` with its pieces and arguments
and `alloc::fmt::format` (at least for `Display` of the integer types and `str`), so that
`format!` of integers has an exact library model; then delete hunk F1 and the module `prim`
(and patch 15), and F07–F09 and F12 become `ORIGINAL`.

**Draft issue text** (not filed).

> *`format!` cannot be given an exact model: `core::fmt::Arguments` is `Unit`*
>
> With Aeneas `nightly-2026.11.28-b434e6e` and Charon 0.1.329, `format!("… {} …", n)` with `n:
> usize` translates to `alloc.fmt.format (core.fmt.Arguments.new pieces [Argument.new_display
> inst n])`. The Lean library defines `core.fmt.Arguments` and `core.fmt.rt.Argument` as `Unit`
> and `Argument.new_display` as `fun _ => ok ()`, so `alloc.fmt.format` cannot depend on `n` and
> no faithful model of the returned `String` can be written. Minimal crate: the function above,
> `charon cargo --preset=aeneas`, then `aeneas -backend lean`. Expected: a library model of
> `Arguments` that keeps the template pieces and the arguments (with their `Display` instances),
> and of `alloc::fmt::format` for the integer and `str` `Display` instances.

## Issue 2 (Aeneas): a closure returning a borrow of its argument inside `flat_map`/`map` (`argument_names`, not a target)

**Effect here.** `CompletionContext::argument_names` (`model.rs` lines 3533–3539 at `7caec76`)
returns `impl Iterator<Item = &str>` built as `self.arguments.as_ref().into_iter().flat_map(|args|
args.keys()).map(|k| k.as_str())`. Aeneas stops on both closures with "Can't end abstraction 16 as
it is set as non-endable" (each closure returns a borrow derived from its argument) and then with
"Internal error, please file an issue" on the function. No hunk is proposed: the function returns an
iterator over the keys of a `HashMap` with `RandomState`, whose order depends on the random hash
keys, which no model computes (the `HashMap` models of `FunsExternal.lean` do not hash), and the
`Iterator` models of the Aeneas library lack `map` and `flat_map` (warnings of the same run). Human
decision FD2 (2026-12-01) keeps it out of the targets.

<!-- repro: id=completion-2 patch=none crate=repro edition=2024
     note="CompletionContext::argument_names is not a target (FD2); no hunk to retire"
     expect="Can't end abstraction [0-9]+ as it is set as non-endable" -->
**Reproducer** (whole-crate translation):

```rust
use std::collections::HashMap;

pub struct Context {
    pub arguments: Option<HashMap<String, String>>,
}

impl Context {
    pub fn argument_names(&self) -> impl Iterator<Item = &str> {
        self.arguments
            .as_ref()
            .into_iter()
            .flat_map(|args| args.keys())
            .map(|k| k.as_str())
    }
}
```

Result (2026-12-01, `scripts/aeneas-issues.sh completion-2`: STILL PRESENT): Charon exit 0,
Aeneas exit 1 with "Can't end abstraction 16 as it is set as non-endable" (twice, one per closure)
and "Internal error, please file an issue"; the generated Lean has three `sorry` bodies.

**Draft issue text** (not filed).

> *"Can't end abstraction … as it is set as non-endable" on closures returning a borrow of their
> argument*
>
> With Aeneas `nightly-2026.11.28-b434e6e` and Charon 0.1.329, the function above fails: both
> closures (`|args| args.keys()` returns `Keys<'_, K, V>` borrowing `args`, `|k| k.as_str()`
> returns a `&str` borrowing `k`) stop with "Can't end abstraction N as it is set as
> non-endable", and the enclosing function with "Internal error, please file an issue". Minimal
> crate: the code above, `charon cargo --preset=aeneas`, then `aeneas -backend lean`. Expected:
> the closures translate (their `FnMut::call_mut` returns a value whose borrow is tied to the
> argument's), or a user-facing error naming the unsupported pattern.
