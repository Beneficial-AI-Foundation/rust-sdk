# Translation blockers of the `content.rs` content blocks (B01–B30)

Status: **worked around** by translation patch 12 (`formal/trusted/patches/12-content.patch`,
human decision BD1, 2026-11-30) and, for the start point of B30, by the `IMPL_MULTI` entry of
`scripts/aeneas-translate.sh` (human decision BD2, 2026-11-30). **No upstream issue filed** as of
2026-11-30; the drafts below are not filed. Measured 2026-11-30 with Aeneas
`nightly-2026.11.28-b434e6e` (the pin until 2026-12-11), Charon 0.1.329, Rust `nightly-2026-11-25`,
Lean `v4.36.0`. The crate measurement translates the copy of upstream `7caec76` with patches 01–11
(`scripts/apply-patches.sh`) and the 30 start points of B01–B30, with the options of
`scripts/aeneas-translate.sh`. The standalone reproducers are one-file crates (`[package] name =
"repro"`, `edition = "2024"`, no dependency, an empty `[workspace]`), translated as
`scripts/aeneas-issues.sh` runs them (`charon cargo --preset=aeneas --dest-file <id>.llbc
<charon>`, then `aeneas -backend lean -dest out <id>.llbc`, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`;
on macOS `DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`); the scratch directories that held them are not
kept. Both were run on 2026-11-30 with the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `content-1` and `content-2` STILL PRESENT, the same verdict,
with the same Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f` the same
day. The workaround is still needed.

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `content-1`, `content-2` STILL PRESENT, the same verdict as
with `nightly-2026.11.28-b434e6e`. The workaround is still needed.

Measurement (2026-11-30). With the unmodified `content.rs` and the 30 start points (B30 through
the `{impl … for _}` pattern of Issue 2), Charon and Aeneas translate every target with a real
body (exit 0, no `sorry`). `lake build Rmcp` then fails in `Rmcp.Funs` on three external
functions that only B11 `EmbeddedResource::get_text` and B21 `ContentBlock::embedded_text` reach:
`Unknown identifier alloc.string.String.new` (B11, the blob branch `String::new()`), `Unknown
identifier alloc.string.ToString.Blanket.to_string` (B21, `"text/plain".to_string()`), and, for
the instance `Str.Insts.CoreFmtDisplay` that B21 passes to it, "fail to show termination" and
"failed to set reducibility status" (its field `fmt := Str.Insts.CoreFmtDisplay.fmt` names the
missing external `Display::fmt` of `str`). `String::new` gets an exact model (the empty string;
section "`content.rs` content blocks" of `formal/trusted/Rmcp/FunsExternal.lean`). The other two
have none (Issue 1 below), so hunk C1 of patch 12 replaces `to_string` by `to_owned`, which has
a reviewed model (patch 03), as hunks E2–E5 of patch 08 and H9 of patch 06 did. The `vec![x]` of
B28 and B29 translates to `alloc.slice.Slice.into_vec` of a one-element array and the `vec![]` of
B30 to `alloc.vec.Vec.new`, both defined in the Aeneas library; the `Option<&T>` accessors
B23–B27 translate to `Option T` (a reference is its value); the deprecated types of B14–B16 and
the already translated `ResourceContents` and `Resource` need nothing.

## Issue 1 (Aeneas library gap): `str::to_string` goes through `Display` (hunk C1)

**Effect here.** B21 `ContentBlock::embedded_text` (`content.rs` line 300 upstream) builds the
MIME type with `"text/plain".to_string()`. Charon resolves the call to the blanket
`impl<T: Display + ?Sized> ToString for T` (`alloc/src/string.rs` lines 3013–3018 of
`nightly-2026-11-25`), so the translation calls the external
`alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay` with the external
`Display::fmt` of `str`. In Rust the call is specialised (`SpecToString` for `str`, lines
3160–3194: `String::from(s)`), but the translated blanket function is generic over any `Display`
instance and writes through `core::fmt::Formatter`, which the Aeneas library keeps opaque: no
exact model exists (as for the `Debug` models of `str` and `ParseIntError`, which are total, not
exact). Worked around by hunk C1 (`to_owned`).

<!-- repro: id=content-1 patch=12 hunk=C1 crate=repro edition=2024
     expect="ToString\.Blanket\.to_string" expect="core::fmt::Display<str>" -->
**Reproducer** (whole-crate translation):

```rust
pub fn plain() -> String {
    "text/plain".to_string()
}
```

Result: Charon exit 0, Aeneas exit 0; the generated Lean calls
`alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay` and declares the externals
`alloc.string.ToString.Blanket.to_string` and `Str.Insts.CoreFmtDisplay.fmt` (name pattern
`core::fmt::{core::fmt::Display<str>}::fmt`) without a model. The same crate with `to_owned`
calls `Str.Insts.AllocBorrowToOwnedString.to_owned`.

**Retire when:** the Aeneas library models `ToString` for `str` (the specialisation, or `Display`
of `str` through a `Formatter` that holds the written text), so that the template no longer
declares these two externals; then delete hunk C1 (and patch 12), and B21 becomes `ORIGINAL`.

**Draft issue text** (not filed).

> *`str::to_string` is translated through the blanket `ToString` over `Display`*
>
> With Aeneas `nightly-2026.11.28-b434e6e` and Charon 0.1.329, `"lit".to_string()` translates to
> the blanket `alloc::string::{impl ToString for T}::to_string` with the `Display` instance of
> `str`, both left as external declarations. Rust specialises `ToString` for `str` (and
> `String`, `Cow<str>`, `&str`, …) to `String::from`, and `core::fmt::Formatter` is opaque in the
> Lean library, so users cannot give the external an exact model. Minimal crate: the function
> above, `charon cargo --preset=aeneas`, then `aeneas -backend lean`. Expected: a library model
> of `ToString::to_string` for `str` (e.g. resolving the call to the `SpecToString` impl, or a
> library definition equal to `String::from`).

## Issue 2 (Charon): no name pattern for an impl for the unit type `()` (B30 start point)

**Effect here.** B30 is the method of `impl IntoContents for ()` (`content.rs` lines 375–379
upstream). Its exact start point `{impl rmcp::model::content::IntoContents for ()}::into_contents`
is rejected by Charon's name-pattern parser (`warning: failed to parse pattern … (error Tag at:
()}::into_contents)`), after which Charon stops with "Code failed to compile" (exit 101). The `_`
glob `rmcp::model::content::_::into_contents` does not reach a `{impl …}` path element (measured:
B30 not translated). The pattern `{impl rmcp::model::content::IntoContents for _}::into_contents`
works and reaches the three impls B28–B30; `scripts/aeneas-translate.sh` accepts it only through
its `IMPL_MULTI` list, which names exactly those three methods (human decision BD2, 2026-11-30).
No patch hunk is involved.

**Retire when:** the exact start point
`{impl rmcp::model::content::IntoContents for ()}::into_contents` parses **and** translates the
`()` impl's method. The reproducer is a manual check (`check=manual`): once the parse warning is
gone, `scripts/aeneas-issues.sh` reports MANUAL, never FIXED, because a pattern that parses but
matches no item would also lose the symptom. Confirm by hand that the generated Lean defines
`Tuple.Insts.ReproIntoItems.into_items`; only then replace the `IMPL_MULTI` pattern by the exact
one (and drop the `IMPL_MULTI` entry).

<!-- repro: id=content-2 patch=none check=manual
     note="B30 start point: IMPL_MULTI pattern {impl IntoContents for _} of
     scripts/aeneas-translate.sh; counts as fixed only once the () impl is translated by the
     exact start point (inspect the Lean for Tuple.Insts.ReproIntoItems.into_items)"
     crate=repro edition=2024
     charon="--start-from '{impl repro::IntoItems for ()}::into_items'"
     expect="failed to parse pattern" -->
**Reproducer** (start point the unit impl's method):

```rust
pub trait IntoItems {
    fn into_items(self) -> Vec<u8>;
}

impl IntoItems for () {
    fn into_items(self) -> Vec<u8> {
        vec![]
    }
}
```

Result: Charon prints `warning: failed to parse pattern `{impl repro::IntoItems for ()}::into_items`
(error Tag at: ()}::into_items)` and exits with an error; no LLBC is written.

**Draft issue text** (not filed).

> *Name patterns cannot name an impl for a tuple type such as `()`*
>
> With Charon 0.1.329, `--start-from '{impl crate::Trait for ()}::method'` fails to parse ("error
> Tag at: ()}…"), so an impl of a trait for `()` can be selected only by `{impl crate::Trait for
> _}`, which also selects every other impl of the trait. Expected: the pattern syntax accepts tuple
> types (`()`, `(A, B)`), as the printed names of such impls already use them.
