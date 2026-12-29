# Translation blockers of the `model.rs` subscription filter API (Z01–Z13)

Status: **worked around** by translation patch 16 (`formal/trusted/patches/16-subscriptions.patch`,
adopted by human decision ZD1, 2026-12-02; Z09 a target under caller-code premises, ZD2 and ZD5).
**No upstream issue filed** as of 2026-12-02; the drafts below are not filed. Measured 2026-12-02
with Aeneas `nightly-2026.11.28-b434e6e` (the pin until 2026-12-11), Charon 0.1.329, Rust
`nightly-2026-11-25`, Lean `v4.36.0`. The crate measurement translates the copy of upstream
`7caec76` with patches 01–15 (`scripts/apply-patches.sh`) and the 13 start points Z01–Z13, with the
options of `scripts/aeneas-translate.sh`. The standalone reproducers are one-file crates
(`[package] name = "repro"`, `edition = "2024"`, no dependency, an empty `[workspace]`), translated
as `scripts/aeneas-issues.sh` runs them
(`charon cargo --preset=aeneas --dest-file <id>.llbc <charon>`, then
`aeneas -backend lean -dest out <id>.llbc`, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`; on macOS
`DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`); the scratch directories that held them are not kept. Each
was run on 2026-12-02 with the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `subscriptions-1`, `subscriptions-2`, `subscriptions-3`,
`subscriptions-4` and `subscriptions-5` STILL PRESENT, the same verdict, with the same Charon and
Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f` the same day. The workaround is
still needed.

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `subscriptions-1`, `subscriptions-2`, `subscriptions-3`,
`subscriptions-4`, `subscriptions-5` STILL PRESENT, the same verdict as with
`nightly-2026.11.28-b434e6e`. The workaround is still needed.

Measurement (2026-12-02). With the unmodified `model.rs` and the 13 start points, Charon exits 0
and Aeneas exits 2: "Unimplemented" for the `FnOnce` impl of `Into::into` used at `model.rs` line
2381 at `7caec76` (Z09, `map(Into::into)`; Issue 1 of `aeneas-prompt.md`), then "Internal error,
please file an issue" at the `Iterator` trait (`core/src/iter/traits/iterator.rs` lines 42:0-42:24)
and the fatal `CFailure` from `SymbolicToPureTypes.translate_fun_sigs`; no file is written. Without
Z09, the same internal error comes from `Iterator::cloned` (Z03, Issue 1). With `.cloned()` replaced
by `.map(|uri| uri.clone())` and `Into::into` by `|uri| uri.into()`, Aeneas exits 0 and all 13
targets have real bodies, but `lake build Rmcp` fails (Issue 2): the generated `Iterator` instances
of `Filter`, `Map` and `array::IntoIter` have fields the library's `Iterator` structure lacks, and
the `!=` of Z04 adds `ne` to every translated `PartialEq` instance and generates the instance of
`Option`, whose universe-polymorphic signature does not match the `Option` equality model ("Type
mismatch ... of sort `Type`"). With patch 16 (a loop in a helper for Z03, `iter()` and `!(a == b)`
for Z04, a loop for Z09) Charon and Aeneas exit 0, the 13 targets have real bodies, no generated
`Iterator` or `PartialEq` instance appears, and the template declares five new externals, all of
`Option`, with exact models (section "`model.rs` subscription filter API" of
`formal/trusted/Rmcp/FunsExternal.lean`).

## Issue 1 (Aeneas): `Iterator::cloned` stops the translation (hunk S1)

**Effect here.** Z03 `SubscriptionFilter::intersection` (`model.rs` lines 2270–2297 at `7caec76`)
collects `requested.iter().filter(|uri| accepted.contains(uri)).cloned().collect()`. Aeneas cannot
translate the signature of `Iterator::cloned` (`fn cloned<'a, T>(self) -> Cloned<Self> where T:
Clone + 'a, Self: Sized + Iterator<Item = &'a T>`, `iterator.rs` lines 3588–3594) and stops. This is
Issue 2 of [`aeneas-elicitation-schema.md`](aeneas-elicitation-schema.md) (reproducer `elicit-2`,
`BTreeMap::keys().cloned().collect()`); the slice form is reproduced here. Worked around by hunk S1
(a loop, see Issue 2 for why not `map`).

<!-- repro: id=subscriptions-1 patch=16 hunk=S1 crate=repro edition=2024
     expect="Internal error, please file an issue" expect="CFailure" -->
**Reproducer** (whole-crate translation):

```rust
pub fn kept(requested: &[String], accepted: &[String]) -> Vec<String> {
    requested.iter().filter(|uri| accepted.contains(uri)).cloned().collect()
}
```

Result: Charon exit 0, Aeneas exit 2 (`scripts/aeneas-issues.sh subscriptions-1`: STILL PRESENT):
"Internal error, please file an issue" at `core/src/iter/traits/iterator.rs` lines 42:0-42:24, then
"Fatal error: exception Aeneas.Errors.CFailure(_)" raised from
`Aeneas__SymbolicToPureTypes.translate_fun_sigs`.

**Retire when:** this reproducer and `elicit-2` are FIXED *and* Issue 2 (`subscriptions-2`) is
FIXED; then hunk S1 can go back to the upstream chain.

**Draft issue text** (not filed): as the patch-08 draft of `aeneas-elicitation-schema.md` Issue 2,
with this slice reproducer added.

## Issue 2 (Aeneas library gap): generated `Iterator` instances use fields the library lacks (hunks S1–S3)

**Effect here.** When the translated code passes an iterator adapter as an `Iterator` instance (the
`Filter` and `Map` of Z03 with `map` instead of `cloned`, the `Map` of Z09 with a closure, the
`array::IntoIter` of Z04's `[..].into_iter().all(..)`, which calls the default `Iterator::all`),
Aeneas generates the instance with a field for every `Iterator` method the crate uses (`map`,
`filter`, `collect`, `all`, `any`), with the warning "When retrieving the builtin information for
trait decl 'core::iter::traits::iterator::Iterator', could not find the information for item '…'.
The model defined in the Lean library seems to be missing the corresponding field."; the
`Iterator` structure of the Aeneas library (`Aeneas/Std/Core/Iter.lean`) has only `next`,
`step_by`, `enumerate` and `take`, so `lake build Rmcp` fails ("`map` is not a field of structure
`core.iter.traits.iterator.Iterator`", the same for the other fields). This is Issue 4 of
[`aeneas-elicitation-schema.md`](aeneas-elicitation-schema.md) (reproducer `elicit-4`, `Zip` and
`Map`) and Issue 6 of [`aeneas-meta.md`](aeneas-meta.md) (`serde_json::map::IntoIter`); the forms
of this API are reproduced here. Worked around by hunks S1 and S3 (loops, which call `next` of the
concrete iterator and need no instance) and S2 (`<[T]>::iter` and the `slice::Iter` override of
`all`, which need no instance).

<!-- repro: id=subscriptions-2 patch=16 hunk=S1,S3 crate=repro edition=2024
     expect="could not find the information for item 'map'"
     expect="could not find the information for item 'collect'" -->
**Reproducer** (whole-crate translation; `kept` is S1 with `map` instead of `cloned`, `list` is S3
with a closure instead of `Into::into`):

```rust
pub fn kept(requested: &[String], accepted: &[String]) -> Vec<String> {
    requested.iter().filter(|uri| accepted.contains(uri)).map(|uri| uri.clone()).collect()
}

pub fn list(uris: impl IntoIterator<Item = impl Into<String>>) -> Vec<String> {
    uris.into_iter().map(|uri| uri.into()).collect()
}
```

Result: Charon and Aeneas exit 0 (`scripts/aeneas-issues.sh subscriptions-2`: STILL PRESENT), with
the warnings for `map`, `filter` and `collect`; the output declares the instances
`core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator` and
`core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator` with the fields `map`, `filter`
and `collect`, which do not build against the Aeneas library.

<!-- repro: id=subscriptions-3 patch=16 hunk=S2 crate=repro edition=2024
     expect="could not find the information for item 'all'" -->
**Reproducer** (whole-crate translation; Z04's flag check before hunk S2, with `!(a == b)` so that
only the instance is shown):

```rust
pub fn flags_subset(pairs: [(Option<bool>, Option<bool>); 3]) -> bool {
    pairs
        .into_iter()
        .all(|(accepted, requested)| !(accepted == Some(true)) || requested == Some(true))
}
```

Result: Charon and Aeneas exit 0 (`scripts/aeneas-issues.sh subscriptions-3`: STILL PRESENT), with
the warning for `all`; the output declares the instance
`core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator` with the field `all`, which does not
build against the Aeneas library. The same function with `pairs.iter().all(|&(accepted, requested)|
..)` (hunk S2) translates to a call of the `slice::Iter` override of `all` and declares no instance.

**Retire when** (per hunk): S3 can go back to `map(..).collect()` when `subscriptions-2` (the `Map`
instance fields), `prompt-1` and `subscriptions-5` (the function item `Into::into`, Issue 4) are
FIXED; S1 to the upstream chain when `subscriptions-2` and `subscriptions-1` are FIXED; S2's
`iter()` to `into_iter()` when `subscriptions-3` (the `array::IntoIter` instance) is FIXED. S2's
`!(a == b)` stays until a human decision accepts the `ne` fields (below).

**Draft issue text** (not filed): as the patch-08 draft "Iterator instances of std adapters with
fields the library structure lacks"; add `Filter`, `Map` over a generic `IntoIterator`, and
`array::IntoIter` with `all`.

## Not an Aeneas issue: `!=` adds `ne` to every `PartialEq` instance (hunk S2)

`accepted != Some(true)` in Z04 is `PartialEq::ne` of `Option<bool>`, the library's
`core.cmp.PartialEq.ne.trait_default`, which takes the `PartialEq` instance of `Option` as a value.
Aeneas then generates that instance (`core.option.Option.Insts.CoreCmpPartialEqOption`, universe
polymorphic, `{T : Type _}`) and adds the field `ne` to every translated `PartialEq` instance of
the crate, which needs three more models (`ne` of `char`, of `Arc<T>` and of `String` against `str`;
measured: the template declares them) and changes the instance blocks of ORIGINAL items that
`scripts/check-original-linkage.sh` compares. The build then fails because the existing `Option`
equality model has `{T : Type}` ("Type mismatch ... of sort `Type`"). Patch 06 hunk H9 avoids `!=`
for the same reason (decision AD3); hunk S2 does the same. No reproducer: the symptom is the
interaction with this repository's models and linkage check.

## Issue 3 (Aeneas): a loop inside a closure over borrowed vectors (form not adopted for hunk S1)

The loop of hunk S1 written inside the closure `|accepted| { .. }` of Z03 instead of a separate
function fails.

<!-- repro: id=subscriptions-4 patch=none crate=repro edition=2024
     note="alternative form of hunk S1, not adopted (S1 uses a separate function); no hunk to retire"
     expect="Joining region abstractions containing shared loans whose shared value contains borrows is not supported yet" -->
**Reproducer** (whole-crate translation):

```rust
pub fn kept(requested: Option<&Vec<String>>, accepted: &Option<Vec<String>>) -> Option<Vec<String>> {
    requested.and_then(|requested| {
        accepted.as_ref().map(|accepted| {
            let mut kept = Vec::new();
            for uri in requested {
                if accepted.contains(uri) {
                    kept.push(uri.clone());
                }
            }
            kept
        })
    })
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh subscriptions-4`: STILL PRESENT):
"Joining region abstractions containing shared loans whose shared value contains borrows is not
supported yet" at the `for` loop, and the closure's `call_once` is not generated. A `while` loop
with an index inside the closure translates (measured), but the separate function keeps the loop
over the slice iterator and the closure unchanged apart from the call.

## Issue 4 (Aeneas): the function item `Into::into` as `FnOnce` over an `IntoIterator` (hunk S3)

**Effect here.** Z09 `SubscriptionFilterBuilder::resource_subscriptions` (`model.rs` lines
2376–2383 at `7caec76`) collects `uris.into_iter().map(Into::into).collect()` for `uris: impl
IntoIterator<Item = impl Into<String>>`. Aeneas cannot translate the `FnOnce` impl of the trait
method item `Into::into` and stops. This is Issue 1 of [`aeneas-prompt.md`](aeneas-prompt.md)
(reproducer `prompt-1`, `Option::map(Into::into)`, hunk P1 of patch 13); the iterator form of this
API is reproduced here so that hunk S3 is named by its own reproducer. Worked around by hunk S3 (a
loop calling `uri.into()`; with the closure `|uri| uri.into()` instead, Issue 2 remains,
`subscriptions-2`).

<!-- repro: id=subscriptions-5 patch=16 hunk=S3 crate=repro edition=2024
     expect="\[Error\] Unimplemented"
     expect="core::convert::Into::\{impl core::ops::function::FnOnce" -->
**Reproducer** (whole-crate translation):

```rust
pub fn list(uris: impl IntoIterator<Item = impl Into<String>>) -> Vec<String> {
    uris.into_iter().map(Into::into).collect()
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh subscriptions-5`: STILL PRESENT):
"Unimplemented" at `core/src/convert/mod.rs` lines 455:4-455:23, "Could not translate the function
signature of 'core::convert::Into::{impl core::ops::function::FnOnce<(Self,), T> for
TraitClause0::into}::call_once'" (and the same for `FnMut::call_mut`), "Internal error: please file
an issue", and "Unimplemented" for `list` itself (`src/lib.rs` lines 1:0-3:1), which is not
generated (the output declares it as an `axiom`).

**Retire when:** this reproducer and `prompt-1` are FIXED *and* `subscriptions-2` is FIXED; then
hunk S3 can go back to `map(Into::into).collect()`.

**Draft issue text** (not filed): as the patch-13 draft of `aeneas-prompt.md` Issue 1, with this
iterator reproducer added.
