# Translation blockers of the `PromptRouter` registration API (PRR01–PRR12)

Status: **worked around** by translation patch 26 (`formal/trusted/patches/26-prompt-router.patch`;
human decisions PRRD1–PRRD3 of 2026-12-15: scope PRR01–PRR12, `PromptRoute` opaque with the
models of PRRD2, accepted on 2026-12-16, PRRD5; the patch and its tests signed off that day, PRRD4).
**No upstream issue filed** as of 2026-12-15; the drafts below are not filed. Measured 2026-12-15
with Aeneas `nightly-2026.12.08-0a8562f`, Charon 0.1.338, Rust `nightly-2026-11-25`, Lean
`v4.36.0`. The crate measurement translates the copy of upstream `7caec76` with patches 01–25 and
patch 26 (or drafts of it with hunks left out), with the start points of PRR01–PRR12 (and, for
the measurements of what is not covered, further start points) and the options of
`scripts/aeneas-translate.sh`. Each standalone reproducer is a one-file crate (`[package] name =
"repro"`, `edition = "2024"`, no dependency, an empty `[workspace]`), translated as
`scripts/aeneas-issues.sh` runs it (with the `--opaque` options its marker names, standing for the
Charon settings of the crate); each was run on 2026-12-15 with the result stated. Line numbers of
`prompt.rs` below are those of upstream `7caec76` (blob `509fb42`), which patches 01–25 leave
unchanged; patch 02's tests of this cycle lie after line 217.

The causes are those of patch 25 ([`aeneas-tool-router.md`](aeneas-tool-router.md)): the route type
holds a trait object over the async service layer (its Issue 7), a field of an opaque struct is not
accessible (its Issue 3), and generated `Iterator` instances use fields the Lean library lacks
(`subscriptions-2`, [`aeneas-subscriptions.md`](aeneas-subscriptions.md), Issue 2). The reproducers
below are those of the `PromptRouter` forms.

Measurement (2026-12-15), per hunk of patch 26 (the details are in the patch header, "Why each
hunk is needed"):

- Charon setting (not a hunk): with the unmodified source, the start points of PRR01–PRR12 and no
  `opaque` entry, Charon follows the type of the field `get` of `PromptRoute`
  (`Arc<DynGetPromptHandler<S>>`, a `dyn Fn(PromptContext<'_, S>) -> MaybeBoxFuture<..>`) into
  `PromptContext`, `RequestContext` and `Peer` and reports "GATs cannot work with the
  `--lift-associated-types` option" (`service.rs` 116:1, `service/server.rs` 34:1), "Coroutine
  types are not supported yet" and "Coroutines are not supported" (`service.rs` 154:5, 158:9); the
  script stops with "charon reported errors" (exit 1, before Aeneas). The same with `PromptRoute`
  opaque as long as `PromptRoute::new`, `new_dyn`, `Clone` of `PromptRoute` or `Clone` of
  `PromptRouter` is a start point. Charon does not translate async code (Issue 3,
  `prompt-router-3`); the `opaque` entry for `PromptRoute` (PRRD2) keeps its fields out of the
  translation. No target calls `get`.
- A: with `PromptRoute` opaque and no hunk, Aeneas reports "Unexpected error" on every read of its
  field `attr`: `PromptRoute::name` (65:8–65:23), `add_route` (159:24–159:38) and `list_all`'s
  closure (192:63–192:72); the three are generated with `sorry` and the script stops (Aeneas exit
  1): Issue 1.
- L: with A only (`.map(|item| prim::prompt_attr(item).clone())` kept in `list_all`), Aeneas
  translates `list_all` (exit 0) but generates `Iterator` instances of `hash_map::Values` and
  `iter::Map` with the fields `map`, `collect`, `all` and `any` (the warnings "could not find the
  information for item 'map'", and so for `collect`, `all`, `any`), which the Lean library's
  structure `core.iter.traits.iterator.Iterator` lacks: Issue 2, the symptom of `subscriptions-2`.
- Not adopted, hunk C (`Clone` of `PromptRoute` and `PromptRouter`): with the body of `Clone for
  PromptRoute` moved unchanged into a `prim` function, both translate and build, but
  `HashMap::clone` makes Aeneas emit the instance block `alloc.borrow.Cow.Insts.CoreCloneClone`, and
  `scripts/check-original-linkage.sh` stops on the name shadowing of a committed-only declaration
  (plan Section 19). Not an Aeneas or Charon issue: a limit of the linkage check (the patch header,
  "Not adopted"); no reproducer.
- Not covered (PRRD1): `IntoIterator::into_iter` (`self.map.into_values()`, `type IntoIter =
  IntoValues<..>`) translates, but Aeneas generates the `Iterator` instance of `IntoValues` with the
  fields `collect`, `all` and `any`, and `lake build Rmcp` fails with "`collect` is not a field of
  structure `core.iter.traits.iterator.Iterator`" (also `all`, `any`): `subscriptions-2`, as for
  `ToolRouter` (`aeneas-tool-router.md`, "Not covered"). `merge`'s own loop over
  `other.map.into_values()` calls `IntoValues::next` directly, generates no instance, and builds.

## Issue 1 (Aeneas): a field of an opaque struct (hunk A)

**Effect here.** `PromptRoute` is opaque in the Charon settings (its field `get` is the trait object
of the Charon setting above). Every read of its field `attr` (`PromptRoute::name` line 65,
`add_route` line 159, the closure of `list_all` line 192) gives "Unexpected error", and the
functions are generated with `sorry`. Worked around by hunk A: the reads of `name` and `add_route`
go through `prim::prompt_attr(route)` (`&route.attr`) in the opaque module `prim`, modelled by the
opaque projection `ExtModel.promptAttr` (PRRD2); the closure of `list_all` moves with hunk L. The
same limitation as `tool-router-3` ([`aeneas-tool-router.md`](aeneas-tool-router.md), Issue 3),
reproduced here in the shape of `PromptRoute` (a field read through a nested field, in a method).

<!-- repro: id=prompt-router-1 patch=26 hunk=A crate=repro edition=2024
     charon="--opaque crate::Route"
     expect="Unexpected error" -->
**Reproducer** (whole-crate translation, `Route` opaque):

```rust
pub struct Prompt {
    pub name: String,
}

pub struct Route {
    pub get: u32,
    pub attr: Prompt,
}

impl Route {
    pub fn name(&self) -> &str {
        &self.attr.name
    }
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh prompt-router-1`: STILL PRESENT):
"Unexpected error" (`src/lib.rs` lines 12:8-12:23); the body of `Route::name` is not translated
and the partial file is generated. With the read in an opaque module (`mod prim { pub fn
attr(route: &super::Route) -> &super::Prompt { &route.attr } }`, `&prim::attr(self).name`, Charon
`--opaque crate::Route --opaque crate::prim`; the form of hunk A) Charon and Aeneas exit 0
(2026-12-15, run by hand with the same bundle and options).

**Retire when:** never by an Aeneas fix alone: an opaque type has no fields in the translation by
design. The hunk can go when `PromptRoute` is no longer opaque, i.e. when Charon translates the type
of its field `get` (`prompt-router-3` FIXED and the GAT error gone; the GAT error has no standalone
reproducer and is checked by the crate measurement only: translate the crate without the `opaque`
entry of `PromptRoute`). Expected from Aeneas meanwhile: a clear error message ("field access on an
opaque type") instead of "Unexpected error". Draft issue text: as `tool-router-3` (not filed).

## Issue 2 (Aeneas library gap): the iterator chain of `list_all` (hunk L)

**Effect here.** `list_all` builds its vector with `self.map.values().map(|item|
item.attr.clone()).collect()` (line 192). With the read of `attr` through an opaque accessor (as
after hunk A), Aeneas translates the chain but declares `Iterator` instances of `hash_map::Values`
and `iter::Map` with a field for every `Iterator` method the crate uses (`map`, `collect`, `all`,
`any`), which the structure `core.iter.traits.iterator.Iterator` of the Lean library lacks, so the
output does not build: `subscriptions-2` ([`aeneas-subscriptions.md`](aeneas-subscriptions.md),
Issue 2) in the form of `list_all`. Worked around by hunk L: the chain moves unchanged into
`prim::all_prompts(&self.map)`.

<!-- repro: id=prompt-router-2 patch=26 hunk=L crate=repro edition=2024
     charon="--opaque crate::Route --opaque crate::prim"
     expect="could not find the information for item 'map'"
     expect="could not find the information for item 'collect'" -->
**Reproducer** (whole-crate translation; `Route` opaque, its field read through an opaque accessor,
as after hunk A):

```rust
use std::borrow::Cow;
use std::collections::HashMap;

#[derive(Clone)]
pub struct Prompt {
    pub name: String,
}

pub struct Route {
    pub get: u32,
    pub attr: Prompt,
}

mod prim {
    pub fn attr(route: &super::Route) -> &super::Prompt {
        &route.attr
    }
}

pub fn list_all(map: &HashMap<Cow<'static, str>, Route>) -> Vec<Prompt> {
    map.values().map(|item| prim::attr(item).clone()).collect()
}
```

Result: Charon and Aeneas exit 0 (`scripts/aeneas-issues.sh prompt-router-2`: STILL PRESENT), with
the warnings for `map` and `collect`; the output declares the instances
`core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator` and
`std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV` with the fields
`map` and `collect`, which do not build against the Aeneas library. With the chain in the opaque
module (`mod prim { pub fn all_prompts(map: &HashMap<Cow<'static, str>, super::Route>) ->
Vec<super::Prompt> { map.values().map(|item| item.attr.clone()).collect() } }`, `list_all` calling
it, Charon `--opaque crate::Route --opaque crate::prim`; the form of hunk L) Charon and Aeneas exit
0 and no `Iterator` instance is declared (2026-12-15, run by hand with the same bundle).

**Retire when:** this reproducer and `subscriptions-2` are FIXED (the library's `Iterator` gains
the fields, or Aeneas stops adding fields the library lacks), and a re-translation of `list_all`
with the chain inline (and hunk A's accessor) builds; the closure's read of `attr` then still needs
hunk A (Issue 1).

**Draft issue text** (not filed): as the patch-08 draft "Iterator instances of std adapters with
fields the library structure lacks"; add `hash_map::Values` and `iter::Map` through
`values().map(..).collect()`.

## Issue 3 (Charon): async code (the `opaque` entry of `PromptRoute`)

**Effect here.** The field `get` of `PromptRoute` is `Arc<DynGetPromptHandler<S>>`, a trait object
returning `MaybeBoxFuture`, over `PromptContext`, `RequestContext` and `Peer`, which reach the async
service layer: Charon reports "Coroutine types are not supported yet", "Coroutines are not
supported" and "GATs cannot work with the `--lift-associated-types` option" (crate measurement
above). Not a hunk: the Charon setting `opaque` for `PromptRoute` (PRRD2) keeps the type out of the
translation, and Issue 1 follows from it. The same cause as `tool-router-9`.

<!-- repro: id=prompt-router-3 patch=none crate=repro edition=2024
     note="the opaque entry of PromptRoute in the Charon settings, not a hunk"
     expect="Unsupported coroutine drop"
     expect="Could not translate type decl '[^'\s]*\{async\}" -->
**Reproducer** (whole-crate translation):

```rust
pub async fn get(name: String) -> String {
    name
}
```

Result with `nightly-2026.12.24-e70d34e` (Charon 0.1.343): Charon exit 0 with the warnings
"Coroutines are only supported with `--mir elaborated|optimized`" and "Unsupported coroutine drop"
(`src/lib.rs` 1:1) and "Item `repro::get::{closure#0}::DestructImpl::BuiltinAssocItemImpl(…)` caused
errors; ignoring." (1:42; the drop glue of the `async` block), the LLBC flagged with errors; Aeneas
exit 1 ("unreachable", five "Internal error: please file an issue", "Could not translate type decl
'repro::get::{async}"). The marker expects one symptom of each tool, "Unsupported coroutine drop"
and `Could not translate type decl '[^'\s]*\{async\}` (since 2026-12-29, AU13a;
`scripts/aeneas-issues.sh prompt-router-3`: STILL PRESENT, and ERROR, no pattern matching, with
`nightly-2026.12.08-0a8562f`). Until 2026-12-29 it expected "Coroutine types are not supported yet"
and "Coroutines are not supported": with Charon 0.1.338 and earlier, Charon exit 0 with these
warnings (`src/lib.rs` 1:1 and 1:42) and Aeneas exit 1 ("Found type error in the output of charon").
Charon does not translate async functions without errors; not an Aeneas issue, and no draft issue
text (as for patches 24 and 25).

## Last run

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `prompt-router-1` and `prompt-router-2` STILL PRESENT, the
same verdict, with the same Charon and Aeneas exit codes, as in a run with
`nightly-2026.12.08-0a8562f` the same day. `prompt-router-3` (`patch=none`), with the patterns
recorded until then, ERROR (no pattern matched): Charon 0.1.343 translates the coroutine (Charon PR
#1602) but still flags the LLBC with errors (`has_errors` true, as with the old bundle), exit 0:
instead of the two recorded warnings it gives three, "Coroutines are only supported with `--mir
elaborated|optimized`", "Unsupported coroutine drop" and "Item
`repro::get::{closure#0}::DestructImpl::BuiltinAssocItemImpl(…)` caused errors; ignoring." (`…`
stands for `core::marker::Destruct::DropGlueMethodDef`, the drop glue of the `async` block), and
"The extraction generated 3 warnings"; Aeneas exits 1 as before, now with "unreachable" and five
"Internal error: please file an issue" on the type of the `async` block (`src/lib.rs` 1:0-3:1;
"Could not translate type decl 'repro::get::{async}") instead of "Found type error in the output of
charon" and one "Internal error: please file an issue". The limit behind the `opaque` entry is still
present (an `async fn` still does not translate); only the recorded symptom changed, so the marker's
two `expect` patterns no longer matched. The marker now expects the new symptom (AU13a, "Unsupported
coroutine drop" from Charon and `Could not translate type decl '[^'\s]*\{async\}` from Aeneas); with
it `prompt-router-3` is STILL PRESENT with `nightly-2026.12.24-e70d34e` and ERROR (no pattern
matched) with `nightly-2026.12.08-0a8562f`, both run 2026-12-29. Per hunk: keep patch 26 A and L; no
retirement candidate.

Before 2026-12-29: `scripts/aeneas-issues.sh prompt-router-1 prompt-router-2 prompt-router-3`
(2026-12-15, pinned bundle `nightly-2026.12.08-0a8562f`, exit 0): all three STILL PRESENT; per hunk:
keep patch 26 A (`prompt-router-1`) and L (`prompt-router-2`); `prompt-router-3` (`patch=none`) is
the Charon limit behind the `opaque` entry of `PromptRoute`; no retirement candidate.
