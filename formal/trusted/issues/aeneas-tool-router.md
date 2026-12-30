# Translation blockers of the `ToolRouter` registration and visibility API (TRR01–TRR17)

Status: **worked around** by translation patch 25 (`formal/trusted/patches/25-tool-router.patch`;
human decisions TRRD1–TRRD4 of 2026-12-14: scope Medium, `ToolRoute` opaque, the notifier as a ghost
call counter, a stable-sort model of `slice::sort_by`; reviewed and signed off on 2026-12-14,
TRRD9). **No upstream issue filed** as of 2026-12-14; the drafts below are not filed. Measured
2026-12-14 with Aeneas `nightly-2026.12.08-0a8562f`, Charon 0.1.338, Rust `nightly-2026-11-25`, Lean
`v4.36.0`. The crate measurement translates the copy of upstream `7caec76` with patches 01–24 and
patch 25 (or drafts of it with hunks left out), with the seventeen start points of TRR01–TRR17 and
the options of `scripts/aeneas-translate.sh`. Each standalone reproducer is a one-file crate
(`[package] name = "repro"`, `edition = "2024"`, no dependency, an empty `[workspace]`), translated
as `scripts/aeneas-issues.sh` runs it (with the `--opaque` options its marker names, standing for
the Charon settings of the crate); each was run on 2026-12-14 with the result stated. Line numbers
of `tool.rs` below are those of the patch-01..24 copy (blob `72632c8`, with the TRR tests of patch
02; they lie after line 610, so the line numbers are the same without them).

Measurement (2026-12-14), per hunk of patch 25 (the details are in the patch header, "Why each
hunk is needed"):

- Charon setting (not a hunk): with the unmodified source and the seventeen start points, Charon
  follows the type of the field `call` of `ToolRoute` (`Arc<DynCallToolHandler<S>>`, a `dyn
  Fn(ToolCallContext<'_, S>) -> MaybeBoxFuture<..>`) into `ToolCallContext`, `RequestContext` and
  `Peer` and reports "GATs cannot work with the `--lift-associated-types` option" (`service.rs`
  116:1, `service/server.rs` 34:1), "Coroutine types are not supported yet" and "Coroutines are
  not supported" (`service.rs` 154:5, 158:9); the script stops with "charon reported errors"
  (exit 1, before Aeneas). Charon does not translate async code (Issue 7, `tool-router-9`); the
  `opaque` entry for `ToolRoute` keeps its fields out of the translation. No target calls `call`.
- N1: with `ToolRoute` opaque and no hunk, Aeneas reports "Dynamic trait types are not supported
  yet" on the struct `ToolRouter` (lines 332:0–341:1), "Unsupported cast to a dynamic trait" on
  `set_notifier`, and stops with "Fatal error: exception Not_found" (exit 2): Issue 1.
- N2: with N1 but `notify(&Notifier)` and `notify_if_visible(&self)`, "Found a case of unsupported
  nested borrows" on `disable_route` (lines 482:8–484:9; exit 1): Issue 2.
- A: with `ToolRoute` opaque, "Unexpected error" on every read of its field `attr` (lines
  219:8–219:23, 592:51–592:66, 593:24–593:33, 607:35–607:42): Issue 3.
- L: with N1, N2 and A, "Unreachable" on `list_all`'s chain, and "Internal error, please file an
  issue" with the chain written as a loop over `self.map.values()`: Issue 4.
- M: with `ToolRoute` opaque and no hunk, "Could not compute a loop fixed point in 2 iterations"
  on `merge`'s loop (lines 451:8–453:9; Issue 6, which N1 and A remove); with N1, N2, A and L and
  `extend` still in `merge`, `lake build Rmcp` fails on the `Iterator` instance of
  `hash_set::IntoIter` ("`collect` is not a field of structure
  `core.iter.traits.iterator.Iterator`"): Issue 5, the symptom of `subscriptions-2`
  ([`aeneas-subscriptions.md`](aeneas-subscriptions.md), Issue 2).
- Not covered (TRRD1): `IntoIterator::into_iter` of `ToolRouter` ("Found a case of unsupported
  nested borrows" on its loop, lines 385:8–387:9; with the loop in a `prim` function it
  translates, but `type IntoIter = IntoValues<..>` makes Aeneas generate an `Iterator` instance of
  `IntoValues` with the fields `collect`, `all` and `any`, and `lake build Rmcp` fails as for M),
  and the `WithToolAttr` builders (Charon errors through their bounds, exit 1).

## Issue 1 (Aeneas): a trait object in a struct field (hunk N1)

**Effect here.** The field `notifier: Option<Arc<dyn Fn() + Send + Sync>>` of `ToolRouter`
(upstream line 333) is a trait object type. Aeneas reports "Dynamic trait types are not supported
yet" on the struct, does not generate the type `ToolRouter` (and so none of its methods), reports
"Unsupported cast to a dynamic trait" on `set_notifier` (the unsizing of `Arc::new(f)`), and stops
with "Fatal error: exception Not_found". Worked around by hunk N1: the trait object moves,
unchanged, into the newtype `prim::Notifier` of the opaque module `prim` (built by
`prim::notifier(f)`, the original `Arc::new(f)`), modelled as a ghost call counter (TRRD3).

<!-- repro: id=tool-router-1 patch=25 hunk=N1 crate=repro edition=2024
     expect="Dynamic trait types are not supported yet"
     expect="Unsupported cast to a dynamic trait" -->
**Reproducer** (whole-crate translation):

```rust
use std::sync::Arc;

pub struct Router {
    pub count: u32,
    notifier: Option<Arc<dyn Fn() + Send + Sync>>,
}

impl Router {
    pub fn set_notifier(&mut self, f: impl Fn() + Send + Sync + 'static) {
        self.notifier = Some(Arc::new(f));
    }

    pub fn clear_notifier(&mut self) {
        self.notifier = None;
    }
}
```

Result: Charon exit 0, Aeneas exit 2 (`scripts/aeneas-issues.sh tool-router-1`: STILL PRESENT):
"Dynamic trait types are not supported yet" (`src/lib.rs` lines 3:0-6:1), "Unsupported cast to a
dynamic trait" (10:29-10:40), "Fatal error: exception Not_found". The same crate with the trait
object in a newtype of an opaque module (`mod prim { pub struct Notifier(pub
std::sync::Arc<dyn Fn() + Send + Sync>); pub fn notifier(f: impl Fn() + Send + Sync + 'static)
-> Notifier { Notifier(std::sync::Arc::new(f)) } }`, `notifier: Option<prim::Notifier>`,
`Some(prim::notifier(f))`, Charon `--opaque crate::prim`; the form of hunk N1) gives Charon and
Aeneas exit 0.

**Retire when:** Aeneas translates a struct with a trait-object field and the unsizing cast
(the reproducer gives Aeneas exit 0 and definitions of `Router` and `set_notifier`) and
`tool-router-8` is FIXED; the notifier then needs a model of `Arc<dyn Fn()>` calls in place of
the ghost counter (a new trust decision).

**Draft issue text** (not filed).

> *"Dynamic trait types are not supported yet" for a struct field `Option<Arc<dyn Fn() + Send +
> Sync>>`*
>
> With Aeneas `nightly-2026.12.08-0a8562f` and Charon 0.1.338, a struct with a field of type
> `Option<Arc<dyn Fn() + Send + Sync>>` is not translated ("Dynamic trait types are not supported
> yet"), the method that stores `Some(Arc::new(f))` fails with "Unsupported cast to a dynamic
> trait", and Aeneas stops with "Fatal error: exception Not_found" (exit 2). Minimal crate: the
> code above, `charon cargo --preset=aeneas`, then `aeneas -backend lean`. Expected: an opaque or
> axiomatised type for the trait object (as for other unsupported types) so that the struct and
> the functions that do not call the trait object translate; at least no fatal exception.

## Issue 2 (Aeneas): a shared-borrow helper called on a field of `&mut self` (hunk N2)

**Effect here.** `disable_route(&mut self, ..)` calls `self.notify_if_visible(&name)`, a `&self`
method that matches `&self.notifier` and passes the borrowed `Notifier` to a function. With the
notifier a value of an opaque type and `notify(&Notifier)`, Aeneas reports "Found a case of
unsupported nested borrows" for `disable_route` and does not generate it. Worked around by hunk
N2: `notify_if_visible(&mut self)` binds `&mut self.notifier` and `prim::notify` takes `&mut
Notifier` (the callback is still called through `&`, inside `Fn::call`).

<!-- repro: id=tool-router-2 patch=25 hunk=N2 crate=repro edition=2024
     charon="--opaque crate::prim"
     expect="Found a case of unsupported nested borrows" -->
**Reproducer** (whole-crate translation; the structure of `ToolRouter` after hunk N1, with the
shared-borrow form of N2):

```rust
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

mod prim {
    pub struct Notifier(pub std::sync::Arc<dyn Fn() + Send + Sync>);

    pub fn notify(notifier: &Notifier) {
        (notifier.0)()
    }
}

pub struct Router {
    pub map: HashMap<Cow<'static, str>, u32>,
    disabled: HashSet<Cow<'static, str>>,
    notifier: Option<prim::Notifier>,
}

impl Router {
    fn notify_if_visible(&self, name: &str) {
        if self.map.contains_key(name)
            && let Some(notifier) = &self.notifier
        {
            prim::notify(notifier);
        }
    }

    pub fn disable_route(&mut self, name: impl Into<Cow<'static, str>>) -> bool {
        let name = name.into();
        let was_visible = self.map.contains_key(&name) && !self.disabled.contains(&name);
        if was_visible {
            self.notify_if_visible(&name);
        }
        self.disabled.insert(name)
    }
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh tool-router-2`: STILL PRESENT):
"Found a case of unsupported nested borrows" (`src/lib.rs` lines 30:8-32:9, the `if
was_visible { .. }`). The same crate with `notify(notifier: &mut Notifier)`, `fn
notify_if_visible(&mut self, ..)` and `&mut self.notifier` (the form of hunk N2) gives Charon and
Aeneas exit 0.

**Retire when:** the reproducer gives Aeneas exit 0 and a definition of `disable_route`, and then
only together with hunk N1 (Issue 1): the ghost-counter model of `prim::notify` needs the `&mut`
(human decision TRRD14 (3)).

**Draft issue text** (not filed).

> *"Found a case of unsupported nested borrows" when a `&mut self` method calls a `&self` method
> that borrows an `Option` field*
>
> With Aeneas `nightly-2026.12.08-0a8562f` and Charon 0.1.338, the crate above fails on
> `disable_route` with "Found a case of unsupported nested borrows" (exit 1). The `&self` call is
> a reborrow of `&mut self` for the duration of the call; the helper matches `&self.notifier` and
> passes the inner reference on. Expected: the function translated (the same code with `&mut`
> receivers translates).

## Issue 3 (Aeneas): a field of an opaque struct (hunk A)

**Effect here.** `ToolRoute` is opaque in the Charon settings (its field `call` is the trait
object of the Charon setting above). Every read of its field `attr` (`ToolRoute::name`,
`add_route`, the two closures of `list_all`, the closure of `get`) gives "Unexpected error", and
the functions are not generated. Worked around by hunk A: the reads go through
`prim::tool_attr(route)` (`&route.attr`) in the opaque module `prim`, modelled by the opaque
projection `ExtModel.toolAttr` (TRRD2).

<!-- repro: id=tool-router-3 patch=25 hunk=A crate=repro edition=2024
     charon="--opaque crate::Route"
     expect="Unexpected error" -->
**Reproducer** (whole-crate translation, `Route` opaque):

```rust
pub struct Route {
    pub call: u32,
    pub name: String,
}

pub fn name(route: &Route) -> &str {
    &route.name
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh tool-router-3`: STILL PRESENT):
"Unexpected error" (`src/lib.rs` lines 7:4-7:15). With the read in an opaque module (`mod prim {
pub fn name(route: &super::Route) -> &String { &route.name } }`, `prim::name(route)`, Charon
`--opaque crate::Route --opaque crate::prim`; the form of hunk A) Charon and Aeneas exit 0.

**Retire when:** never by an Aeneas fix alone: an opaque type has no fields in the translation by
design. The hunk can go when `ToolRoute` is no longer opaque, i.e. when Charon translates the type
of its field `call` (`tool-router-9` FIXED and the GAT error gone; the GAT error has no
standalone reproducer and is checked by the crate measurement only: translate the crate without the
`opaque` entry of `ToolRoute`) and Issue 1 is fixed. Expected from
Aeneas meanwhile: a clear error message ("field access on an opaque type") instead of
"Unexpected error". Draft issue text (not filed): *"Unexpected error" for a field read of a struct
marked `--opaque`*; the crate above; expected: an explicit diagnostic.

## Issue 4 (Aeneas): the iterator chain of `list_all` (hunk L)

**Effect here.** `list_all` builds its vector with `self.map.values().filter(|item|
!self.disabled.contains(&item.attr.name)).map(|item| item.attr.clone()).collect()`. With hunks N1,
N2 and A (the reads of `attr` through `prim::tool_attr`), Aeneas reports "Unreachable" on
`list_all`; written as a loop over `self.map.values()`, "Internal error, please file an issue";
neither generates `list_all`. Without an opaque type the same chain hits `subscriptions-2` (the
`Filter` and `Map` instances with the fields `filter`, `map`, `collect`, which the Lean library's
`Iterator` lacks). Worked around by hunk L: the chain moves unchanged into
`prim::visible_tools(&self.map, &self.disabled)`.

<!-- repro: id=tool-router-4 patch=25 hunk=L crate=repro edition=2024
     charon="--opaque crate::Route --opaque crate::prim"
     expect="Internal error, please file an issue" -->
**Reproducer** (whole-crate translation; `Route` opaque, its field read through an opaque
accessor, as after hunk A):

```rust
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

pub struct Route {
    pub call: u32,
    pub name: Cow<'static, str>,
}

mod prim {
    pub fn name(route: &super::Route) -> &std::borrow::Cow<'static, str> {
        &route.name
    }
}

pub fn visible(
    map: &HashMap<Cow<'static, str>, Route>,
    disabled: &HashSet<Cow<'static, str>>,
) -> Vec<Cow<'static, str>> {
    map.values()
        .filter(|route| !disabled.contains(prim::name(route)))
        .map(|route| prim::name(route).clone())
        .collect()
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh tool-router-4`: STILL PRESENT):
"Internal error, please file an issue" (`src/lib.rs` lines 20:16-20:61, the `filter` closure).
The crate measurement gave "Unreachable" for the same chain in `list_all`; the reproducer shows the
neighbouring internal error (the message differs with the context).

<!-- repro: id=tool-router-5 patch=25 hunk=L crate=repro edition=2024
     expect="could not find the information for item 'filter'"
     expect="could not find the information for item 'collect'" -->
**Reproducer** (whole-crate translation; the chain without an opaque type):

```rust
use std::collections::{HashMap, HashSet};

pub struct Tool {
    pub name: String,
}

pub fn visible(map: &HashMap<String, Tool>, disabled: &HashSet<String>) -> Vec<String> {
    map.values()
        .filter(|tool| !disabled.contains(&tool.name))
        .map(|tool| tool.name.clone())
        .collect()
}
```

Result: Charon and Aeneas exit 0 (`scripts/aeneas-issues.sh tool-router-5`: STILL PRESENT), with
the warnings for `map`, `filter` and `collect` of `subscriptions-2`: the output declares `Iterator`
instances with fields that the Lean library lacks, which do not build.

<!-- repro: id=tool-router-6 patch=none crate=repro edition=2024
     charon="--opaque crate::Route --opaque crate::prim"
     note="the loop form of hunk L, not adopted; hunk L's retirement depends on tool-router-4 and tool-router-5"
     expect="Found a case of unsupported nested borrows" -->
**Reproducer** (the loop form, not adopted):

```rust
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

pub struct Route {
    pub call: u32,
    pub name: Cow<'static, str>,
}

mod prim {
    pub fn name(route: &super::Route) -> &std::borrow::Cow<'static, str> {
        &route.name
    }
}

pub fn visible(
    map: &HashMap<Cow<'static, str>, Route>,
    disabled: &HashSet<Cow<'static, str>>,
) -> Vec<Cow<'static, str>> {
    let mut names = Vec::new();
    for route in map.values() {
        if !disabled.contains(prim::name(route)) {
            names.push(prim::name(route).clone());
        }
    }
    names
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh tool-router-6`: STILL PRESENT):
"Found a case of unsupported nested borrows" (`src/lib.rs` lines 20:4-24:5, the loop). The crate
measurement of the loop form gave "Internal error, please file an issue".

**Retire when:** `tool-router-4` and `tool-router-5` are FIXED (and `subscriptions-2`), and a
re-translation of `list_all` with the chain inline builds.

**Draft issue text** (not filed).

> *Internal error / "Unreachable" on `HashMap::values().filter(..).map(..).collect()` whose closures
> call a function on the borrowed values*
>
> With Aeneas `nightly-2026.12.08-0a8562f` and Charon 0.1.338, the first crate above fails with
> "Internal error, please file an issue" in the `filter` closure (exit 1); the same chain in a
> larger crate gives "Unreachable", and the loop form "Found a case of unsupported nested
> borrows". Expected: the chain translated (as calls of the adapters' `next`), or a clear
> diagnostic.

## Issue 5 (Aeneas): `HashSet::extend` generates an `Iterator` instance the library rejects (hunk M)

**Effect here.** `merge` calls `self.disabled.extend(other.disabled)`. `Extend::extend` takes an
`IntoIterator`; Aeneas declares the `Iterator` instance of `hash_set::IntoIter` and gives it a
field for every `Iterator` method that the crate uses anywhere (in rmcp `collect`, `all`, `any`),
which the structure `core.iter.traits.iterator.Iterator` of the Lean library (`next`, `step_by`,
`enumerate`, `take`) lacks, so `lake build Rmcp` fails ("`collect` is not a field of structure
`core.iter.traits.iterator.Iterator`"). The cause is `subscriptions-2`
([`aeneas-subscriptions.md`](aeneas-subscriptions.md), Issue 2); this is its `extend` form.
Worked around by hunk M: `extend` moves unchanged into `prim::extend_names`.

<!-- repro: id=tool-router-7 patch=25 hunk=M crate=repro edition=2024
     expect="could not find the information for item 'any'"
     expect="(?s)impl_def std\.collections\.hash\.set\.IntoIter\.Insts\.CoreIterTraitsIteratorIterator\b.{0,600}?any :=" -->
**Reproducer** (whole-crate translation; `has_empty` stands for any other use of an `Iterator`
method in the crate):

```rust
use std::collections::HashSet;

pub fn merge(disabled: &mut HashSet<String>, other: HashSet<String>) {
    disabled.extend(other);
}

pub fn has_empty(names: &[String]) -> bool {
    names.iter().any(|name| name.is_empty())
}
```

Result: Charon and Aeneas exit 0 (`scripts/aeneas-issues.sh tool-router-7`: STILL PRESENT), with
the warning for `any`; the output declares the instance
`std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator` with the field `any`,
which does not build against the Aeneas library. With `extend` in an opaque module (`mod prim {
pub fn extend_names(disabled: &mut HashSet<String>, other: HashSet<String>) {
disabled.extend(other); } }`, Charon `--opaque crate::prim`; the form of hunk M) Charon and Aeneas
exit 0 and no `IntoIter` instance is declared.

**Retire when:** this reproducer and `subscriptions-2` are FIXED (the library's `Iterator` gains
the fields, or Aeneas stops adding fields the library lacks), and a re-translation with `extend`
inline builds.

**Draft issue text** (not filed): as the patch-08 draft "Iterator instances of std adapters with
fields the library structure lacks"; add `hash_set::IntoIter` through `Extend::extend`.

## Issue 6 (Aeneas): no loop fixed point after an untranslatable type (hunks N1, A)

**Effect here.** With `ToolRoute` opaque and no hunk, besides Issues 1 and 3, Aeneas reports
"Could not compute a loop fixed point in 2 iterations" on `merge`'s loop `for item in
other.map.into_values() { self.add_route(item); }` and does not generate `merge`. With hunks N1
and A (and M) the loop translates: the failure follows from the errors of Issues 1 and 3 in the
same crate (a variant without the trait-object field gives only Issue 3, and one with neither
error translates). No hunk of its own.

<!-- repro: id=tool-router-8 patch=25 hunk=N1,A crate=repro edition=2024
     charon="--opaque crate::Route"
     expect="Could not compute a loop fixed point in 2 iterations" -->
**Reproducer** (whole-crate translation):

```rust
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

pub struct Route {
    pub call: u32,
    pub name: Cow<'static, str>,
}

pub struct Router {
    pub map: HashMap<Cow<'static, str>, Route>,
    disabled: HashSet<Cow<'static, str>>,
    notifier: Option<std::sync::Arc<dyn Fn() + Send + Sync>>,
}

impl Router {
    pub fn add_route(&mut self, item: Route) {
        let name = &item.name;
        self.map.insert(name.clone(), item);
    }

    pub fn merge(&mut self, other: Router) {
        self.disabled.extend(other.disabled);
        for item in other.map.into_values() {
            self.add_route(item);
        }
    }
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh tool-router-8`: STILL PRESENT):
"Dynamic trait types are not supported yet" (`src/lib.rs` lines 9:0-13:1), "Unexpected error"
(17:19-17:29) and "Could not compute a loop fixed point in 2 iterations" (23:8-25:9). Without
the field `notifier` only the "Unexpected error" remains; with the field read through an opaque
accessor as well, Charon and Aeneas exit 0.

**Retire when:** with Issues 1 and 3; it names hunks N1 and A so that they are not retired while
it is still present.

**Draft issue text** (not filed): *"Could not compute a loop fixed point" reported after earlier
errors in the same crate*; the crate above; expected: the loop error not reported, or reported as
a consequence of the earlier errors.

## Issue 7 (Charon): async code (the `opaque` entry of `ToolRoute`)

**Effect here.** The field `call` of `ToolRoute` is `Arc<DynCallToolHandler<S>>`, a trait object
returning `MaybeBoxFuture`, over `ToolCallContext`, `RequestContext` and `Peer`, which reach the
async service layer: Charon reports "Coroutine types are not supported yet", "Coroutines are not
supported" and "GATs cannot work with the `--lift-associated-types` option" (crate measurement
above). Not a hunk: the Charon setting `opaque` for `ToolRoute` (TRRD2) keeps the type out of the
translation, and Issue 3 follows from it.

<!-- repro: id=tool-router-9 patch=none crate=repro edition=2024
     note="the opaque entry of ToolRoute in the Charon settings, not a hunk"
     expect="Unsupported coroutine drop"
     expect="Could not translate type decl '[^'\s]*\{async\}" -->
**Reproducer** (whole-crate translation):

```rust
pub async fn call(x: u32) -> u32 {
    x
}
```

Result with `nightly-2026.12.24-e70d34e` (Charon 0.1.343): Charon exit 0 with the warnings
"Coroutines are only supported with `--mir elaborated|optimized`" and "Unsupported coroutine drop"
(`src/lib.rs` 1:1) and "Item `repro::call::{closure#0}::DestructImpl::BuiltinAssocItemImpl(…)`
caused errors; ignoring." (1:34; the drop glue of the `async` block), the LLBC flagged with errors;
Aeneas exit 1 ("unreachable", five "Internal error: please file an issue", "Could not translate type
decl 'repro::call::{async}"). The marker expects one symptom of each tool, "Unsupported coroutine
drop" and `Could not translate type decl '[^'\s]*\{async\}` (since 2026-12-29, AU13a;
`scripts/aeneas-issues.sh tool-router-9`: STILL PRESENT, and ERROR, no pattern matching, with
`nightly-2026.12.08-0a8562f`). Until 2026-12-29 it expected "Coroutine types are not supported yet"
and "Coroutines are not supported": with Charon 0.1.338 and earlier, Charon exit 0 with these
warnings (`src/lib.rs` 1:1 and 1:34) and Aeneas exit 1 ("Found type error in the output of charon").
Charon does not translate async functions without errors; not an Aeneas issue, and no draft issue
text (as for patch 24, [`aeneas-router.md`](aeneas-router.md)).

## Last run

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `tool-router-1`, `tool-router-2`, `tool-router-3`,
`tool-router-4`, `tool-router-5`, `tool-router-6`, `tool-router-7` and `tool-router-8` STILL
PRESENT, the same verdict, with the same Charon and Aeneas exit codes, as in a run with
`nightly-2026.12.08-0a8562f` the same day. `tool-router-9` (`patch=none`), with the patterns
recorded until then, ERROR (no pattern matched): Charon 0.1.343 translates the coroutine (Charon PR
#1602) but still flags the LLBC with errors (`has_errors` true, as with the old bundle), exit 0:
instead of the two recorded warnings it gives three, "Coroutines are only supported with `--mir
elaborated|optimized`", "Unsupported coroutine drop" and "Item
`repro::call::{closure#0}::DestructImpl::BuiltinAssocItemImpl(…)` caused errors; ignoring." (`…`
stands for `core::marker::Destruct::DropGlueMethodDef`, the drop glue of the `async` block), and
"The extraction generated 3 warnings"; Aeneas exits 1 as before, now with "unreachable" and five
"Internal error: please file an issue" on the type of the `async` block (`src/lib.rs` 1:0-3:1;
"Could not translate type decl 'repro::call::{async}") instead of "Found type error in the output of
charon" and one "Internal error: please file an issue". The limit behind the `opaque` entry is still
present (an `async fn` still does not translate); only the recorded symptom changed, so the marker's
two `expect` patterns no longer matched. The marker now expects the new symptom (AU13a, "Unsupported
coroutine drop" from Charon and `Could not translate type decl '[^'\s]*\{async\}` from Aeneas); with
it `tool-router-9` is STILL PRESENT with `nightly-2026.12.24-e70d34e` and ERROR (no pattern matched)
with `nightly-2026.12.08-0a8562f`, both run 2026-12-29. Per hunk: keep patch 25 N1, N2, A, L and M;
no retirement candidate.

Before 2026-12-29: `scripts/aeneas-issues.sh tool-router-1 … tool-router-9` (2026-12-14, pinned
bundle `nightly-2026.12.08-0a8562f`, exit 0): all nine STILL PRESENT; per hunk: keep patch 25 N1
(`tool-router-1`, `tool-router-8`), N2 (`tool-router-2`), A (`tool-router-3`, `tool-router-8`), L
(`tool-router-4`, `tool-router-5`) and M (`tool-router-7`); no retirement candidate.
