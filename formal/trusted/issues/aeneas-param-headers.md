# Translation blockers of the x-mcp-header annotation checks of `transport/common/mcp_headers.rs` (PA01–PA10)

Status: **worked around** by translation patch 30 (`formal/trusted/patches/30-mcp-param-headers.patch`;
human decisions PAD1–PAD3 of 2026-12-25: PAD1 the scope PA01–PA10, PAD2 the hunks N, G, P, C, H,
V, A and O with the nine functions added to the module `prim` of patch 07 and their models, PAD3
the ten `partial_fixpoint` definitions of the recursions and the changes of the linkage check;
accepted for translation review; and PAD7 of 2026-12-25, the adopted forms of hunks C (the path
as `&[&str]` copied with `to_vec()`), P (the last arm `let n = value.as_number()?;`) and A (the
loop's `check_annotation(..)?`); **signed off** with the translation on 2026-12-28, PAD12).
**No upstream issue filed** as of 2026-12-25; the drafts below are not filed. Measured 2026-12-25
with Aeneas `nightly-2026.12.08-0a8562f`, Charon 0.1.338, Rust `nightly-2026-11-25`. The crate
measurement translates scratch copies of the work tree with patches 01–29 and patch 30 with one
hunk (or one part of a hunk) reverted or replaced by the form named, with the translated features
(FEATURES of `scripts/aeneas-translate.sh`), the other options of that script and the full
`start_from` list; a variant that translates is then built (`lake build Rmcp RmcpExternal`). Each
standalone reproducer is a one-file crate (`[package] name = "repro"`, `edition = "2024"`, an
empty `[workspace]`; `serde_json = "=1.0.157"` where the marker named it, `=1.0.158` since the pin
bump SJ2 of 2026-12-31), translated as
`scripts/aeneas-issues.sh` runs it (with the `--opaque` options its marker names, standing for the
Charon settings of the crate); each was run on 2026-12-25 with the result stated. Line numbers of
`transport/common/mcp_headers.rs` below are those of upstream `7caec76` (blob `9882884`; patch 07
shortens lines 64–102 by two lines, so lines 103–239 are two lower in the patch-01..29 copy),
unless a variant's own lines are named.

Measurement (2026-12-25), per hunk of patch 30 (the details are in the patch header, "Why each
hunk is needed"):

- P, C, H, A, O: a `match` or `let .. else` on a variant of `serde_json::Value` (lines 50, 123, 144,
  173, 231): Charon warns "reading the discriminant of an opaque enum. Add `--include
  serde_json::value::Value` to the `charon` arguments to translate this enum." and flags the LLBC,
  so `scripts/aeneas-translate.sh` stops ("charon reported errors"); Aeneas run by hand on that LLBC
  reports "Unexpected error" at the `match`: Issue 1. `serde_json` stays opaque (plan Section 4);
  the variants are read through `as_object`, `as_array`, `as_str`, `as_bool` and `as_number`, which
  have exact models. The same Charon behaviour as `reqparams-1` (there in a `Deserialize` impl).
- N (`extract_name`, lines 34–46): the unmodified function: "Unimplemented" at the constant
  `NAME_FROM_NAME` (line 36), and "Unimplemented" and "Internal error: please file an issue" on the
  `FnOnce` instance of `str::to_owned` (`alloc/src/str.rs` 260:4–260:32), exit 1. With only the
  `contains` calls kept: the constant, exit 1: Issue 2. With only `map(str::to_owned)` kept: the
  function item, exit 1: Issue 3 (the class of `subscriptions-5` and `http-checks-12`). With local
  array literals (`["tools/call", "prompts/get"].contains(&method)`): Charon, Aeneas and the build
  exit 0, but the `Array.make` of `toStr` literals in `Rmcp.Funs` declares the congruence lemma
  `Aeneas.Std.toStr.congr_simp` (a new name outside `rmcp.` and an entry of
  `Lean.Meta.congrKindsExt`), which the linkage check refuses (measured by the PA scout's linkage
  run; the Lean side shown below without the crate); not an Aeneas error, no reproducer. `matches!`
  with the same string patterns translates to `str` equality tests and declares neither.
- G (`value_get`, used by N, C, V, A): not needed by Aeneas. With `Value::get` kept at its four
  uses, Charon and Aeneas exit 0, but the build fails: `Value::get` (`value/mod.rs` lines 332–334)
  brings the sealed trait `serde_json::value::Index` (its instance for `str` "fail to show
  termination", `Serde_jsonValueIndexIndex` "is not a definition", the fields `index_into`,
  `index_into_mut` and `index_or_insert` unknown) and `serde_json.value.Value.get` has no model
  ("Unknown constant"). Modelling `Index` and its two instances would add more externals than
  `value_get`, which needs only `as_object` and the existing model of `Map::get`. No reproducer.
- P (`primitive_to_string`, lines 49–56): the `match` (Issue 1). With the `if let` chain but
  `b.to_string()` and `n.to_string()` inline: Charon and Aeneas exit 0, but the build fails: the
  `Display` instances of `bool` and `Number` ("fail to show termination", "`CoreFmtDisplay` is not a
  definition") and `alloc.string.ToString.Blanket.to_string` unknown (the blanket `ToString` goes
  through `core::fmt`, which the Aeneas library does not model); a library gap, no reproducer; the
  two calls are in `prim`. The last arm as `else if let Some(n) = value.as_number() { .. } else {
  None }` translates and builds; clippy's `manual_map` flags it, so the patch writes `let n =
  value.as_number()?;`.
- C (`collect_property_annotations`, lines 118–138): the `let Some(Value::Object(..))` (Issue 1).
  With `as_object` and the `for` loop kept: "Found a case of unsupported nested borrows" at the `if
  let` and its push, exit 1: Issue 4 (the push of a struct holding borrows into a `&mut Vec`). The
  same error at the loop with the push moved into `push_property_annotation` and the loop kept, and
  at the `if let` with the recursion over `Iter::next` but the `if let` and its push inline.
- H (`param_header_annotations`, lines 141–149): the `match annotation.header` in the `filter_map`
  closure (Issue 1). With the variant read through `as_str()` and the closure kept: "Can't end
  abstraction .. as it is set as non-endable" at the closure, exit 1: Issue 5. With a `for` loop
  that pushes the pairs: "Internal error, please file an issue. Found an already registered mapping"
  at the loop, exit 1: the class of `transport-3` (a loop pushing borrowed values into a `Vec`); no
  new reproducer.
- V (`value_at`, lines 152–154): `Iterator::try_fold`: "Internal error, please file an issue" on the
  signatures of `Iterator::try_fold` (`core/src/iter/traits/iterator.rs` lines 2500–2504) and of the
  `try_fold` of `vec::IntoIter`, then a fatal `CFailure` at the `Iterator` trait (line 42), exit 2:
  Issue 6. A `for` loop carrying the current `&Value` (`value = next`): "Nested borrows are not
  supported yet" at the loop, exit 1: Issue 7 (alternative form, not adopted).
- A (`validate_param_header_annotations`, lines 163–200): the `let Value::String(..) else` (Issue
  1). With the loop body kept inline (every other change of the hunk applied): "Unimplemented: found
  a loan and its corresponding borrow in the same region abstraction" at the `match` on the schema's
  `type`, exit 1: Issue 8. `.and_then(Value::as_str)` (the function item): "Unimplemented" and
  "Internal error" on the `FnOnce` instance of `Value::as_str` (`value/mod.rs` 519:4–519:40), exit
  1: Issue 9. `.and_then(|ty| ty.as_str())` (a closure): "Can't end abstraction .. as it is set as
  non-endable", exit 1: Issue 10 (alternative form, not adopted). The library gaps, without
  reproducers: `annotation.path.join(".")` inline translates but does not build
  (`alloc.slice.Slice.join` unknown, the `Join` instance without fields);
  `header.chars().all(is_tchar)` inline gives "Arrow types are not supported yet" at the function
  (with the warning "could not find the information for item 'all'"), exit 1; a `format!` inline
  translates but does not build (`alloc.fmt.format` and `core.hint.must_use` unknown;
  `core.fmt.Arguments` is `Unit` in the Aeneas library). Hence the seven `prim` functions of A. With
  the body in `check_annotation`, both `check_annotation(..)?;` (the adopted form) and `if let
  Err(e) = check_annotation(..) { return Err(e); }` translate and build; the loop is an Aeneas
  `loop`, not a `partial_fixpoint`.
- O (`has_off_chain_annotation`, `schema_map_has_off_chain_annotation`,
  `subschema_has_off_chain_annotation`, lines 207–238): the unmodified functions: the `match value`
  (Issue 1). With the variants read through `as_object`/`as_array` and the three `any` calls kept:
  "Detected groups of mixed mutually recursive definitions" (the three functions with the
  `FnMut`/`FnOnce` instances of their closures), "Mixed declaration groups .. are not supported
  yet", then "Internal error" on the signatures of many unrelated items, exit 1: Issue 11. With
  `for` loops in place of `any` (with or without an early `return true`): Charon and Aeneas exit 0,
  but Lean rejects the group: "Could not prove '..has_off_chain_annotation_loop' to be monotone in
  its recursive calls" (an Aeneas `loop` inside a `partial_fixpoint` group), then "Cannot add `simp`
  attribute" for the loops; not an Aeneas error report (the Lean side of the same recursion),
  recorded here. The recursion over `Iterator::next` of `map::Iter`, `map::Values` and `slice::Iter`
  translates and builds.

## Issue 1 (Charon): a `match` on a variant of `serde_json::Value` (hunks P, C, H, A, O)

**Effect here.** `primitive_to_string` (line 50), `collect_property_annotations` (line 123),
`param_header_annotations` (line 144), `validate_param_header_annotations` (line 173) and
`subschema_has_off_chain_annotation` (line 231) read the variant of a `&Value` with a pattern.
`serde_json` is opaque in the rmcp settings, so Charon warns "reading the discriminant of an
opaque enum" and flags the LLBC with `has_errors`; `scripts/aeneas-translate.sh` stops. Worked
around by reading the variant through the accessors `Value::as_object`, `as_array`, `as_str`,
`as_bool` and `as_number` (models in `FunsExternal.lean`, "`mcp_headers.rs` x-mcp-header
annotation checks"; `as_str` an earlier model).

<!-- repro: id=param-headers-1 patch=30 hunk=P,C,H,A,O crate=repro edition=2024
     deps=serde_json==1.0.158 charon="--opaque serde_json"
     expect="reading the discriminant of an opaque enum" -->
**Reproducer** (whole-crate translation, `serde_json` opaque as in the crate's Charon settings):

```rust
use serde_json::Value;

pub fn text(value: &Value) -> Option<String> {
    match value {
        Value::String(s) => Some(s.clone()),
        _ => None,
    }
}
```

Result: Charon exit 0 with the warning "reading the discriminant of an opaque enum. Add `--include
serde_json::value::Value` to the `charon` arguments to translate this enum." at `src/lib.rs:4:5`
(the `match`) and the LLBC flagged with errors; Aeneas exit 1: "Unexpected error" at `src/lib.rs`
lines 4:4–8:1 (`scripts/aeneas-issues.sh param-headers-1`, 2026-12-25: STILL PRESENT).

**Draft upstream text (Charon).** "A `match` on a value of an enum of a crate declared opaque
(`--opaque serde_json`, `serde_json::Value`) makes Charon warn 'reading the discriminant of an
opaque enum' and flag the crate as having errors. Expected: either the variants are translated (the
enum is public and not `#[non_exhaustive]`) or the function is marked opaque, without failing the
whole crate." (As `reqparams-1`.)

**Retire when:** `param-headers-1` is FIXED and a re-translation of `rmcp` with the `match`es
restored builds and passes the linkage check; each hunk keeps its other parts while their
reproducers below stay.

## Issue 2 (Aeneas): `contains` on a constant of type `&[&str]` (hunk N)

**Effect here.** `extract_name` chooses the key with `NAME_FROM_NAME.contains(&method)` and the same
for `NAME_FROM_URI` and `NAME_FROM_TASK_ID` (lines 21–31 and 36–41). Aeneas reports
"Unimplemented" at the constant and does not translate the function (exit 1). Worked around by hunk
N: `matches!` with the elements of each constant, in their order (a patch-02 test ties the
patterns to the constants: `pa_extract_name_tables`).

<!-- repro: id=param-headers-2 patch=30 hunk=N crate=repro edition=2024
     expect="\[Error\] Unimplemented" -->
**Reproducer** (whole-crate translation):

```rust
const NAMES: &[&str] = &["a", "b"];

pub fn known(method: &str) -> bool {
    NAMES.contains(&method)
}
```

Result: Charon exit 0, Aeneas exit 1: "Unimplemented" at `src/lib.rs` lines 4:4–4:9 (the
constant); `known` is not translated (`scripts/aeneas-issues.sh param-headers-2`, 2026-12-25: STILL
PRESENT).

**Draft upstream text.** "A function that calls `contains` on a `const` of type `&[&str]` (a
promoted slice of string literals) makes Aeneas report 'Unimplemented' at the constant and skip the
function. Expected: the constant translates (as a global holding a slice of `Str`) and `contains`
uses the library's `Slice::contains`."

**Retire when:** `param-headers-2` and `param-headers-3` are FIXED and a re-translation of `rmcp`
with the constants restored builds and passes the linkage check (the congruence lemma of the
array-literal form must not reappear).

## Issue 3 (Aeneas): `Option::map` with the function item `str::to_owned` (hunk N)

**Effect here.** `extract_name` ends with `params.get(key)?.as_str().map(str::to_owned)` (line 45).
Aeneas reports "Unimplemented" and "Internal error: please file an issue" on the `FnOnce` instance
of `<str as ToOwned>::to_owned` (`alloc/src/str.rs` 260:4–260:32) and does not translate
`extract_name` (exit 1). Worked around by the closure `|name| name.to_owned()`. The class of
`subscriptions-5` (`Into::into`) and `http-checks-12` (`Version::is_old`).

<!-- repro: id=param-headers-3 patch=30 hunk=N crate=repro edition=2024
     expect="\[Error\] Unimplemented"
     expect="ToOwned<alloc::string::String> for str\}::\{impl core::ops::function::FnOnce" -->
**Reproducer** (whole-crate translation):

```rust
pub fn owned(name: Option<&str>) -> Option<String> {
    name.map(str::to_owned)
}
```

Result: Charon exit 0, Aeneas exit 1: "Unimplemented" and "Internal error: please file an issue" at
`alloc/src/str.rs` lines 260:4–260:32 (the `FnOnce` instance of `to_owned`), and "Unimplemented"
for `owned` at `src/lib.rs` lines 2:4–2:27 (`scripts/aeneas-issues.sh param-headers-3`, 2026-12-25:
STILL PRESENT).

**Retire when:** `param-headers-3` is FIXED and a re-translation with `map(str::to_owned)` builds.
Draft issue text: as `subscriptions-5` (not filed).

## Issue 4 (Aeneas): pushing a struct that holds borrows inside a loop or recursion over borrowed entries (hunk C)

**Effect here.** The loop body of `collect_property_annotations` (lines 126–137) pushes a
`PropertyAnnotation { path: path.clone(), schema, header }` (borrows of the schema) into `out:
&mut Vec<PropertyAnnotation<'a>>` while `path: &mut Vec<&'a str>` holds the borrowed names. Aeneas
reports "Found a case of unsupported nested borrows" and does not translate the body (exit 1).
Worked around by hunk C: the loop as a recursion over `Iter::next` and the `if let` with its push
in the helper `push_property_annotation`, which translates.

<!-- repro: id=param-headers-4 patch=30 hunk=C crate=repro edition=2024
     expect="Found a case of unsupported nested borrows" -->
**Reproducer** (whole-crate translation):

```rust
pub struct Found<'a> {
    pub path: Vec<&'a str>,
    pub value: &'a u32,
}

pub fn collect<'a>(items: &'a [(String, u32)], path: &mut Vec<&'a str>, out: &mut Vec<Found<'a>>) {
    for (name, value) in items {
        path.push(name);
        out.push(Found { path: path.clone(), value });
        path.pop();
    }
}
```

Result: Charon exit 0, Aeneas exit 1: "Found a case of unsupported nested borrows" at `src/lib.rs`
lines 7:4–11:5 (the loop) (`scripts/aeneas-issues.sh param-headers-4`, 2026-12-25: STILL
PRESENT).

**Draft upstream text.** "A loop over borrowed entries that pushes a borrowed name onto a `&mut
Vec<&'a str>` and a struct holding a clone of that vector and a borrow of the entry onto a `&mut
Vec<Found<'a>>` makes Aeneas report 'Found a case of unsupported nested borrows'. Expected: the
loop translates (the pushed values borrow from the input, region `'a`)."

**Retire when:** `param-headers-4` is FIXED and a re-translation of `rmcp` with the loop restored
builds (with Issue 1 fixed too) and passes the linkage check.

## Issue 5 (Aeneas): a `filter_map` closure that returns a borrowed field of its argument (hunk H)

**Effect here.** `param_header_annotations` keeps `(annotation.path, header)` for each annotation
with a nonempty string header (lines 142–148); with the variant read through `as_str()` the closure
returns the borrowed `&str` of its argument's field. Aeneas reports "Can't end abstraction .. as it
is set as non-endable" at the closure (exit 1). Worked around by hunk H: the recursion
`push_param_header_annotations` over `vec::IntoIter::next`. The class of `completion-2` and
`http-checks-8` (closures that return a borrow derived from their argument).

<!-- repro: id=param-headers-5 patch=30 hunk=H crate=repro edition=2024
     expect="Can't end abstraction [0-9]+ as it is set as non-endable" -->
**Reproducer** (whole-crate translation):

```rust
pub struct Annotation<'a> {
    pub path: Vec<&'a str>,
    pub header: Option<&'a str>,
}

pub fn headers<'a>(annotations: Vec<Annotation<'a>>) -> Vec<(Vec<&'a str>, &'a str)> {
    annotations
        .into_iter()
        .filter_map(|annotation| match annotation.header {
            Some(header) if !header.is_empty() => Some((annotation.path, header)),
            _ => None,
        })
        .collect()
}
```

Result: Charon exit 0, Aeneas exit 1: "Can't end abstraction 71 as it is set as non-endable" at
`src/lib.rs` lines 9:20–12:9 (the closure), with the library warning for `collect`
(`scripts/aeneas-issues.sh param-headers-5`, 2026-12-25: STILL PRESENT).

**Retire when:** `param-headers-5` is FIXED, the library models `filter_map` and `collect`
(`subscriptions-2`), and a re-translation with the closure restored builds.

## Issue 6 (Aeneas): `Iterator::try_fold` (hunk V)

**Effect here.** `value_at` is `path.iter().try_fold(arguments, |value, key| value.get(key))`
(line 153). Aeneas reports "Internal error, please file an issue" on the signature of
`Iterator::try_fold` and stops with a fatal `CFailure` (exit 2). Worked around by hunk V: the
recursion `value_at_keys` over `slice::Iter::next`.

<!-- repro: id=param-headers-6 patch=30 hunk=V crate=repro edition=2024
     expect="Internal error, please file an issue" -->
**Reproducer** (whole-crate translation):

```rust
pub fn total(xs: &[u32]) -> Option<u32> {
    xs.iter().try_fold(0u32, |acc, x| acc.checked_add(*x))
}
```

Result: Charon exit 0, Aeneas exit 2: "Internal error, please file an issue" at
`core/src/iter/traits/iterator.rs` lines 2500:4–2504:35 and 42:0–42:24, then "Fatal error:
exception Aeneas.Errors.CFailure"; no Lean file is written (`scripts/aeneas-issues.sh
param-headers-6`, 2026-12-25: STILL PRESENT).

**Draft upstream text.** "Any use of `Iterator::try_fold` (here on `slice::Iter` with a closure
returning `Option`) makes Aeneas fail with 'Internal error, please file an issue' while translating
the signature of `try_fold` (`core/src/iter/traits/iterator.rs` lines 2500–2504), then abort with
`CFailure` at the `Iterator` trait. Expected: the signature translates (its `R: Try<Output = B>`
bound) or the method is skipped."

**Retire when:** `param-headers-6` is FIXED, the library models `try_fold`, and a re-translation
with `try_fold` restored builds.

## Issue 7 (Aeneas): a loop that carries a borrowed `&Value` (alternative form of hunk V)

**Effect here.** The form without recursion, `let mut value = arguments; for key in path { match
value_get(value, key) { Some(next) => value = next, None => return None } } Some(value)`, gives
"Nested borrows are not supported yet" at the loop. Not adopted; hunk V uses the recursion.

<!-- repro: id=param-headers-7 patch=none crate=repro edition=2024
     deps=serde_json==1.0.158 charon="--opaque serde_json"
     note="alternative form of hunk V, not adopted; V depends on param-headers-6"
     expect="Nested borrows are not supported yet" -->
**Reproducer** (whole-crate translation, `serde_json` opaque):

```rust
use serde_json::Value;

fn member<'a>(value: &'a Value, key: &str) -> Option<&'a Value> {
    match value.as_object() {
        Some(map) => map.get(key),
        None => None,
    }
}

pub fn value_at<'a>(arguments: &'a Value, path: &[&str]) -> Option<&'a Value> {
    let mut value = arguments;
    for key in path {
        match member(value, key) {
            Some(next) => value = next,
            None => return None,
        }
    }
    Some(value)
}
```

Result: Charon exit 0, Aeneas exit 1: "Nested borrows are not supported yet" at `src/lib.rs` lines
12:4–19:1 (`scripts/aeneas-issues.sh param-headers-7`, 2026-12-25: STILL PRESENT).

**Retire when:** not a hunk; recorded so that the next upgrade can re-check the alternative.

## Issue 8 (Aeneas): a loan and its borrow in one region abstraction, in a loop over borrowed schemas (hunk A)

**Effect here.** The loop of `validate_param_header_annotations` (lines 171–198) reads, for each
annotation, its schema's `type` (`annotation.schema.get("type")`) and returns early on an error.
With every other part of hunk A applied but the body kept in the loop, Aeneas reports
"Unimplemented: found a loan and its corresponding borrow in the same region abstraction (this can
happen in some situations involving the 'static lifetime)" at that `match` (exit 1). Worked around
by hunk A: the body in the function `check_annotation`, called once per annotation with `?`.

<!-- repro: id=param-headers-8 patch=30 hunk=A crate=repro edition=2024
     deps=serde_json==1.0.158 charon="--opaque serde_json"
     expect="found a loan and its corresponding borrow in the same region abstraction" -->
**Reproducer** (whole-crate translation, `serde_json` opaque):

```rust
use serde_json::Value;

pub struct Item<'a> {
    pub schema: &'a Value,
}

pub fn check(items: Vec<Item<'_>>) -> Result<(), String> {
    for item in items {
        let ty = match item.schema.as_object() {
            Some(map) => map.get("type"),
            None => None,
        };
        let ty = match ty {
            Some(ty) => ty.as_str(),
            None => None,
        };
        match ty {
            Some("a" | "b") => {}
            _ => return Err(String::new()),
        }
    }
    Ok(())
}
```

Result: Charon exit 0, Aeneas exit 1: "Unimplemented: found a loan and its corresponding borrow in
the same region abstraction (this can happen in some situations involving the 'static lifetime)" at
`src/lib.rs` lines 9:17–11:24 (the first `match`) (`scripts/aeneas-issues.sh param-headers-8`,
2026-12-25: STILL PRESENT). In the crate, the same body in a helper function called once per item
translates (measurement above, hunk A).

**Draft upstream text.** "A loop over a `Vec` of structs holding a `&'a Value` that looks up a
member by a string literal and matches the `Option<&str>` it yields against string patterns, with
an early `return`, makes Aeneas report 'Unimplemented: found a loan and its corresponding borrow in
the same region abstraction'. The same body in a helper function called from the loop translates.
Expected: the loop translates."

**Retire when:** `param-headers-8` is FIXED and a re-translation with the body back in the loop
builds and passes the linkage check (the `prim` functions of A stay while `join`, `chars().all` and
`format!` have no exact library model).

## Issue 9 (Aeneas): `Option::and_then` with the function item `Value::as_str` (hunk A)

**Effect here.** The type check reads `annotation.schema.get("type").and_then(Value::as_str)` (line
189). Aeneas reports "Unimplemented" and "Internal error: please file an issue" on the `FnOnce`
instance of `Value::as_str` (`value/mod.rs` 519:4–519:40) and does not translate the function
(exit 1). Worked around by a `match` with the same two arms. The class of Issue 3.

<!-- repro: id=param-headers-9 patch=30 hunk=A crate=repro edition=2024
     deps=serde_json==1.0.158 charon="--opaque serde_json"
     expect="\[Error\] Unimplemented"
     expect="Internal error: please file an issue" -->
**Reproducer** (whole-crate translation, `serde_json` opaque):

```rust
use serde_json::{Map, Value};

pub fn type_of(schema: &Map<String, Value>) -> Option<&str> {
    schema.get("type").and_then(Value::as_str)
}
```

Result: Charon exit 0, Aeneas exit 1: "Unimplemented" and "Internal error: please file an issue" at
serde_json `value/mod.rs` lines 519:4–519:40 (the `FnOnce` instance of `Value::as_str`), and
"Unimplemented" for `type_of` at `src/lib.rs` lines 4:4–4:46 (`scripts/aeneas-issues.sh
param-headers-9`, 2026-12-25: STILL PRESENT).

**Retire when:** `param-headers-9` is FIXED and a re-translation with `and_then(Value::as_str)`
builds.

## Issue 10 (Aeneas): `Option::and_then` with a closure returning a borrow of its argument (alternative form of hunk A)

**Effect here.** `.and_then(|ty| ty.as_str())` in place of the function item gives "Can't end
abstraction .. as it is set as non-endable" at the closure. Not adopted; hunk A uses a `match`.
The class of `http-checks-8`.

<!-- repro: id=param-headers-10 patch=none crate=repro edition=2024
     deps=serde_json==1.0.158 charon="--opaque serde_json"
     note="alternative form of hunk A, not adopted; A depends on param-headers-9"
     expect="Can't end abstraction [0-9]+ as it is set as non-endable" -->
**Reproducer** (whole-crate translation, `serde_json` opaque):

```rust
use serde_json::{Map, Value};

pub fn type_of(schema: &Map<String, Value>) -> Option<&str> {
    schema.get("type").and_then(|ty| ty.as_str())
}
```

Result: Charon exit 0, Aeneas exit 1: "Can't end abstraction 9 as it is set as non-endable" at
`src/lib.rs` lines 4:32–4:48 (the closure) (`scripts/aeneas-issues.sh param-headers-10`,
2026-12-25: STILL PRESENT).

**Retire when:** not a hunk; recorded so that the next upgrade can re-check the alternative.

## Issue 11 (Aeneas): `Iterator::any` with a closure in mutually recursive functions (hunk O)

**Effect here.** The three off-chain functions call each other through the closures of three `any`
calls (lines 208, 225 and 235). Aeneas groups the functions with the `FnMut`/`FnOnce` instances of
their closures and reports "Detected groups of mixed mutually recursive definitions" and "Mixed
declaration groups .. are not supported yet", then fails on many unrelated items (exit 1). Worked
around by hunk O: each `any` as a recursion over `Iterator::next` with `||`.

<!-- repro: id=param-headers-11 patch=30 hunk=O crate=repro edition=2024
     expect="Detected groups of mixed mutually recursive definitions" -->
**Reproducer** (whole-crate translation):

```rust
pub struct Node {
    pub mark: bool,
    pub children: Vec<Node>,
}

pub fn any_marked(nodes: &[Node]) -> bool {
    nodes.iter().any(|node| marked(node))
}

pub fn marked(node: &Node) -> bool {
    node.mark || any_marked(&node.children)
}
```

Result: Charon exit 0, Aeneas exit 1: "Detected groups of mixed mutually recursive definitions",
"Mixed declaration groups (which contain both type and function declarations or functions and
traits, for instance) are not supported yet", then "Internal error: please file an issue" for
`any_marked` and `marked` (`src/lib.rs` lines 6:0–8:1 and 10:0–12:1) (`scripts/aeneas-issues.sh
param-headers-11`, 2026-12-25: STILL PRESENT). In the crate, `for` loops in place of `any`
translate but do not build (measurement above, hunk O).

**Draft upstream text.** "Two functions that call each other, one through a closure passed to
`Iterator::any`, make Aeneas report 'Detected groups of mixed mutually recursive definitions' (the
functions with the `FnMut`/`FnOnce` instances of the closure) and stop. Expected: the closure's
instances are translated as part of the recursive group, or the group is split."

**Retire when:** `param-headers-11` is FIXED (with Issue 1) and the library models `any`; the
`for`-loop form also needs Lean to accept an Aeneas `loop` inside a `partial_fixpoint` group (see
the measurement above).

## Last run

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `param-headers-1`, `param-headers-2`, `param-headers-3`,
`param-headers-4`, `param-headers-5`, `param-headers-6`, `param-headers-7`, `param-headers-8`,
`param-headers-9`, `param-headers-10` and `param-headers-11` STILL PRESENT, the same verdict, with
the same Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f` the same day.
Per hunk: no retirement candidate. The hunk that no reproducer names, G, was measured on 2026-12-29
with this toolchain by re-translating without it (`value_get` removed and `Value::get` restored at
its five calls; record only, human decision of 2026-12-29): the translation succeeds, but the
template gains `Value::get` and the methods of the sealed trait `serde_json::value::Index`, and the
`lake build` fails (11 errors), so G is kept; no retirement candidate (`../evidence/README.md`,
"Hunk-deletion trials of 2026-12-29 (step 8, Aeneas nightly-2026.12.24-e70d34e)").

Pin bump SJ2 (2026-12-31): the markers of `param-headers-1`, `param-headers-7`, `param-headers-8`,
`param-headers-9` and `param-headers-10` move from `serde_json==1.0.157` to `serde_json==1.0.158`;
`scripts/aeneas-issues.sh` on these five with `nightly-2026.12.24-e70d34e`, once with the markers of
1.0.157 and once with those of 1.0.158 (the locks resolving that version): STILL PRESENT in both
runs, Charon exit 0 and Aeneas exit 1 each, the same messages. The marker change follows the
standing rule SJ2a for pin bumps (`../../docs/DECISIONS.md`, row SJ2a). Re-run in SJ2 fix round 1
(2026-12-31): `scripts/aeneas-issues.sh` on the nine reproducers the bump moved (these five,
`initialization-4` and three of `aeneas-http-checks.md`), once at `ae0162d0` with the markers of
1.0.157 and once at `6c0f2ca7` with those of 1.0.158 (the locks resolving that version), exit 0
each: the same verdicts (all STILL PRESENT), Charon and Aeneas exit codes and messages (the logs
compared with paths, version strings, progress output (cargo's status lines included) and timings
normalised); per hunk in both
runs: A and P keep, C, H and O not decided (`param-headers-4`, `param-headers-5` and
`param-headers-11` were not in the run; `param-headers-7` and `param-headers-10` are `patch=none`
and enter no summary); no retirement candidate.

Before 2026-12-29: `scripts/aeneas-issues.sh param-headers-1 … param-headers-11` (2026-12-25, pinned
bundle `nightly-2026.12.08-0a8562f`, exit 0): all eleven STILL PRESENT (Charon exit 0 each; Aeneas
exit 1, exit 2 for `param-headers-6`); per hunk: keep patch 30 A, C, H, N, O, P and V; no retirement
candidate. Without a reproducer: hunk G (a missing model, not an error), the array-literal form of
N (the linkage check, not an error), the `prim` parts of P and A (library gaps: `ToString` through
`Display`, `join`, `chars().all`, `format!`), the Lean monotonicity failure of the `for`-loop form
of O, and the loop form of H (the class of `transport-3`).
