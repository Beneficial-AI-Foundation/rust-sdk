# Translation blockers of the synchronous helpers of `handler/server/skill_catalog.rs` (SC01–SC08)

Status: **worked around** by translation patch 29 (`formal/trusted/patches/29-skill-catalog.patch`;
human decisions SCD1–SCD4 of 2026-12-23: SCD1 the scope SC01–SC08, SCD2 the cargo feature
`skills-fs` in the translated feature set, SCD4 the hunks P1, U1, T1, M1, I1, C1, D1 with the
module `prim`, the Charon `opaque` entry of that module and its models, accepted for translation
review; SCD5 and SCD6 of 2026-12-24: D1 as a closure, the form of U1 and the nine `prim` functions
and models confirmed; signed off on 2026-12-24, SCD9).
**No upstream issue filed** as of 2026-12-24; the drafts below are not filed. Measured 2026-12-24
with Aeneas `nightly-2026.12.08-0a8562f`, Charon 0.1.338, Rust `nightly-2026-11-25`. The crate
measurement translates scratch copies of the work tree with patches 01–28 and patch 29 with one
hunk (or one part of a hunk) reverted or replaced by the form named, with the translated features
(FEATURES of `scripts/aeneas-translate.sh`, with `skills-fs`), the other options of that script
and the full `start_from` list. Each standalone reproducer is a one-file crate (`[package] name =
"repro"`, `edition = "2024"`, no dependency, an empty `[workspace]`), translated as
`scripts/aeneas-issues.sh` runs it (with the `--opaque` options its marker names, standing for the
Charon settings of the crate); each was run on 2026-12-24 with the result stated. Line numbers of
`handler/server/skill_catalog.rs` below are those of upstream `7caec76` (blob `914026a`), which
patches 01–28 leave unchanged (patch 02's tests of this cycle lie after line 944), unless a
variant's own lines are named.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `skill-catalog-1`, `skill-catalog-2`, `skill-catalog-3` and
`skill-catalog-4` STILL PRESENT, the same verdict, with the same Charon and Aeneas exit codes, as in
a run with `nightly-2026.12.08-0a8562f` the same day. Per hunk: keep patch 29 P1, U1 and C1; no
retirement candidate. The hunks that no reproducer names, T1, M1, I1 and D1, were measured on
2026-12-29 with this toolchain by re-translating without each (record only, human decision of
2026-12-29): T1, M1 and D1 still needed, as the header states (Aeneas exit 2 on the `Pattern` trait
for T1 and M1; for D1, Aeneas exit 1, "Unimplemented" on `map(Into::into)`, the body of
`directory_child` not translated); without I1 the translation succeeds, but `!=` adds the five `ne`
and the `lake build` fails (7 errors; the header's reason, the `ne` field in every `PartialEq`
instance record, is not reached, as the build fails first), so I1 is kept; no retirement candidate
(`../evidence/README.md`, "Hunk-deletion trials of 2026-12-29 (step 8, Aeneas
nightly-2026.12.24-e70d34e)").

Measurement (2026-12-24), per hunk of patch 29 (the details are in the patch header, "Why each
hunk is needed"; the variants of U1 and I1 were run again in translation review round 1 on the
adopted form of the patch, U1 as `for &byte in path.as_bytes()` and D1 as the closure, with the
results below):

- P1 (`parent`, `file_name`) and M1 (`mime_type_of`): `str::rsplit_once` with a `char` pattern
  inline: "Unimplemented" at `core/src/str/mod.rs` 2024:4–2026:53 (its signature) and
  `core/src/str/pattern.rs` 103:0–103:31 (the `Pattern` trait), fatal `CFailure`, Aeneas exit 2:
  the known `Pattern` gap (B2), worked around by the `prim` wrappers of patches 04, 06, 07, 22, 23
  and 28; no new reproducer. With the call in `prim` and `map_or` with its closures kept (P1):
  "Can't end abstraction .. as it is set as non-endable" on both closures, exit 1: Issue 1.
- T1 (`is_textual`): `str::starts_with` with a `&str` pattern inline: "Unimplemented" at
  `core/src/str/pattern.rs` 103:0–103:31, fatal `CFailure`, exit 2: B2; no new reproducer.
- U1 (`uri_of`): the unmodified function, and the function with only `String::from(URI_SCHEME)`
  kept: "Joining region abstractions containing shared loans whose shared value contains borrows
  is not supported yet" at the loop, exit 1: Issue 2. With only `byte as char` kept:
  "Unreachable" at the loop, exit 1: Issue 3. With only `format!("%{byte:02X}")` kept: Charon and
  Aeneas exit 0, but the call becomes `alloc.fmt.format` of a `core.fmt.Arguments`, which is
  `Unit` in the Aeneas library (`Aeneas/Std/Core/Fmt.lean` line 50), so it has no exact model (as
  patches 08 and 15; four new externals: `alloc::fmt::format`, `UpperHex::fmt` for `u8`,
  `Argument::new_upper_hex`, `core::hint::must_use`); not an Aeneas error, no reproducer. With only `for byte in path.bytes()`
  kept: Charon and Aeneas exit 0, but the loop calls `Iterator::next` of `core::str::iter::Bytes`,
  which has no model (a new external; not built); `for &byte in path.as_bytes()` uses the slice
  iterator of the Aeneas library. A library gap, no reproducer.
- I1 (`is_manifest`): with `!=`, Charon and Aeneas exit 0, but every `PartialEq` instance record
  of the full translation gains the field `ne` (21 fields; 17 records change from `def` to
  `impl_def`), and the functions template gains five externals with no model (the `ne` of
  `PartialEq` for `Arc<T>`, for `String` with `str` and with `&str`, for `bool` and for `char`).
  Not an Aeneas issue: the reason of patch 06 hunk H9 (AD3), patch 16 hunk S2, patch
  27 hunk G and patch 28 hunk E1; no reproducer.
- C1 (`check_walked`): the unmodified function, and the function with only the `find` kept:
  "Unimplemented: found an occurrence of a lifetime constraint relating .." on the signature of the
  `find` of `slice::Iter` (`core/src/slice/iter/macros.rs` 338:12–341:46), then "Internal error:
  please file an issue" for the function, exit 1: Issue 4. With only the `filter`, `clone`,
  `count`, `map` and `sum` kept: Charon and Aeneas exit 0 with the warnings "could not find the
  information for item .." for `filter`, `count`, `map` and `sum` (the library gap
  `subscriptions-2`) and eleven new externals without a model; not built. The two `format!`: as
  U1 (with the second kept: `alloc.fmt.format`, a new external).
- D1 (`directory_child`): `Option::map` with the function item `Into::into`: "Unimplemented" at
  the call (variant lines 413:33–413:63), exit 1: the function-item limitation of
  `subscriptions-5` and `http-checks-12`; no new reproducer. `map(String::from)`:
  "Unimplemented" and "Internal error" at `alloc/src/string.rs` 3355:4–3355:30, exit 1.
  `map(|m| m.into())` translates (exit 0, no new external) and is the adopted form (SCD5).

## Issue 1 (Aeneas): `Option::map_or` with a closure that returns a borrow of its argument (hunk P1)

**Effect here.** `parent` and `file_name` (lines 710–716) are
`path.rsplit_once('/').map_or(d, |(parent, _)| parent)` and `.map_or(path, |(_, name)| name)`;
each closure returns one of the two `&str` slices of its tuple argument. With the `rsplit_once`
call moved into `prim`, Aeneas reports "Can't end abstraction .. as it is set as non-endable" on
each closure and does not translate the closure bodies (exit 1). Worked around by hunk P1: a
`match` on the result with the same two arms, which translates. The same shape as `completion-2`
(closures returning a borrow of their argument) and `http-checks-8` (`Option::and_then` with such
a closure).

<!-- repro: id=skill-catalog-1 patch=29 hunk=P1 crate=repro edition=2024
     charon="--opaque repro::prim"
     expect="Can't end abstraction [0-9]+ as it is set as non-endable" -->
**Reproducer** (whole-crate translation, the module `prim` opaque as in the crate's Charon
settings):

```rust
mod prim {
    pub fn rsplit_once_slash(path: &str) -> Option<(&str, &str)> {
        path.rsplit_once('/')
    }
}

pub fn parent(path: &str) -> &str {
    prim::rsplit_once_slash(path).map_or("", |(parent, _)| parent)
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh skill-catalog-1`, 2026-12-24: STILL
PRESENT): "Can't end abstraction 11 as it is set as non-endable" at `src/lib.rs` lines 8:45–8:65
(the closure); its body is generated as `sorry` (one in the output). The same function with `match
prim::rsplit_once_slash(path) { Some((parent, _)) => parent, None => "" }` is hunk P1.

**Draft upstream text.** "A closure passed to `Option::map_or` that returns one of the borrowed
components of its tuple argument (`|(parent, _)| parent` on an `Option<(&str, &str)>`) makes Aeneas
report 'Can't end abstraction N as it is set as non-endable' and skip the closure body. Expected:
the closure translates (its result borrows from the argument's region), as the equivalent `match`
does."

**Retire when:** `skill-catalog-1` is FIXED and a re-translation of `rmcp` with `map_or` (the call
kept in `prim`, B2 still open) builds and passes the linkage check.

## Issue 2 (Aeneas): a `String` built from a `&'static str` global before a loop that changes it (hunk U1)

**Effect here.** `uri_of` (lines 718–728) starts with `let mut uri = String::from(URI_SCHEME);`
(`URI_SCHEME` a `const &str`, line 118) and then pushes into `uri` in a loop over the bytes of the
path. Aeneas reports "Joining region abstractions containing shared loans whose shared value
contains borrows is not supported yet" at the loop and does not translate the body (exit 1). With
the string built by `prim::uri_scheme()` (opaque) the loop translates; with the literal
`String::from("skill://")` too (not adopted: the patch would hold a copy of the constant's value).

<!-- repro: id=skill-catalog-2 patch=29 hunk=U1 crate=repro edition=2024
     expect="Joining region abstractions containing shared loans whose shared value contains borrows is not supported yet" -->
**Reproducer** (whole-crate translation):

```rust
const SCHEME: &str = "skill://";

pub fn uri_of(path: &str) -> String {
    let mut uri = String::from(SCHEME);
    for &byte in path.as_bytes() {
        uri.push(char::from(byte));
    }
    uri
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh skill-catalog-2`, 2026-12-24: STILL
PRESENT): "Joining region abstractions containing shared loans whose shared value contains borrows
is not supported yet" at `src/lib.rs` lines 5:4–7:5 (the loop); the body of `uri_of` is generated
as `sorry`.

**Draft upstream text.** "Converting a `&'static str` constant into a `String` with `String::from`
before a loop that mutates that `String` makes Aeneas report 'Joining region abstractions containing
shared loans whose shared value contains borrows is not supported yet' at the loop. The same
function with a string literal in place of the constant translates. Expected: the borrow of the
constant ends at the call (the `String` owns its bytes), so the loop translates."

**Retire when:** `skill-catalog-2` is FIXED and a re-translation of `rmcp` with
`String::from(URI_SCHEME)` inline builds and passes the linkage check (`prim::uri_scheme` then
goes; `prim::percent_byte` stays while `format!` has no model).

## Issue 3 (Aeneas): `byte as char` in a loop body (hunk U1)

**Effect here.** `uri_of` pushes `byte as char` (line 722). With the rest of U1 applied and the
cast kept, Aeneas reports "Unreachable" at the loop and does not translate the body (exit 1).
Worked around by `char::from(byte)` (the `From<u8> for char`, an earlier project model in
`FunsExternal.lean`; in Rust it is `i as char`, `core/src/char/convert.rs` lines 217–231).

<!-- repro: id=skill-catalog-3 patch=29 hunk=U1 crate=repro edition=2024
     expect="Unreachable" -->
**Reproducer** (whole-crate translation):

```rust
pub fn latin1(bytes: &[u8]) -> String {
    let mut out = String::new();
    for &byte in bytes {
        out.push(byte as char);
    }
    out
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh skill-catalog-3`, 2026-12-24: STILL
PRESENT): "Unreachable" at `src/lib.rs` lines 3:4–5:5 (the loop); the output is partial: the
loop body is cut off after `let c ← lift (` (the cast) and `latin1` itself is missing, as the
garbled `Funs.lean` of the crate measurement.

**Draft upstream text.** "A cast `u8 as char` inside a loop makes Aeneas fail with 'Unreachable'
at the loop. `char::from(u8)` in the same place translates. Expected: the cast translates as the
total conversion `U+0000`–`U+00FF`."

**Retire when:** `skill-catalog-3` is FIXED and a re-translation of `rmcp` with `byte as char`
builds and passes the linkage check.

## Issue 4 (Aeneas): `slice::Iter::find` over a slice of references (hunk C1)

**Effect here.** `check_walked` (lines 420–439) starts with `entries.iter().find(|entry|
entry.kind == Kind::Unsupported)` over `entries: &[&Entry]`. Aeneas reports "Unimplemented: found
an occurrence of a lifetime constraint relating a higher-ranked lifetime to a free lifetime." on the signature of the `find` that `slice::Iter`
overrides (`core/src/slice/iter/macros.rs` 338:12–341:46), then "Internal error: please file an
issue" for `check_walked` (exit 1). Worked around by hunk C1: the `find` in
`prim::first_unsupported`, opaque and modelled.

<!-- repro: id=skill-catalog-4 patch=29 hunk=C1 crate=repro edition=2024
     expect="found an occurrence of a lifetime constraint relating" -->
**Reproducer** (whole-crate translation):

```rust
#[derive(PartialEq)]
pub enum Kind {
    File,
    Unsupported,
}

pub struct Entry {
    pub kind: Kind,
}

pub fn has_unsupported(entries: &[&Entry]) -> bool {
    entries.iter().find(|entry| entry.kind == Kind::Unsupported).is_some()
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh skill-catalog-4`, 2026-12-24: STILL
PRESENT): "Unimplemented: found an occurrence of a lifetime constraint relating a higher-ranked
lifetime to a free lifetime." (twice, for the signature and for the function) at
`core/src/slice/iter/macros.rs` lines 338:12–341:46, then "Internal error: please file an issue";
the output is partial.

**Draft upstream text.** "`Iterator::find` of `core::slice::Iter<'a, &Entry>` with a closure makes
Aeneas report 'Unimplemented: found an occurrence of a lifetime constraint relating a higher-ranked
lifetime to a free lifetime' on the signature of `find` (whose predicate is `FnMut(&Self::Item) ->
bool`, a higher-ranked borrow of a `&'a Entry`), and then 'Internal error' on the caller. Expected:
the `find` override of `slice::Iter` translates, or is modelled by the library."

**Retire when:** `skill-catalog-4` is FIXED and the library models `find` of `slice::Iter`, and the
`filter`/`count`/`map`/`sum` chain has models (`subscriptions-2`), and `format!` has an exact
model; until then the four `prim` functions of C1 stay.
