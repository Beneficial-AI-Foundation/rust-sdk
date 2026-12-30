# Translation blockers of the `transport/` helpers (TR01–TR44)

Status: **worked around** by translation patch 23 (`formal/trusted/patches/23-transport.patch`,
human decisions of 2026-12-08, scope M). **No upstream issue filed** as of 2026-12-09; the drafts
below are not filed. Measured 2026-12-09 with Aeneas `nightly-2026.11.28-b434e6e` (the pin until
2026-12-11), Charon 0.1.329, Rust `nightly-2026-11-25`, Lean `v4.36.0`. The crate measurement
translates the copy of upstream `7caec76` with patches 01–22 and patch 23 with one hunk (or one part
of a hunk) reverted at a time, with the start points of `crates/rmcp/Cargo.toml` and the options of
`scripts/aeneas-translate.sh`. The standalone reproducers are one-file crates (`[package] name =
"repro"`, `edition = "2024"`, no dependency, an empty `[workspace]`), translated as
`scripts/aeneas-issues.sh` runs them; each was run on 2026-12-09 (`transport-3` on 2026-12-10) with
the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `transport-1`, `transport-2` and `transport-3` STILL PRESENT,
the same verdict, with the same Charon and Aeneas exit codes, as in a run with
`nightly-2026.12.08-0a8562f` the same day. The workaround is still needed. The hunks of the patch
that no reproducer names were re-measured on 2026-12-29 with this toolchain by re-translating
without each (record only, human decision of 2026-12-29), with the results of 2026-12-12: H2, E1,
S1, S2, Q1, A1 and O2 still needed (Aeneas exit 2 on the `Pattern` trait); without U1, V1, V3, A2,
A3, O1 or O3 the translation succeeds, but the `lake build` then fails on the externals the hunk
avoids, so they are kept; no retirement candidate (`../evidence/README.md`, "Hunk-deletion trials of
2026-12-29 (step 8, Aeneas nightly-2026.12.24-e70d34e)").

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `transport-1`, `transport-2`, `transport-3` STILL PRESENT,
the same verdict as with `nightly-2026.11.28-b434e6e`. The workaround is still needed. The hunks of
the patch that no reproducer names were re-measured on 2026-12-12 with the same toolchain by
re-translating without each (human decision AU7; record only, human decision AU10): H2, E1, S1, S2,
Q1, A1 and O2 still needed (Aeneas exit 2 on the `Pattern` trait, `core/src/str/pattern.rs`
103:0-103:31); without U1, V1, V3, A2, A3, O1 or O3 the translation succeeds, but the `lake build`
then fails on the externals the hunk avoids (`uuid` and the blanket `ToString` for U1; `format!` for
V1; `Full`, `poll_frame` and the types `Context`, `Frame`, `Full` for V1 and V3; `str::trim` for A2,
O1; `Iterator::filter_map`, `FilterMap::next` and the type `FilterMap` for A3, O3), so they are
kept; no retirement candidate (`../evidence/README.md`, "Hunk-deletion trials of 2026-12-12 (AU7)").

Measurement (2026-12-09), per hunk of patch 23 reverted alone (the details and the reasons each
form has no exact model are in the patch header, "Why each hunk is needed"; 20 runs on the original
scratch tree, before it was lost on 2026-12-09, carried over to the rebuilt tree and not re-run):

- H1, the constant `RESERVED_HEADERS: &[&str]` iterated: "Unimplemented" at its use, the body of
  `validate_custom_header` not translated (exit 1): Issue 2 below (`transport-2`; as patch 06,
  hunk H1). The `name.to_string()` inline: exit 0, but the blanket `ToString` and `Display for
  HeaderName` (library gap: `core::fmt` is not modelled, as patch 12).
- H2, E1, S1, S2, Q1 (`split_once`), O2 (`strip_suffix`), A1 (`trim_matches`): "Unimplemented" at
  `core/src/str/pattern.rs` lines 103:0-103:31 (the `Pattern` trait), fatal `CFailure`, exit 2.
  The known `Pattern` gap (B2), worked around by the prim wrappers of patches 04, 06, 07 and 22;
  no new reproducer.
- S2 besides `Pattern`, A3, O3: the iterator adapters `filter_map`, `flat_map`, `all` over the
  abstract `Iterator` of the Aeneas library have no model (A3, O3 reverted: exit 0, but
  `FilterMap`, its `next` and `Iterator::filter_map`); the same library gap as hunk S3 of
  patch 22 and Issue 2 of [`aeneas-subscriptions.md`](aeneas-subscriptions.md). Not a translation
  error; no reproducer.
- A2, O1 and the `trim` of O2 (`str::trim` inline): exit 0, one external `core::str::trim`; an
  exact model is possible (the `trim` model of patch 06); kept in prim for one model per
  expression. Not an Aeneas issue.
- Q1 (`whole != "0"` inline): exit 0, but `ne` of four derived `PartialEq` instances (as patch
  06, hunk H9, AD3). Not an Aeneas issue.
- U1 (`Uuid::new_v4().to_string()` inline): exit 0, but `Uuid::new_v4` (I/O: the random source),
  `Display for Uuid` and the blanket `ToString` (library gap). Not an Aeneas issue.
- V1 (`format!` inline): exit 0, but `alloc::fmt::format`, `core::hint::must_use` and two
  `Display` instances (library gap: `core::fmt::Arguments` is `Unit`). V1 and V3 (the boxed
  `Full` body inline): exit 0, but `Full`'s `Body::poll_frame`, whose signature names the Aeneas
  library's axiom type `core::pin::Pin`, which the axiom audit rejects in a model (a library gap,
  not reduced; the bodies are opaque values under TRD2 in any case).
- V2: Issue 1 below.

Measurement (2026-12-10, review round 7), the five slicing `prim` functions of hunks S1 and S2
(`char_at`, `slices`, `accept_count`, `accept_value`, `essence_slices`; new functions, not upstream
expressions; patch header, "prim of S1 and S2"):

- `essence_slices`, measured in the crate: an S2 variant of the patch-23 copy, with
  `accepted_media_types` rewritten as two nested `while` loops (over the `Accept` values and over
  their entries) that push `&value[essence_start..essence_end]` into a `Vec<&str>` instead of
  calling `push_accepted_essences` and `essence_slices` (reviewer a of round 7), gives "Internal
  error, please file an issue. Found an already registered mapping: abs@50 -> borrow@2" at the
  loop, "Could not translate the body of function
  'rmcp::transport::streamable_http_server::tower::accepted_media_types", and
  `scripts/aeneas-translate.sh` stops (aeneas exit 1).
- `slices`, measured standalone only (S1's pattern; `slices` itself was not reverted in the
  crate): a one-file crate as above whose function `pieces(value: &'a str, ranges: &[(usize,
  usize)]) -> Vec<&'a str>` pushes `&value[start..end]` for each range in a `while` loop gives the
  same internal error ("Found an already registered mapping: abs@37 -> borrow@2", the body of
  `pieces` not translated, exit 1); the same pushes of two fixed ranges without a loop translate
  (exit 0). Reviewer b of round 7 measured both; the worker re-ran both with the pinned bundle on
  2026-12-10 with the same results. Reviewer b also found that a loop pushing borrowed `&'a str`
  elements of a slice into a `Vec<&'a str>`, and a helper with such a loop called in a loop,
  report "Found a case of unsupported nested borrows" (exit 1; not re-run by the worker).
- `char_at`, `accept_count`, `accept_value`: a design choice of the rewrite, not measured. Whether
  `get_all(ACCEPT)` inline meets Issue 1 below (`transport-1`) is not measured; it has the same
  `K: AsHeaderName` bound as `get` in hunk V2 (`http-1.6.0/src/header/map.rs` lines 940–943).

The standalone source of the `slices` measurement is the reproducer of Issue 3 below
(`transport-3`).

## Issue 1 (Aeneas): the instance of a trait with a generic method is emitted ill-typed (hunk V2)

**Effect here.** TR14 `validate_protocol_version_header` (`streamable_http_server/tower.rs` lines
434–467 at `7caec76`) calls `headers.get(HEADER_MCP_PROTOCOL_VERSION)`, i.e.
`HeaderMap::get::<&str>` with the bound `K: AsHeaderName`, whose parent trait `Sealed` has the
generic methods `try_entry<T>` and `find<T>` (`http-1.6.0/src/header/map.rs` lines 4045–4183,
module `as_header_name`). Aeneas emits the instance of
`Sealed` for `&str` as `{ try_entry := fun (T : Type) => …try_entry, find := fun (T : Type) =>
…find, … }`, while the structure field is `try_entry : forall {T : Type}, Self → …`: Lean first
introduces the implicit `T` of the expected type and then binds the explicit `(T : Type)` to the
`Self` argument, so the instance does not type-check ("Type mismatch … but is expected to have
type `http.header.map.HeaderMap T✝ → …`", `translation/Rmcp/Funs.lean`, whatever the external
model of the method). Worked around by hunk V2: the original `headers.get(..)` in the function
`prim::get_header`, opaque in the translation, so the trait and its instance are not reached.

<!-- repro: id=transport-1 patch=23 hunk=V2 crate=repro edition=2024 check=manual
     expect='fun \(T : Type\) =>' -->
**Reproducer** (whole-crate translation; the generated instance binds the method's type
parameter explicitly, which Lean rejects against the implicit binder of the field):

```rust
pub trait Find {
    fn find<T>(&self, items: &[T]) -> Option<usize>;
}

impl Find for &str {
    fn find<T>(&self, items: &[T]) -> Option<usize> {
        if items.len() > self.len() { Some(self.len()) } else { None }
    }
}

pub fn get<K: Find, T>(key: K, items: &[T]) -> Option<usize> {
    key.find(items)
}

pub fn get_ab(items: &[u8]) -> Option<usize> {
    get("ab", items)
}
```

## Issue 2 (Aeneas): a constant of type `&[&str]` is not translated (hunk H1)

**Effect here.** TR01 `validate_custom_header` (`common/http_header.rs` lines 30-45 at `7caec76`)
iterates the constant `RESERVED_HEADERS: &[&str]` (lines 20-25). Aeneas reports "Unimplemented" at
the use of the constant (`http_header.rs` lines 34:7-34:23 of the patched copy, H1 reverted) and
does not translate the body of the function (the script then stops: the target has no body). The
same gap as hunk H1 of patch 06 (constants of type `&[&str]` and `[&str; N]` in `auth.rs`), which
has no reproducer in the repository. Worked around by hunk H1: the four elements as a local array
`let reserved: [&str; 4] = [..]`, which translates (a local array of string literals and
constants of type `&str`).

<!-- repro: id=transport-2 patch=23 hunk=H1 crate=repro edition=2024
     expect='Unimplemented'
     expect='Could not translate the body of function .repro::is_reserved' -->
**Reproducer** (whole-crate translation):

```rust
pub const RESERVED: &[&str] = &["accept", "last-event-id"];

pub fn is_reserved(name: &str) -> bool {
    let mut index = 0;
    while index < RESERVED.len() {
        if RESERVED[index] == name {
            return true;
        }
        index += 1;
    }
    false
}
```

## Issue 3 (Aeneas): a loop pushing borrowed slices into a `Vec` stops with an internal error (hunks S1, S2)

**Effect here.** The rewrite of TR12 `split_unquoted` (hunk S1) and TR13 `accepted_media_types`
(hunk S2) cuts the pieces `&value[start..end]` of its byte ranges in the `prim` functions `slices`
and `essence_slices`, opaque in the translation, rather than in a `while` loop of the translated
code: such a loop, pushing a borrowed `&'a str` into a `Vec<&'a str>`, stops Aeneas with "Internal
error, please file an issue. Found an already registered mapping" and its body is not translated
("Measurement (2026-12-10)" above: the S2 variant in the crate, `abs@50 -> borrow@2`; the
standalone crate below, `abs@37 -> borrow@2`, exit 1; the same two pushes without a loop translate,
exit 0). The reproducer is `patch=none`: `slices` and `essence_slices` are new functions, not a
hunk that reverts to an upstream expression, and S1 and S2 also stay for the `Pattern` trait (B2)
and the iterator adapters.

<!-- repro: id=transport-3 patch=none crate=repro edition=2024
     note="loop pushing borrowed slices into a Vec: the measured reason for prim::slices and prim::essence_slices (patch 23 hunks S1, S2)"
     expect='already registered mapping' -->
**Reproducer** (whole-crate translation):

```rust
pub fn pieces<'a>(value: &'a str, ranges: &[(usize, usize)]) -> Vec<&'a str> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < ranges.len() {
        let (start, end) = ranges[i];
        out.push(&value[start..end]);
        i += 1;
    }
    out
}
```
