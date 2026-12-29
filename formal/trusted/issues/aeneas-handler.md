# Translation blockers of `handler/server` and `negotiate_protocol_version` (HS01–HS15)

Status: **worked around** by translation patch 22 (`formal/trusted/patches/22-handler.patch`, human
decisions HSD1, HSD2 of 2026-12-07, scope B). **No upstream issue filed** as of 2026-12-07; the
drafts below are not filed. Measured 2026-12-07 with Aeneas `nightly-2026.11.28-b434e6e` (the pin
until 2026-12-11), Charon 0.1.329, Rust `nightly-2026-11-25`, Lean `v4.36.0`. The crate measurement
translates the copy of upstream `7caec76` with patches 01–21 and patch 22 with one hunk (or one part
of hunk V1) reverted at a time, with the 15 start points HS01–HS15 and the options of
`scripts/aeneas-translate.sh`. The standalone reproducers are one-file crates (`[package] name =
"repro"`, `edition = "2024"`, no dependency, an empty `[workspace]`), translated as
`scripts/aeneas-issues.sh` runs them; each was run on 2026-12-07 with the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `handler-1` and `handler-2` STILL PRESENT, the same verdict,
with the same Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f` the same
day. The workaround is still needed. The hunks of the patch that no reproducer names were
re-measured on 2026-12-29 with this toolchain by re-translating without each (record only, human
decision of 2026-12-29): J1, R1, S1 and V1 still needed, with the errors of 2026-12-12 (for S1 and
V1 the same `tracing` groups, now in tracing 0.1.45, with more follow-on "Internal error" lines);
without S3, Charon and Aeneas exit 0 but the script stops on the same two targets without a
definition (the two helpers it adds, which carry proofs), so S3 is kept; the build of that output
copied by hand, not run on 2026-12-12, fails (10 errors); no retirement candidate
(`../evidence/README.md`, "Hunk-deletion trials of 2026-12-29 (step 8, Aeneas
nightly-2026.12.24-e70d34e)").

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `handler-1`, `handler-2` STILL PRESENT, the same verdict as
with `nightly-2026.11.28-b434e6e`. The workaround is still needed. The hunks of the patch that no
reproducer names were re-measured on 2026-12-12 with the same toolchain by re-translating without
each (human decision AU7; record only, human decision AU10): S1, V1, J1 and R1 still needed (Aeneas
exit 2: mixed recursive groups on the `tracing` callsite statics for S1 and V1, V1 also the
`Pattern` trait; the fatal "Can't get the list of fields of this adt" on `serde_json::value::Value`
for J1; the `Pattern` trait for R1); without S3, Charon and Aeneas exit 0 but the script stops on
two targets without a definition (`newest_index_with_initialize`, `is_newer_with_initialize`), and
the template gains `Iterator::filter`, `max_by`, `Filter::next`, `Option<&T>::cloned` and the type
`Filter`; no retirement candidate (`../evidence/README.md`, "Hunk-deletion trials of 2026-12-12
(AU7)").

Measurement (2026-12-07), per hunk of patch 22 reverted alone (the details and the reasons each
form has no exact model are in the patch header, "Why each hunk is needed"):

- R1 (`str::starts_with` with a `&str` pattern inline): "Unimplemented" at
  `core/src/str/pattern.rs` lines 103:0-103:31 (the `Pattern` trait), fatal `CFailure`, exit 2.
  The known `Pattern` gap (B2), worked around by the prim wrappers of patches 04, 06 and 07; no
  new reproducer.
- V1, the `char` patterns inline: "Unimplemented" at `core/src/str/mod.rs` lines 1465:4-1467:53
  (`str::ends_with`) and at `pattern.rs` lines 103:0-103:31, exit 2 (B2 again). The `HashSet`
  code inline: exit 0, but 17 externals with no exact model (`format!`, `Display`, `Join`, the
  `HashSet` API and its random iteration order). The `format!` inline: `alloc::fmt::format` and
  `core::hint::must_use` (library gap: `core::fmt::Arguments` is `Unit`). `to_string`: the
  blanket `ToString` (library gap, as patch 12). The `tracing` events inline: as S1.
- J1 (the `json!` inline): "Can't get the list of fields of this adt" for the opaque
  `serde_json::value::Value`, exit 2 (as `meta-4` of [`aeneas-meta.md`](aeneas-meta.md)).
- S1 (the two `tracing` events inline): "Detected groups of mixed mutually recursive definitions"
  (the callsite statics `negotiate_protocol_version::__CALLSITE` of tracing-0.1.44 `src/macros.rs`
  lines 885:8-896:10, grouped with the function), then "Can't get the list of fields of this adt"
  for `tracing_core::callsite::Identifier`, exit 2. Not reduced (the reproducer needs the `tracing`
  crate with its callsite registration); the events live in an opaque module instead. Measured with
  tracing 0.1.44, the pin then; in 0.1.45, the pin since 2026-12-15 (TP1), the same static
  (unchanged text) of the same event arm is at lines 871:8-882:10. Re-measured by review on
  2026-12-15 with 0.1.45 (Aeneas nightly-2026.12.08-0a8562f, Charon 0.1.338): the same error on this
  static at 871:8-882:10, for S1 (exit 2, then "Can't get the list of fields of this adt" for
  `tracing_core::callsite::Identifier`) and for the V1 events (`../evidence/README.md`,
  "`tracing 0.1.45`").
- S2: Issue 1 below.
- S3 (the iterator chain): exit 0, but four externals with no model (`Iterator::filter`,
  `Iterator::max_by`, `Filter::next`, `Option<&T>::cloned`; the generated iterator instances are
  Issue 2 of [`aeneas-subscriptions.md`](aeneas-subscriptions.md)); the `while` form is Issue 2
  below. The early-return recursion of patch 22 translates (with `partial_fixpoint`).

## Issue 1 (Aeneas): an `if` expression that moves a `Cow<'static, str>` value or calls a function on a borrowed slice (hunk S2)

**Effect here.** HS04 `negotiate_protocol_version` (`service/server.rs` lines 478–509 at
`7caec76`) computes `let fallback = if preferred_fallback.has_initialize() {
Some(preferred_fallback) } else { newest_version_with_initialize(server_supported) };` where
`ProtocolVersion` wraps a `Cow<'static, str>`. Aeneas reports "Found a case of unsupported nested
borrows" at the `if` and does not translate the body of the function. The same family as Issue 3
of [`aeneas-elicitation-schema.md`](aeneas-elicitation-schema.md) (`elicit-3`, loops over values
holding a `Cow<'static, str>`). Worked around by hunk S2: the `if` with early returns in the
function `fallback_version` of its own.

<!-- repro: id=handler-1 patch=22 hunk=S2 crate=repro edition=2024
     expect="Found a case of unsupported nested borrows" -->
**Reproducer** (whole-crate translation):

```rust
use std::borrow::Cow;

#[derive(Clone, PartialEq)]
pub struct Version(Cow<'static, str>);

impl Version {
    pub fn has_handshake(&self) -> bool {
        self.0.len() < 11
    }
}

fn newest(versions: &[Version]) -> Option<Version> {
    if versions.is_empty() { None } else { Some(versions[0].clone()) }
}

pub fn negotiate(
    requested: &Version,
    preferred: Version,
    supported: &[Version],
) -> Result<Version, String> {
    if requested.has_handshake() && supported.contains(requested) {
        return Ok(requested.clone());
    }
    let fallback = if preferred.has_handshake() { Some(preferred) } else { newest(supported) };
    let Some(negotiated) = fallback else {
        return Err(String::new());
    };
    Ok(negotiated)
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh handler-1`: STILL PRESENT):
"Found a case of unsupported nested borrows" at `src/lib.rs` lines 24:19-24:94 (the `if`), and
the body of `negotiate` is not translated. A smaller form (only the `if` in a function returning
`Option<Version>`, without the `let .. else` and the borrowed `requested`) translates.

**Retire when:** this reproducer is FIXED; then hunk S2 can go back to the upstream `if`.

## Issue 2 (Aeneas): a `while` loop that assigns `Some(index)` in an `if` over a slice of `Cow<'static, str>` values (form not adopted for hunk S3)

**Effect here.** The natural loop form of S3 (`while index < versions.len() { if
is_newer_with_initialize(versions, index, best) { best = Some(index); } index += 1; }`) gives
"Not implemented" at the `if` and the body is not translated (exit 1), so hunk S3 uses an
early-return recursion instead, which Aeneas emits with `partial_fixpoint` (the first in the
translation; it needs the GROW_OK entries `Lean.Elab.PartialFixpoint.eqnInfoExt` and `recExt` of
`scripts/linkage/compare_env.py`) and which takes one stack frame per element in a debug build
(patch 22 header, S3). The same as the `while` form of `elicit-3`.

<!-- repro: id=handler-2 patch=none crate=repro edition=2024
     note="the while-loop form of S3, not adopted; S3 is a recursion because of it and of the iterator chain"
     expect="Not implemented" -->
**Reproducer** (whole-crate translation):

```rust
use std::borrow::Cow;

#[derive(Clone, PartialEq)]
pub struct Version(Cow<'static, str>);

impl Version {
    pub fn has_handshake(&self) -> bool {
        self.0.len() < 11
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

fn newer(versions: &[Version], index: usize, best: Option<usize>) -> bool {
    if !versions[index].has_handshake() {
        return false;
    }
    match best {
        Some(best) => versions[best].as_str() <= versions[index].as_str(),
        None => true,
    }
}

pub fn newest_index(versions: &[Version], index: usize, best: Option<usize>) -> Option<usize> {
    let mut index = index;
    let mut best = best;
    while index < versions.len() {
        if newer(versions, index, best) {
            best = Some(index);
        }
        index += 1;
    }
    best
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh handler-2`: STILL PRESENT): "Not
implemented" at `src/lib.rs` lines 29:8-31:9 (the `if`), and the body of `newest_index` is not
translated. With `u32` elements instead of `Version` the loop translates.

**When fixed:** hunk S3 could use the loop (constant stack) instead of the recursion; the
iterator chain itself still needs the models of the four externals above.

## Draft upstream issues (AeneasVerif/aeneas; not filed)

1. "Unsupported nested borrows for an `if` expression moving a `Cow<'static, str>` newtype"
   (reproducer `handler-1`).
2. "`Not implemented` for a `while` loop assigning in an `if` over a slice of `Cow<'static,
   str>` newtypes" (reproducer `handler-2`; related to `elicit-3`).
