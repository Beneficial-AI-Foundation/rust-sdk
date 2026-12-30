# Translation blockers of the enterprise-managed authorization checks (EM01–EM04)

Status: **worked around** by translation patch 28 (`formal/trusted/patches/28-enterprise.patch`;
human decisions EMD1–EMD4 of 2026-12-21: EMD1 the scope EM01–EM04, EMD2 the cargo feature
`auth-enterprise-managed` in the translated feature set, EMD3 the hunks E1 and S1 with the module
`prim` and EMD4 the trust base, all accepted for translation review; EMD5 of 2026-12-22 the form
`!url.scheme().eq("https")` of E1's scheme test, with no `allow` attribute; signed off on
2026-12-22, EMD12).
**No upstream issue filed** as of 2026-12-21; the drafts below are not filed. Measured 2026-12-21
with Aeneas `nightly-2026.12.08-0a8562f`, Charon 0.1.338, Rust `nightly-2026-11-25`, Lean
`v4.36.0`. The crate measurement translates the copy of upstream `7caec76` with patches 01–27 and
patch 28 without one hunk (or one part of a hunk), with the translated features (FEATURES of
`scripts/aeneas-translate.sh`, with `auth-enterprise-managed`), the other options of that script
and the start point of the one target (`validate_endpoint` or `parse_scope`) as the only
`start_from` entry. Each standalone reproducer is a one-file crate (`[package] name = "repro"`,
`edition = "2024"`, no dependency unless its marker names one, an empty `[workspace]`), translated
as `scripts/aeneas-issues.sh` runs it (with the `--opaque` options its marker names, standing for
the Charon settings of the crate); each was run on 2026-12-21 with the result stated. Line numbers
of `transport/auth/enterprise.rs` below are those of upstream `7caec76` (blob `a212e6a`), which
patches 01–27 leave unchanged; patch 02's tests of this cycle lie after line 818.

Measurement (2026-12-21), per hunk of patch 28 (the details are in the patch header, "Why each
hunk is needed"):

- EM02 `is_scope_token` and EM04 `Resource::is_exact` translate from the unmodified source (Charon
  and Aeneas exit 0, no `sorry`); no hunk.
- E1, the nested patterns: with the unmodified `validate_endpoint` (also with only the `.eq` part of
  E1 applied; re-measured for the EMD5 form on 2026-12-22), Aeneas reports "Internal error, please file an issue" at lines 564:19–567:48 (the
  arms `Some(Host::Domain(host))`, `Some(Host::Ipv4(ip))`, `Some(Host::Ipv6(ip))` of the `match` on
  `url.host()`; compiler source `interp/Interp.ml` line 686), the body is generated as `sorry` and
  Aeneas exits 1: Issue 1.
- E1, `!=`: with the nested `match` but `url.scheme() != "https"` kept, Charon and Aeneas exit 0
  and `validate_endpoint` translates, but every `PartialEq` instance record of the full translation
  gains the field `ne` (20 fields; 16 records change from `def` to `impl_def`, among them those of
  `NumberOrString`, `ProtocolVersion`, `String`, `str` and `Url`, which ORIGINAL targets use, and
  `transport.auth.metadata_resolver.AddressClass`; the same counts against the EMD5 form, whose
  full translation has no `ne` field, 2026-12-22, recounted after translation review round 1).
  Not an Aeneas issue: the reason of patch 06 hunk H9 (AD3), patch 16 hunk S2 and patch 27 hunk G
  (the `ne` fields of instances that the unmodified source translates without them); no reproducer.
- S1, `scope.split(' ')` (lines 733 and 734, both uses): "Unimplemented" at
  `core/src/str/pattern.rs` lines 103:0–103:31 (the `Pattern` trait), fatal `CFailure`, Aeneas
  exit 2, whichever of the two uses stays inline. The known `Pattern` gap (B2), worked around by
  the `prim` wrappers of patches 04, 06, 07, 22 and 23; no new reproducer.
- S1, `scopes.iter().all(|s| is_scope_token(s))` (line 734): with the two `split` expressions in
  `prim` and the `all` inline, Aeneas reports "Internal error, please file an issue" at line 734
  (the whole condition; `interp/Interp.ml` line 686) and the warning "could not find the
  information for item 'all'" (the library gap `subscriptions-2`); the body of `parse_scope` is
  generated as `sorry` and Aeneas exits 1: Issue 2. Two other forms were measured and not adopted:
  an explicit `while let Some(s) = iter.next()` loop over `scopes.iter()` gives "Nested borrows are
  not supported yet" (the items are `&&str`; Aeneas exit 1): Issue 3; `scopes.iter().copied()
  .all(is_scope_token)` gives "Unimplemented: found an occurrence of a lifetime constraint
  relating .." on the `FnMut` and `FnOnce` instances of the function item `is_scope_token`, then
  "Internal error" and a fatal exception (Aeneas exit 2): the function-item limitation of
  `subscriptions-5` and `http-checks-12`; no new reproducer.

## Issue 1 (Aeneas): nested patterns of a borrowed enum inside `Option` (hunk E1)

**Effect here.** `validate_endpoint` matches `url.host()`, an `Option<Host<&str>>`, with the arms
`Some(Host::Domain(host))`, `Some(Host::Ipv4(ip))`, `Some(Host::Ipv6(ip))` and `None`, and uses
`url` again afterwards (`url.scheme()`, `url.username()`, ..). Aeneas reports "Internal error,
please file an issue" for the span of the three `Some` arms and does not translate the body.
Worked around by hunk E1: `Some(host) => match host { Host::Domain(host) => .., Host::Ipv4(ip) =>
.., Host::Ipv6(ip) => .. }` with the same arm bodies, which translates in this function. Patch 06
hunk H4 met a related form (a `match` on a host gives "Unexpected error").

<!-- repro: id=enterprise-1 patch=28 hunk=E1 crate=repro edition=2024 deps=url=2.5.9
     charon="--opaque url::Url"
     expect="Internal error, please file an issue" -->
**Reproducer** (whole-crate translation, `url::Url` opaque as in the crate's Charon settings):

```rust
use url::{Host, Url};

pub enum Error {
    InvalidRequest(&'static str),
}

pub fn validate_endpoint(value: &str) -> Result<(), Error> {
    let url = Url::parse(value).map_err(|_| Error::InvalidRequest("invalid endpoint URL"))?;
    let loopback = match url.host() {
        Some(Host::Domain(host)) => host.eq_ignore_ascii_case("localhost"),
        Some(Host::Ipv4(ip)) => ip.is_loopback(),
        Some(Host::Ipv6(ip)) => ip.is_loopback(),
        None => false,
    };
    if (url.scheme() != "https" && !(url.scheme() == "http" && loopback))
        || !url.username().is_empty()
        || url.password().is_some()
        || url.fragment().is_some()
    {
        return Err(Error::InvalidRequest("refused"));
    }
    Ok(())
}
```

Result: Charon exit 0, Aeneas exit 1: "Internal error, please file an issue" (`src/lib.rs` lines
9:19–12:48, compiler source `interp/Interp.ml` line 686); the body of `validate_endpoint` is not
translated. With the arms of hunk E1 (`Some(host) => match host { .. }`) Charon and Aeneas exit 0
(2026-12-21, run by hand with the same bundle and options). The same function without the later
uses of `url` (returning `Ok(loopback)`) translates in the flat form. A function with the same
`match` that returns `Ok(loopback && url.scheme() == "http")` gives the same internal error with
the flat arms and translates with the nested ones (Charon and Aeneas exit 0, no `sorry`; measured
by hand with the same crate, dependency and `--opaque url::Url` on 2026-12-22, after translation
review round 1, finding T1-6, where a recorded claim that the nested form fails there too did not
reproduce and was dropped).

**Draft upstream text.** "Translating a function that matches an `Option<Host<&str>>` returned by
a method of a local `url: Url` with nested patterns `Some(Host::Domain(host))`,
`Some(Host::Ipv4(ip))`, `Some(Host::Ipv6(ip))`, `None`, and then calls further `&self` methods of
`url`, makes Aeneas report 'Internal error, please file an issue' (`interp/Interp.ml` line 686)
for the span of the nested arms instead of translating the body. Matching `Some(host)` first and
then `host` in an inner `match` translates."

**Retire when:** `enterprise-1` is FIXED and a re-translation of `rmcp` without hunk E1 (keeping
its `!a.eq(b)` part, or with `!=` once the `ne` fields are accepted) builds and passes the linkage
check.

## Issue 2 (Aeneas): `HashSet::iter().all` with a closure in a condition (hunk S1)

**Effect here.** `parse_scope` evaluates `scopes.iter().all(|s| is_scope_token(s)) &&
scopes.len() == scope.split(' ').count()` and passes the result to `then_some(scopes)`. With the
two `split` expressions moved out (they meet the `Pattern` gap first), Aeneas reports "Internal
error, please file an issue" for the whole condition and does not translate the body; it also
warns that the Lean library's `Iterator` structure has no field `all` (`subscriptions-2`,
[`aeneas-subscriptions.md`](aeneas-subscriptions.md), Issue 2), so even without the internal error
the output would not build. Worked around by hunk S1: the expression moves unchanged into
`prim::all_scope_tokens(&scopes)` of the opaque module `prim`, with an exact model.

<!-- repro: id=enterprise-2 patch=28 hunk=S1 crate=repro edition=2024
     charon="--opaque crate::prim"
     expect="Internal error, please file an issue"
     expect="could not find the information for item 'all'" -->
**Reproducer** (whole-crate translation, `prim` opaque as in the crate's Charon settings):

```rust
use std::collections::HashSet;

pub fn parse_scope(scope: &str) -> Option<HashSet<&str>> {
    let scopes: HashSet<_> = prim::split_space_set(scope);
    (scopes.iter().all(|s| is_scope_token(s)) && scopes.len() == prim::split_space_count(scope))
        .then_some(scopes)
}

fn is_scope_token(scope: &str) -> bool {
    !scope.is_empty()
}

mod prim {
    use std::collections::HashSet;

    pub(super) fn split_space_set(scope: &str) -> HashSet<&str> {
        scope.split(' ').collect()
    }

    pub(super) fn split_space_count(scope: &str) -> usize {
        scope.split(' ').count()
    }
}
```

Result: Charon exit 0, Aeneas exit 1: "Internal error, please file an issue" (`src/lib.rs` lines
5:4–5:96, compiler source `interp/Interp.ml` line 686) and the warning "could not find the
information for item 'all'"; the body of `parse_scope` is not translated. With the `all` moved
into `prim` (`prim::all_scope_tokens(&scopes)`, the form of hunk S1) Charon and Aeneas exit 0
(2026-12-21, run by hand). `pub fn all_tokens(scopes: &HashSet<&str>) -> bool {
scopes.iter().all(|s| is_token(s)) }` alone translates (exit 0) with the warning on `all` only.

**Draft upstream text.** "Translating `(set.iter().all(|s| f(s)) && set.len() == n).then_some(set)`
for a `set: HashSet<&str>` makes Aeneas report 'Internal error, please file an issue'
(`interp/Interp.ml` line 686) for the whole expression instead of translating it; the same `all`
call as the whole body of a function translates."

**Retire when:** `enterprise-2` is FIXED, `subscriptions-2` is FIXED (a field `all` in the
library's `Iterator`, with a model of `hash_set::Iter`), and the `Pattern` gap (B2) is closed for
the two `split` expressions, which keep their `prim` functions until then.

## Issue 3 (Aeneas): a `while let` loop over `HashSet<&str>::iter()` (alternative form of S1)

**Effect here.** The form without a closure, `let mut iter = scopes.iter(); while let Some(s) =
iter.next() { if !is_scope_token(s) { .. } }`, gives "Nested borrows are not supported yet": the
items of the iterator are `&&str`. Not adopted; hunk S1 keeps the original expression in `prim`.

<!-- repro: id=enterprise-3 patch=none hunk=none crate=repro edition=2024
     note="alternative form of hunk S1, not adopted; S1 depends on enterprise-2"
     expect="Nested borrows are not supported yet" -->
**Reproducer** (whole-crate translation):

```rust
use std::collections::HashSet;

fn is_token(s: &str) -> bool {
    !s.is_empty()
}

pub fn all_tokens(scopes: &HashSet<&str>) -> bool {
    let mut iter = scopes.iter();
    while let Some(s) = iter.next() {
        if !is_token(s) {
            return false;
        }
    }
    true
}
```

Result: Charon exit 0, Aeneas exit 1: "Nested borrows are not supported yet" (`src/lib.rs` lines
9:4–15:1); the body is not translated (2026-12-21, run by hand).

**Retire when:** not a hunk; recorded so that the next upgrade can re-check the alternative.

## Last run

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `enterprise-1`, `enterprise-2` and `enterprise-3` STILL
PRESENT, the same verdict, with the same Charon and Aeneas exit codes, as in a run with
`nightly-2026.12.08-0a8562f` the same day. Per hunk: no retirement candidate.

Before 2026-12-29: `scripts/aeneas-issues.sh enterprise-1 enterprise-2 enterprise-3` (2026-12-21,
pinned bundle `nightly-2026.12.08-0a8562f`, exit 0): all three STILL PRESENT (Charon exit 0, Aeneas
exit 1 each); per hunk: keep patch 28 E1 (`enterprise-1`) and S1 (`enterprise-2`); no retirement
candidate. The `!=` part of E1 has no reproducer (the linkage check, not an error), nor the `split`
part of S1 (the known `Pattern` gap B2).
