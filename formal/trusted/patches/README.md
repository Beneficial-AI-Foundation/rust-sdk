# Translation patches

The patches in this directory make small, behaviour-preserving edits to a copy of the crate so
that Charon and Aeneas can translate it. `scripts/apply-patches.sh` applies them in file-name
order with `patch -p1 -F 0` to the copy in `.llbc/work/` only; the SDK `*.rs` files of the
repository stay byte-identical to upstream `7caec76`. A patch changes the code that is verified,
so it is part of the trusted base ([`../../docs/TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md),
"Patches"). This file is the patch lifecycle:

1. [Rules](#rules): when a patch is allowed and what it must contain.
2. [Registry](#registry): every patch, what it works around and when it can go.
3. [Adding a patch at the end of a verification
   cycle](#adding-a-patch-at-the-end-of-a-verification-cycle).
4. [On an Aeneas/Charon upgrade](#on-an-aeneascharon-upgrade): re-translate, then retire what
   the new release fixes.

## Rules

Aeneas can't translate every Rust construct (for example, iterator adaptors like `fold` when only
`Iterator::next` is modelled). Rather than give up on the item, we make a small,
behaviour-preserving edit to the Rust source so that it translates. Each workaround is one patch
file in `formal/trusted/patches/`, kept **local to this repo** (never fetched from elsewhere). The
patches are applied only to the copy of the crate in `.llbc/work/` at translation time; the real
source is never patched, so merging new upstream code stays easy. The current patches and the
targets that depend on them are listed in the [Registry](#registry) below, in
[`../../docs/TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md) ("Patches") and in the summary of
[`../../specs/README.md`](../../specs/README.md) ("What you must trust").

Each patch starts with a header:

```
Translation patch: <EdwardsPoint as Sum<T>>::sum

Change: `iter.fold(..)` becomes a `for item in iter` loop.
Why: Aeneas only models `Iterator::next` (aeneas#1057).
Behaviour: identical for iterators whose `fold` agrees with `next` (all std/lawful iterators).

diff --git a/src/... b/src/...
...
```

A patch changes the code that is verified, so it is part of the trusted base:

- Keep each patch minimal, with one concern per file.
- The header states the change, why it is needed (link the upstream Aeneas/Charon issue if there is
  one), and why the behaviour is unchanged.
- Each patch is reviewed like an external model: by at least two independent agents for behaviour
  preservation, then by a human (see [Review and
  sign-off](../../CONTRIBUTING.md#review-and-sign-off)).
- CI runs the crate's own test suite on the patched copy (`patched-tests.yml`), so a patch that
  changes behaviour the tests cover is caught automatically.
- Every target whose translation depends on a patch has linkage `patch-NN` (for patch 01,
  `patch-01`). Exception (human decision H3): the test-only patch `02-phase2-tests.patch` holds only
  `#[cfg(test)]` code, is not needed for any item to translate, cannot change the translation, and
  affects no target's linkage.
- Phase 2 targets need no patch; their `ORIGINAL` linkage holds only while
  `scripts/check-original-linkage.sh` passes (plan Section 19).
- When an Aeneas upgrade fixes the underlying limitation, delete the patch.

To write a patch:

1. Run `scripts/apply-patches.sh` (or the translate script), so that `.llbc/work/` holds the patched
   copy of the crate.
2. Make the edit in `.llbc/work/`.
3. Save it with `git diff` into `formal/trusted/patches/NN-short-name.patch`, numbered so the order
   they apply in is clear, and add the header.
4. Re-run the translate script and check that the item now translates.

After an upstream merge a patch may stop applying. Then the script stops, and the patch has to be
regenerated against the new code and reviewed again.

**Rules that the patches so far have settled** (each recorded in a patch header and a decision of
[`../../docs/DECISIONS.md`](../../docs/DECISIONS.md)):

- **One patch per Rust file or target set**, numbered in the order it applies, and only for
  what the targets of one verification cycle need (01 request state, 03 `request_state.rs`,
  04 `skill.rs`, 05 the resolver, 06 `auth.rs`, 07 `mcp_headers.rs`, 08 `elicitation_schema.rs`,
  09 `meta.rs`, 10 `task.rs`). Boundary tests never go into the patch that rewrites the code:
  they go into the test-only `02-phase2-tests.patch` (human decision H3; AD5, GD3, XD8, YD6, QD2).
- **Header fields.** The first line `Translation patch: <what>` with the targets and the human
  decisions that adopted it; `Applies to:` (the upstream commit, the patches before it, the
  files with their blob ids before and after, and how it was generated, formatted with rustfmt of
  the pinned nightly and the repository `rustfmt.toml`); the toolchain it was measured with; `Not
  part of this patch` (the Charon settings, the target lists of the scripts, the translation pin
  and the external models it needs); `Change:` hunk by hunk; `Why each hunk is needed` (the exact
  Charon, Aeneas or Lean error without the hunk, and whether an upstream issue or a draft in
  [`../issues/`](../issues/) exists); `Why the behaviour is unchanged`; and, where clippy or
  rustc report something, `Warnings`.
- **No fuzz.** `patch -p1 -F 0`: a patch applies at its recorded lines or the translate script
  stops. After an upstream merge, or when patch 02 adds tests to a file a later patch touches,
  regenerate the hunks or the `index` lines and re-review.
- **Behaviour-preserving.** Every computed value the same and in the same order; a difference
  that cannot be avoided (an extra allocation, a capacity, a patch-induced premise such as
  `NfkcFits` of patch 04) is stated in the header and in the statements that depend on it.
- **Original expressions behind an opaque `prim` module.** What Aeneas cannot translate (the
  `str` pattern API, `format!`, serde, Base64 engines, SHA-256, NFKC, error literals with `"`) is
  moved, as the original expression, into a private module `prim` of the patched file. Each such
  module gets a Charon `opaque` entry in `crates/rmcp/Cargo.toml` (with its reason), an entry in
  the opaque list that `scripts/check-original-linkage.sh` drops for the unmodified source, and
  an exact model (or `ok` of an `opaque` constant) in `../Rmcp/FunsExternal.lean`.
- **Linkage.** Every target whose translation depends on the patch has linkage `patch-NN`; a
  target no hunk touches stays `ORIGINAL` only while `scripts/check-original-linkage.sh` passes
  (decisions XD2, XD5–XD7, YD2). The script lists the patch's start points (`patchNN` set) and
  `scripts/aeneas-translate.sh` its Lean targets (`PATCHNN_TARGETS`), so that a target that
  translates from the unmodified source fails the check.
- **Clippy.** A patch keeps the patched copy free of new clippy warnings. When the only
  translatable form trips a lint, the patch adds a narrow `#[allow(clippy::…)]` with a comment,
  as a recorded lead or human decision: `nonminimal_bool` for `!(a == b)` (AD3),
  `enum_variant_names` on `IssuerError` (AD6), `redundant_closure` where a function item breaks
  Aeneas (QD2 in patch 10, AU4 in patch 05).

### Generated files are never edited

**Never edit** anything under `formal/translation/` by hand (`Rmcp/Types.lean`, `Rmcp/Funs.lean`,
`translation.json`). There are no exceptions: the translation CI regenerates them and fails on any
difference. To change them, change one of:

- the Rust source (its own PR; see below),
- a translation patch in `formal/trusted/patches/`,
- the Charon settings in `crates/rmcp/Cargo.toml`,

and re-run `scripts/aeneas-translate.sh`. Commit the regenerated output together with the change
that produced it. A source change changes the translation; the translation CI forces the
regenerated files into the same PR, and the Lean build re-checks every proof against them.

Aeneas regenerates `Funs.lean` and `Types.lean` on every run. It also emits
`*External_Template.lean` files (next to `Funs.lean`, git-ignored) listing the signatures of
anything it needs from outside (std functions it doesn't model, opaque items).
`formal/trusted/Rmcp/TypesExternal.lean` and `FunsExternal.lean` are started once from these
templates and then maintained by hand; Aeneas never writes there. The templates contain
`set_option linter.dupNamespace false`, `linter.hashCommand false` and
`linter.unusedVariables false`, which `scripts/lean-guard.sh sources` rejects in `trusted/`; remove
these lines when starting the externals from the templates. For how the template files,
`-split-files` and the `rust_fun`/`rust_type` attributes work, see the Aeneas docs:
[Adding models of Rust definitions to the Lean backend](https://github.com/AeneasVerif/aeneas#adding-models-of-rust-definitions-to-the-lean-backend).

### Rust source changes

Never modify an SDK `*.rs` file in a verification PR; Rust changes needed for verification go into
translation patches. In particular:

- **Never change** production code in `crates/rmcp/src/model/request_state.rs` or
  `crates/rmcp/src/model/request_state_wire.rs` as part of a verification PR. The only exceptions
  are the reviewed `request_state_wire` refactor of plan Section 9 as its own PR (plan step S04a;
  it is carried instead by translation patch 01), and new Rust tests inside either file's private
  `mod tests` (plan step S16).
- **Phase 2** (plan Part II) changes **no** SDK `*.rs` file at all, tests included: its targets are
  verified on the unmodified upstream source (plan Sections 13 and 19). Boundary tests come from the
  existing upstream tests; a case they do not cover may get tests only through the test-only
  translation patch `02-phase2-tests.patch` (`#[cfg(test)]` code only; human decision H3).
- For new public wire functions, prefer following the Aeneas-safe coding rules of plan Section 2.1
  in the source itself (free functions, byte slices, no nested borrows, no HMAC or `Engine` types in
  signatures, error enums instead of string literals, no Lean keyword identifiers, documentation,
  `#[non_exhaustive]` on enums and structs).

## Registry

`ORIGINAL` targets need no patch. Every patch below is tested, not proved, to preserve
behaviour (the crate's library tests and the boundary tests of patch 02 on the patched copy,
`patched-tests.yml`). *Works around* names the Aeneas/Charon problem of each hunk, with the
draft upstream issue where one is recorded in [`../issues/`](../issues/) (none is filed yet);
*Retire when* says what has to change upstream before the hunk can be deleted and its targets
become `ORIGINAL`.

| Patch | Rust files | Targets (linkage) | Kind | Works around | Tests in 02 | Retire when |
|---|---|---|---|---|---|---|
| [`01-request-state-wire.patch`](01-request-state-wire.patch) | `model.rs`, `model/request_state.rs`, `model/request_state_wire.rs` (new) | W01–W15, E01–E04, E07–E11, E09a, R01–R08 (`patch-01`; base of R09–R15) | refactor (rule D2) | nothing: the reviewed `request_state_wire` refactor did not land in the SDK source | none (its own byte-identity regression tests are in the patch) | the refactor lands upstream (D2): delete the patch, the targets become `ORIGINAL` |
| [`02-phase2-tests.patch`](02-phase2-tests.patch) | `#[cfg(test)]` code only | none (no linkage effect, H3) | test only | — | holds the 88 boundary tests | trim a patch's tests when that patch is retired; keep the Phase 2 ones |
| [`03-request-state-public.patch`](03-request-state-public.patch) | `model/request_state.rs` | R09–R15 (`patch-03`) | Aeneas workaround | hunk 1: "Unreachable" on a `match` of a field read through a shared reference; hunk 2: "Arrow types are not supported yet" for a variant constructor used as a function. No issue file (reproducers kept outside the repository) | 12 (R09–R12, R15) | Aeneas translates both forms: delete the hunk, re-translate, check the targets |
| [`04-skill-public.patch`](04-skill-public.patch) | `model/skill.rs` | K05–K07, K13–K16 (`patch-04`) | `prim` wrappers + Aeneas workarounds | H1 Charon GAT error on `Sha256::digest`; H2 early return in a loop; H3, H5–H7 the `Pattern` trait (generic associated type); H8 loan and borrow in one region; H4, H9 kept by decision to keep the models small. No issue file | none (upstream tests; differential review) | the `Pattern` trait and early returns in loops translate (H2, H3, H5–H8); the `prim` wrappers of SHA-256, NFKC and percent-encoding stay while those crates are modelled, not translated |
| [`05-metadata-resolver.patch`](05-metadata-resolver.patch) | `transport/auth/metadata_resolver.rs`, `transport/auth.rs` | N03–N07, N09–N11 and the helpers `with_base_url`, `proxy_host`, `allowed_addresses` (`patch-05`) | `prim` wrappers + refactor + Aeneas workarounds | H1–H3, H6 dynamic trait types (`Arc<dyn Resolve>`); H4, H5 `Iterator::chain` internal error, `Pattern`, a fn item as closure; H7 a local `url` shadowing the namespace in the Lean output; H8, H9 `Pattern`; the closure of AU4 (a fn item breaks Aeneas). No issue file | none (differential tests) | H7: Aeneas qualifies names shadowed by locals (`_root_.url…`); the others when `dyn` traits, `chain` and `Pattern` translate |
| [`06-auth-metadata.patch`](06-auth-metadata.patch) | `transport/auth.rs` | A04–A10 (`patch-06`; the `check_*` helpers, AD1) | `prim` wrappers + refactor + Aeneas workarounds | `Pattern` and constant `&[&str]` errors; H3 local `url` shadowing (as 05 H7); H6 `AuthError` has a `Box<dyn Error>` field (mirror enum `IssuerError`); `!(a == b)` to avoid regenerating `PartialEq` (AD3); H10 field access on the opaque `AuthorizationManager`. No issue file | 13 | `AuthError` and the `Pattern` API translate; H3 as 05 H7 |
| [`07-mcp-headers.patch`](07-mcp-headers.patch) | `transport/common/mcp_headers.rs` | G01–G04 (`patch-07`) | `prim` wrappers + Aeneas workarounds | `Pattern`, `format!`, the Base64 engine; M1 internal error on a `matches!` behind a reference; M2 unsupported `char` switch and unescaped char literals (`'\''`); M4 non-endable abstraction. No issue file | 5 | Aeneas escapes char literals (M2: "remove the workaround"); M1, M4 when those forms translate |
| [`08-elicitation-schema.patch`](08-elicitation-schema.patch) | `model/elicitation_schema.rs` | X29, X32, X33, X35–X38, X40, X74, X75 (`patch-08`; 65 others `ORIGINAL`) | `prim` wrappers + Aeneas workarounds | [`aeneas-elicitation-schema.md`](../issues/aeneas-elicitation-schema.md): E6, E7 Issue 2 (`keys().cloned().collect()`), Issues 3 and 5 (loop or closure over a `BTreeMap` with `Cow<'static, str>`; early return in a loop); E8 Issue 4 (`Zip`/`Map` instances); E3 Issue 6 (not reduced); E1, E2–E5 library gaps (`format!`, `to_string`) | 7 | the issues of the hunk are FIXED (`scripts/aeneas-issues.sh`) and the rmcp re-translation without the hunk builds; the library gaps need models of `format!`/`Display` |
| [`09-meta.patch`](09-meta.patch) | `model/meta.rs` | Y02–Y08, Y10–Y23, Y25–Y27 (`patch-09`; Y01, Y09, Y24 `ORIGINAL`) | `prim` wrappers + Aeneas workarounds | [`aeneas-meta.md`](../issues/aeneas-meta.md): M4 Issue 1 (Charon region of a higher-ranked `Deserialize`); M1 Issues 2, 3; M2, M5 Issue 4 (variant of an opaque enum); M6 Issue 5 (nested borrows); M3 Issue 6 (no standalone reproducer); the serde wrappers stay while serde is opaque | 10 | as for 08, hunk by hunk; the serde `prim` wrappers stay while `serde_json`/`serde_core` are opaque |
| [`10-task.patch`](10-task.patch) | `model/task.rs` | Q09 (`patch-10`; 15 others `ORIGINAL`) | `prim` wrapper + Aeneas workaround | [`aeneas-task.md`](../issues/aeneas-task.md): T1 Issue 1 (unescaped `"` in string literals); the closures and `#[allow(clippy::redundant_closure)]` Issue 2 (`FnOnce` name clash of function items) | 7 | Issue 1 FIXED: delete the patch, Q09 becomes `ORIGINAL` (Issue 2 then no longer matters) |

**Last check of the drafted issues:** `scripts/aeneas-issues.sh` with `nightly-2026.11.28-b434e6e`
(Charon `0.1.329`, Rust `nightly-2026-11-25`), 2026-11-30: all twelve standalone reproducers
STILL PRESENT (`elicit-1`–`elicit-5`, `meta-1`–`meta-5`, `task-1`, `task-2`); Issue 6 of
`aeneas-elicitation-schema.md` and Issue 6 of `aeneas-meta.md` have no standalone reproducer
(SKIPPED). No patch can be retired. Patches 03–07 have no issue file; their reproducers were kept
outside the repository, so an upgrade re-checks them by re-translating without the hunk.

## Adding a patch at the end of a verification cycle

Derived from what patches 08, 09 and 10 needed (decisions XD1–XD9, YD1–YD6, QD1–QD3). A patch is
the last resort after `exclude` and before `opaque`
([`../../docs/TOOLCHAIN.md`, "When translation
fails"](../../docs/TOOLCHAIN.md#when-translation-fails)). In order, in a scratch clone first and
then in the PR:

1. **Measure.** Translate the cycle's targets on the copy with all earlier patches
   (`scripts/apply-patches.sh`, Charon settings with the new `start_from` entries), one target
   at a time if needed, and record each Charon, Aeneas or `lake build Rmcp` error with its
   location. Reduce each to a one-file crate where possible.
2. **Draft the hunks** in `.llbc/work/`, one per error, the smallest change that translates;
   move untranslatable expressions unchanged into a private `prim` module; keep evaluation
   order and every returned value. Format with rustfmt of the pinned nightly.
3. **Write the header** with the fields under [Rules](#rules): targets and linkage, `Applies
   to` with the blob ids, toolchain, `Not part of this patch`, `Change`, `Why each hunk is
   needed`, `Why the behaviour is unchanged`, `Warnings`. Save it as `NN-short-name.patch`
   (`git diff`, then the header), next number.
4. **Record the problems.** Write `../issues/aeneas-<area>.md`: per issue the effect here, the
   reproducer crate, the result and a draft upstream text; mark each standalone reproducer with
   a `<!-- repro: … -->` line (fields in the header of `scripts/aeneas-issues.sh`) and run the
   script once.
5. **Wire the scripts and settings.** `crates/rmcp/Cargo.toml`: the new `start_from` entries
   (an impl method as `{impl Trait for Type}::method`, decision QD2) and the `opaque` entry of
   the `prim` module, each with its reason. `scripts/aeneas-translate.sh`: the Lean names in
   `TARGETS` and in a new `PATCHNN_TARGETS`, added to the two loops that use the lists.
   `scripts/check-original-linkage.sh`: the `patchNN` start-point set (and its use in `start`),
   the `prim` entry in the dropped opaque list, and, for a new opaque SDK type, `SDK_OPAQUE` and
   the template allowance (decision QD1).
6. **Translate** with `scripts/aeneas-translate.sh` (twice: byte-identical output), commit the
   regenerated `formal/translation/` with the patch, and update `../translation-pins.txt`
   (the sha256 of `Funs.lean`).
7. **Model the externals** in `../Rmcp/FunsExternal.lean`/`TypesExternal.lean` (a section per
   patch; exact models or `ok` of an `opaque` constant, no axiom), with their stated exceptions
   in [`../../docs/TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md), and the laws in
   `formal/proofs/Proofs/External/`.
8. **Boundary tests** for the rewritten paths go into `02-phase2-tests.patch` (`#[cfg(test)]`
   only), with the vectors that back the models; update the `index` lines of the later patches
   that touch the same file. Run the crate's library tests on the patched copy and clippy on the
   patched and the unpatched copy (`--check-deps`, then `cargo test --locked` and `cargo clippy`
   with the translated features): no new test failure, no new lint.
9. **Linkage and controls.** `scripts/check-original-linkage.sh <scratch-dir>` must pass, with
   every untouched target `ORIGINAL` and every `PATCHNN_TARGETS` entry refused from the
   unmodified source; run `scripts/linkage/controls.py`; if the patch widens a standard-library
   instance, the step 4/5 rules apply ([`../../docs/TOOLCHAIN.md`, "The linkage
   check"](../../docs/TOOLCHAIN.md#the-linkage-check)).
10. **Evidence.** A section `## <area> externals (translation patch NN, targets …)` in
    [`../evidence/README.md`](../evidence/README.md): each model, its Rust sources and the tests
    that back it.
11. **Registry and records.** Add the row to the [Registry](#registry); the patch entry of
    [`../../docs/TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md) ("Patches", "Charon settings",
    "External models"); the decisions of the cycle in
    [`../../docs/DECISIONS.md`](../../docs/DECISIONS.md); linkage in
    [`../../README.md`, "The contract"](../../README.md#the-contract) and the rows of
    [`../../specs/README.md`](../../specs/README.md).
12. **Review.** Two independent reviews with the checklist
    ([`../../docs/REVIEW_CHECKLIST.md`](../../docs/REVIEW_CHECKLIST.md), "Translation and
    linkage"), then the human sign-off of the patch, the models and the settings.

## On an Aeneas/Charon upgrade

Derived from the upgrades of 2026-11-24 (lead decisions N1–N11) and 2026-11-29 (human decisions
AU1–AU4; record in [`../evidence/README.md`](../evidence/README.md), "Citation re-check of the
Aeneas upgrade of 2026-11-29"). The upgrade is its own PR
([`../../docs/TOOLCHAIN.md`, "Pinned toolchain"](../../docs/TOOLCHAIN.md#pinned-toolchain)). In
order:

1. **Pick the tag.** Choose the Aeneas release and its commit. If the commit carries several
   release tags, pin the one `git describe --tags --exact-match` gives for it (annotated tags
   first; Lake downloads that tag's Lean-library archive), otherwise `scripts/lean-guard.sh
   aeneas-archive` fails on the digest (AU1).
2. **Pin and digest.** Set `rev` in `formal/lakefile.toml`; add the sha256 of every release
   asset used (bundles and `lean-build-aeneas` archives, `<tag>/<asset>`) to
   `../aeneas-bundle.sha256`; run `scripts/aeneas-install.sh`.
3. **Lean side.** `lake update aeneas` in `formal/`, and fetch the pinned tag into the package
   clone (`git -C .lake/packages/aeneas fetch --tags`), so that Lake resolves the archive of the
   pinned tag; update `MANIFEST_PACKAGES`, `AENEAS_COMMIT` and `LEAN_TOOLCHAIN` in
   `scripts/lean_guard.py` and the comments of `scripts/lean-guard.sh`.
4. **Rust side.** Update the default channel and `RUSTC_VV_PINNED` in
   `scripts/aeneas-translate.sh` to the bundle's `rust-toolchain`, and `RUST_NIGHTLY`/
   `RUSTUP_TOOLCHAIN` in the three workflows.
5. **Re-translate** with `scripts/aeneas-translate.sh` (twice, byte-identical). If a patch no
   longer applies or a target fails, fix the hunk (a new error is a new hunk with its reason).
6. **Classify the diff** of `formal/translation/`: `Source:` line numbers only; renames forced by
   the new standard library or by generated names (e.g. `alloc.sync.Arc` to `alloc.rcs.arc.Arc`,
   closure-instance names), which are meaning-preserving and re-signed as one batch (AU3); and
   body changes, each reviewed like a translation change. Update the models and proofs that
   name renamed constants.
7. **Retire workarounds.** Run `scripts/aeneas-issues.sh`. For each FIXED reproducer, delete the
   hunk named in its marker, re-translate, and confirm with
   `scripts/check-original-linkage.sh` that the affected targets now translate from the
   unmodified source (move them out of `PATCHNN_TARGETS` and the `patchNN` set, and drop the
   `prim` opaque entry and the models nothing uses any more); a patch with no hunk left is
   deleted and its targets become `ORIGINAL`. For patches 03–07 (no issue file), try deleting
   each workaround hunk once. Record the result line under the [Registry](#registry) and update
   the "Still present" paragraphs of the issue files.
8. **Build and audit.** `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal`; the
   `lean-guard.sh` checks `sources`, `build-log`, `axioms` (still 0 trusted and 0 native-code
   axioms) and `aeneas-archive`; check that no statement under `formal/specs/` and no
   `#print axioms` list changed, or record each change for re-sign-off.
9. **Re-check the citations.** Every `rust-src` citation of the models, and the modelled
   behaviour behind it, against the new toolchain's `rust-src` (method and result as in the
   evidence record of AU2); also the citations under `formal/proofs/` and `formal/specs/`.
10. **Linkage and tests.** `scripts/check-original-linkage.sh` and `scripts/linkage/controls.py`;
    `scripts/aeneas-translate.sh --check-deps`, the crate's library tests and the meta probe on
    the patched copy; clippy of the new nightly on the patched and the unpatched copy (add the
    `clippy` component if the bundle's toolchain lacks it); a new lint from a patch gets a
    narrow `allow` as a recorded decision (AU4).
11. **Pins, CI and records.** The translation pin (`../translation-pins.txt`); the toolchain
    tables of [`../../docs/TOOLCHAIN.md`](../../docs/TOOLCHAIN.md) and
    [`../../specs/README.md`](../../specs/README.md); the decisions in
    [`../../docs/DECISIONS.md`](../../docs/DECISIONS.md); the evidence record; the registry.
