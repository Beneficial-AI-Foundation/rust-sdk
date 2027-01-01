# Translation patches

The patches in this directory make small, behaviour-preserving edits to a copy of the crate so
that Charon and Aeneas can translate it. `scripts/apply-patches.sh` applies them in file-name
order with `patch -p1 -F 0` to the copy in `.llbc/work/` only; the SDK `*.rs` files of the
repository stay byte-identical to upstream `7caec76`. A patch changes the code that is verified,
so it is part of the trusted base ([`../../docs/TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md),
"Patches"). This file is the patch lifecycle and the canonical list of the patches:

1. [Rules](#rules): when a patch is allowed and what it must contain.
2. [Registry](#registry): every patch, what it works around and when it can go, and [what each
   patch changes](#what-each-patch-changes).
3. [Adding a patch](#adding-a-patch): [at
   translation](#at-translation-with-review-and-human-adoption) and [at cycle
   close](#at-cycle-close-records-registry-row-last-check-line).
4. [On an Aeneas/Charon upgrade](#on-an-aeneascharon-upgrade): re-translate, then retire what
   the new release fixes.

## Rules

Aeneas can't translate every Rust construct (for example, iterator adaptors like `fold` when only
`Iterator::next` is modelled). Rather than give up on the item, we make a small,
behaviour-preserving edit to the Rust source so that it translates. Each workaround is one patch
file in `formal/trusted/patches/`, kept **local to this repo** (never fetched from elsewhere). The
patches are applied only to the copy of the crate in `.llbc/work/` at translation time; the real
source is never patched, so merging new upstream code stays easy. The current patches and the
targets that depend on them are listed in the [Registry](#registry) below; short summaries are in
[`../../docs/TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md) ("Patches") and in
[`../../specs/README.md`](../../specs/README.md) ("What you must trust").

Each patch starts with a header in front of its `git diff` body. Abridged from
[`10-task.patch`](10-task.patch) (every field is described under "Header fields" below):

```
Translation patch: the three error messages of `impl TryFrom<DetailedTaskWire> for DetailedTask`
in crates/rmcp/src/model/task.rs, so that Q09 try_from translates and builds with exact external
models (human decision QD2, 2026-11-29: adopted as drafted, hunk T1 and the private opaque module
prim of three one-line functions; linkage patch-10 for Q09). The other fifteen targets translate
unmodified and are not touched (linkage ORIGINAL, certified by scripts/check-original-linkage.sh).

Applies to: the copy of upstream origin/main 7caec762799bece6fba38e4298b8ca7db8bac12c after
patches 01-09 (...). File: crates/rmcp/src/model/task.rs only (blob bbdd1c9 upstream; f62d169
after patches 01-09; e9b2d8a after this patch). Generated with git diff from the patch-01..09
copy, formatted with rustfmt of nightly-2026-09-17 and the repository rustfmt.toml.
Toolchain measured: Aeneas nightly-2026.11.24-fb44cb4, Charon 0.1.324, Rust nightly-2026-09-17.

Not part of this patch (they stay in the repository): the Charon settings in
crates/rmcp/Cargo.toml (...), TARGETS and PATCH10_TARGETS of scripts/aeneas-translate.sh, the
patch10 set (...) of scripts/check-original-linkage.sh, the translation pin, and the external
models of formal/trusted/Rmcp/FunsExternal.lean (...).

Change (non-test lines only; no test is added or changed):
 prim  New private module `prim` before `mod tests`, opaque in the translation and modelled in
       Lean, each function the original closure body: ...
 T1  Q09 try_from: the three `ok_or_else` closures call `prim::missing_input_requests()`, ...

Why the hunk is needed (measured 2026-11-29 in a scratch copy): the three literals contain `"`
(...); Aeneas prints a string literal into Lean without escaping `"` (...), and lake build Rmcp
fails with "unexpected identifier; expected ')', ',' or ':'" (...). No upstream Aeneas issue has
been filed; the reproducer and the draft issue text are recorded in
formal/trusted/issues/aeneas-task.md. (...)

Why the behaviour is unchanged: each closure returns the same String (...), evaluated at the same
point (only on `None`, inside `ok_or_else`, before `?` returns it). (...)

diff --git a/crates/rmcp/src/model/task.rs b/crates/rmcp/src/model/task.rs
...
```

A patch changes the code that is verified, so it is part of the trusted base:

- Keep each patch minimal, with one concern per file.
- The header states the change, why it is needed (link the upstream Aeneas/Charon issue if there is
  one, or the draft in [`../issues/`](../issues/)), and why the behaviour is unchanged.
- Each patch is reviewed like an external model: by at least two independent agents for behaviour
  preservation, then by a human (see [Review and
  sign-off](../../CONTRIBUTING.md#review-and-sign-off)).
- CI runs the crate's own test suite on the patched copy (`patched-tests.yml`), so a patch that
  changes behaviour the tests cover is caught automatically.
- When an Aeneas upgrade fixes the underlying limitation, the hunk is retired as described under
  [On an Aeneas/Charon upgrade](#on-an-aeneascharon-upgrade) (step 7); a patch with no hunk left
  is deleted.

To write a patch, follow [Adding a patch](#adding-a-patch) below.

**Rules that the patches so far have settled** (each recorded in a patch header and a decision of
[`../../docs/DECISIONS.md`](../../docs/DECISIONS.md)):

- **One patch per Rust file or target set**, numbered in the order it applies, and only for what the
  targets of one verification cycle need (01 request state, 03 `request_state.rs`, 04 `skill.rs`, 05
  the resolver, 06 `auth.rs`, 07 `mcp_headers.rs`, 08 `elicitation_schema.rs`, 09 `meta.rs`, 10
  `task.rs`, 11 `tool.rs`, 12 `content.rs`, 13 `prompt.rs`, 14 `capabilities.rs`, 15 the completion
  API of `model.rs`, 16 the subscription filter API of `model.rs`, 17 the initialization and
  discovery API of `model.rs`, 18 the sampling API of `model.rs`, 19 the tool-call API of
  `model.rs`, 20 the request/notification parameter builders of `model.rs`, 21 the second half of
  `model.rs`, 22 the synchronous `handler/server` code and `negotiate_protocol_version`, 23 the
  `transport/` helpers, 24 the `Router` results of `handler/server/router.rs`, 25 the `ToolRouter`
  registration and visibility API of `handler/server/router/tool.rs`, 26 the `PromptRouter`
  registration API of `handler/server/router/prompt.rs`, 27 the `Host` and `Origin` checks and the
  protocol-header checks of `transport/streamable_http_server/tower.rs`, 28 the four synchronous
  helper checks of `transport/auth/enterprise.rs` (EM01–EM04), 29 the synchronous helpers of
  `handler/server/skill_catalog.rs` (SC01–SC08)). Boundary tests never go
  into the patch that rewrites the code: they go into the test-only `02-phase2-tests.patch` (human
  decision H3; AD5, GD3, XD8, YD2, QD2, LD1, UD1, BD2; PD1; JD1; FD1; ZD1; ID1; OD1; DD1; RPD1;
  MHD1; HSD2; the transport decisions of 2026-12-08; RTD2; TRRD3; PRRD3; HVD2; PHD4; EMD10; SCD4).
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
  stops. After an upstream merge (a patch may then stop applying), or when patch 02 adds tests to
  a file a later patch touches, regenerate the hunks or the `index` lines against the new code
  and re-review.
- **Behaviour-preserving.** Every computed value the same and in the same order; a difference
  that cannot be avoided (an extra allocation, a capacity, a patch-induced premise such as
  `NfkcFits` of patch 04) is stated in the header and in the statements that depend on it.
- **Original expressions behind an opaque `prim` module.** What Aeneas cannot translate (the
  `str` pattern API, `format!`, serde, Base64 engines, SHA-256, NFKC, error literals with `"`) is
  moved, as the original expression, into a private module `prim` of the patched file. Each such
  module gets a Charon `opaque` entry in `crates/rmcp/Cargo.toml` (with its reason), an entry in
  the opaque list that `scripts/check-original-linkage.sh` drops for the unmodified source, and
  an exact model (or `ok` of an `opaque` constant) in `../Rmcp/FunsExternal.lean`.
- **Linkage** (the one rule; the other files refer here). Every target whose translation depends
  on a patch has linkage `patch-NN` (for patch 01, `patch-01`). A target no hunk touches, and
  every Phase 2 target (they need no patch), stays `ORIGINAL` only while
  `scripts/check-original-linkage.sh` passes (plan Section 19; decisions XD2, XD5–XD7, YD2). The
  script lists each patch's start points (`patchNN` set) and `scripts/aeneas-translate.sh` its
  Lean targets (`PATCHNN_TARGETS`), so that a target that translates from the unmodified source
  fails the check. Exception (human decision H3): the test-only patch `02-phase2-tests.patch`
  holds only `#[cfg(test)]` code, is not needed for any item to translate, cannot change the
  translation, and affects no target's linkage.
- **Clippy.** A patch keeps the patched copy free of new clippy warnings. When the only
  translatable form trips a lint, the patch adds a narrow `#[allow(clippy::…)]` with a comment,
  as a recorded lead or human decision: `nonminimal_bool` for `!(a == b)` (AD3; the form `!a.eq(b)`
  of patch 27 hunk G, patch 28 hunk E1 and patch 29 hunk I1 trips no lint and has no `allow`,
  EMD5),
  `enum_variant_names` on `IssuerError` (AD6), `redundant_closure` where a function item breaks
  Aeneas (AU4 in patch 05, QD2 in patch 10, JD1 in patch 14 (two), ID1 in patch 17, RPD1 in patch
  20, RTD1 in patch 24).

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
become `ORIGINAL`, and names the hunks that no upstream fix retires (kept by a decision, or
I/O that stays opaque).

| Patch | Rust files | Targets (linkage) | Kind | Works around | Tests in 02 | Retire when |
|---|---|---|---|---|---|---|
| [`01-request-state-wire.patch`](01-request-state-wire.patch) | `model.rs`, `model/request_state.rs`, `model/request_state_wire.rs` (new) | W01–W15, E01–E04, E07–E11, E09a, R01–R08 (`patch-01`; base of R09–R15) | refactor (rule D2) | nothing: the reviewed `request_state_wire` refactor did not land in the SDK source | none (its own byte-identity regression tests are in the patch) | the refactor lands upstream (D2): delete the patch, the targets become `ORIGINAL` |
| [`02-phase2-tests.patch`](02-phase2-tests.patch) | `#[cfg(test)]` code only | none (no linkage effect, H3) | test only | — | holds the 349 boundary tests | trim a patch's tests when that patch is retired; keep the Phase 2 ones |
| [`03-request-state-public.patch`](03-request-state-public.patch) | `model/request_state.rs` | R09–R15 (`patch-03`) | Aeneas workaround | hunk 1: "Unreachable" on a `match` of a field read through a shared reference; hunk 2: "Arrow types are not supported yet" for a variant constructor used as a function. No issue file (reproducers kept outside the repository) | 12 (R09–R12, R15) | Aeneas translates both forms: delete the hunk, re-translate, check the targets |
| [`04-skill-public.patch`](04-skill-public.patch) | `model/skill.rs` | K05–K07, K13–K16 (`patch-04`) | `prim` wrappers + Aeneas workarounds | per hunk (header, "Why each hunk is needed"): H1 Charon "GATs cannot work with the `--lift-associated-types` option" on hybrid-array (`Sha256::digest`, iterating the hash); H2 early return inside a loop (`Skill::validate`); H3, H5–H7 "Unimplemented" on the `Pattern` trait (generic associated type: `strip_suffix`, `rsplit`, `next_back` of `Split`, `split_once`, `split`, `strip_prefix`); H8 a loan and its borrow in one region abstraction (`validate_skills`); H4, H9 not needed to translate, kept by human decision (2026-11-25) to keep the models small (no streaming NFKC iterator `Recompositions`; no `ne` externals). No issue file | none (upstream tests; differential review) | H1: Charon handles those GATs; H2: early returns in loops translate; H3, H5–H7: the `Pattern` trait translates; H8: that loan pattern translates. H4, H9 never retire by an upstream fix (kept by decision; only a new human decision removes them). The `prim` wrappers of SHA-256, NFKC and percent-encoding stay while those crates are modelled, not translated |
| [`05-metadata-resolver.patch`](05-metadata-resolver.patch) | `transport/auth/metadata_resolver.rs`, `transport/auth.rs` | N03–N07, N09–N11 and the helpers `with_base_url`, `proxy_host`, `allowed_addresses` (`patch-05`) | `prim` wrappers + refactor + Aeneas workarounds | per hunk (header): H1–H3, H6 dynamic trait types (`Arc<dyn Resolve>`, reqwest's `Resolving`); H2 also an internal error on a match guard and the unsized cast `Arc<[String; 0]> -> Arc<[String]>`; H3 also the environment read `std::env::var` (I/O); H6 also the async block and the unmodelled `Iterator::filter`; H4 the `Iterator::chain` internal error, `str::contains` (`Pattern`), `FnOnce` of the fn item `normalize_host`, and `format!` (replaced to keep the models small); H5 `chain`; H7 a local `url` shadowing the namespace in the Lean output (a build error); H8, H9 `Pattern` (`trim_end_matches`, `ends_with`); the closure of AU4 (a fn item breaks Aeneas). No issue file | none (differential tests) | H7: Aeneas qualifies names shadowed by locals (`_root_.url…`); H1, H2, H6: `dyn` trait types translate (and the H2 guard and cast, the H6 `filter`); H4, H5: `chain`, `Pattern` and fn items as closures translate; H8, H9: `Pattern` translates. H3 never retires: the environment read and the DNS lookup are I/O and stay in the opaque `prim::proxy_env_values`/`system_lookup` |
| [`06-auth-metadata.patch`](06-auth-metadata.patch) | `transport/auth.rs` | A04–A10 (`patch-06`; the `check_*` helpers, AD1) | `prim` wrappers + refactor + Aeneas workarounds | per hunk (header): prim, H2, H5, H7 "Unimplemented" on the `Pattern` trait (`trim`, `starts_with`, `strip_prefix`, …), the tracing macros' callsite statics, `format!` and the url setters (no models); H1 constants of type `&[&str]`/`[&str; N]`; H3 local `url` shadowing (as 05 H7); H4 nested borrows of `Host<&str>::clone`, internal errors (a let-else `match`, `addr.into()`), `is_some_and` with a fn item; H5 `or_else` (fn item as closure); H6 `AuthError` has a `Box<dyn Error>` field (mirror enum `IssuerError`), `&self` reads of the opaque `AuthorizationManager`, `.map(str::to_owned)`; H8 nested borrows in a closure; H9 `to_string` (no exact model) and `!(a == b)` to avoid regenerating `PartialEq` (AD3); H10 field access on the opaque `AuthorizationManager`. No issue file | 13 | H3: as 05 H7; H1: such constants translate; prim, H2, H5, H7: `Pattern` and fn items as closures translate (tracing, `format!` and the url setters stay in `prim` while unmodelled); H4: those forms translate; H6: `dyn` trait fields translate; H8: nested borrows translate; H9: `ToString` and `ne` get models. H10 (and the `&self` reads of H6) never retire while `AuthorizationManager` is opaque (human decision H4) |
| [`07-mcp-headers.patch`](07-mcp-headers.patch) | `transport/common/mcp_headers.rs` | G01–G04 (`patch-07`) | `prim` wrappers + Aeneas workarounds | `Pattern`, `format!`, the Base64 engine; M1 internal error on a `matches!` behind a reference; M2 unsupported `char` switch and unescaped char literals (`'\''`); M4 non-endable abstraction. No issue file | 5 | Aeneas escapes char literals (M2: "remove the workaround"); M1, M4 when those forms translate |
| [`08-elicitation-schema.patch`](08-elicitation-schema.patch) | `model/elicitation_schema.rs` | X29, X32, X33, X35–X38, X40, X74, X75 (`patch-08`; 65 others `ORIGINAL`) | `prim` wrappers + Aeneas workarounds | [`aeneas-elicitation-schema.md`](../issues/aeneas-elicitation-schema.md): E6, E7 Issue 2 (`keys().cloned().collect()`), Issues 3 and 5 (loop or closure over a `BTreeMap` with `Cow<'static, str>`; early return in a loop); E8 Issue 4 (`Zip`/`Map` instances); E3 Issue 6 (not reduced); E1, E2–E5 library gaps (`format!`, `to_string`) | 7 | the issues of the hunk are FIXED (`scripts/aeneas-issues.sh`) and the rmcp re-translation without the hunk builds; the library gaps need models of `format!`/`Display` |
| [`09-meta.patch`](09-meta.patch) | `model/meta.rs` | Y02–Y08, Y10–Y23, Y25–Y27 (`patch-09`; Y01, Y09, Y24 `ORIGINAL`) | `prim` wrappers + Aeneas workarounds | [`aeneas-meta.md`](../issues/aeneas-meta.md): M4 Issue 1 (Charon region of a higher-ranked `Deserialize`; fixed in Charon 0.1.343, `meta-1` `patch=none` since 2026-12-29, AU13b) and Issue 7 (a `match` on the opaque `Value` in an impl reached through the generic `T::deserialize`, `meta-7`, translated from `decode_id` with `--start-from`; the same trigger as `reqparams-1`); M1 Issues 2, 3; M2, M5 Issue 4 (variant of an opaque enum); M6 Issue 5 (nested borrows); M3 Issue 6 (no standalone reproducer); the serde wrappers stay while serde is opaque | 10 | as for 08, hunk by hunk; the serde `prim` wrappers stay while `serde_json`/`serde_core` are opaque |
| [`10-task.patch`](10-task.patch) | `model/task.rs` | Q09 (`patch-10`; 15 others `ORIGINAL`) | `prim` wrapper + Aeneas workaround | [`aeneas-task.md`](../issues/aeneas-task.md): T1 Issue 1 (unescaped `"` in string literals); the closures and `#[allow(clippy::redundant_closure)]` Issue 2 (`FnOnce` name clash of function items) | 7 | Issue 1 FIXED: delete the patch, Q09 becomes `ORIGINAL` (Issue 2 then no longer matters) |
| [`11-tool.patch`](11-tool.patch) | `model/tool.rs` | L18 (`patch-11`; L01–L17 `ORIGINAL`) | `prim` wrapper + Aeneas workaround | [`aeneas-tool.md`](../issues/aeneas-tool.md): L1 Issue 1 (building a variant of the opaque enum `serde_json::Value`, as `meta-4`) | 3 | Issue 1 (and `meta-4`) FIXED: delete the patch, L18 becomes `ORIGINAL`. Its trailing context is the blank line that patch 02's `tool.rs` hunk adds, so changing that hunk requires regenerating patch 11 (decisions LD1, LD2, 2026-11-30) |
| [`12-content.patch`](12-content.patch) | `model/content.rs` | B21 (`patch-12`; B01–B20, B22–B30 `ORIGINAL`) | library-gap workaround (no `prim`) | [`aeneas-content.md`](../issues/aeneas-content.md): C1 Issue 1 (`str::to_string` reaches the blanket `ToString` over `Display` of `str`, whose `Formatter` the Aeneas library keeps opaque: no exact model); Issue 2 (Charon cannot name an impl for `()`) needs no hunk, only the `IMPL_MULTI` start point of B30 | 7 | Issue 1 FIXED (the library models `ToString` for `str`): delete the patch, B21 becomes `ORIGINAL`. The hunk lies before patch 02's `content.rs` hunk and applies with or without it (decisions BD1, BD2, 2026-11-30) |
| [`13-prompt.patch`](13-prompt.patch) | `model/prompt.rs` | P01, P02 (`patch-13`; P03–P14 `ORIGINAL`) | Aeneas workaround (no `prim`) | [`aeneas-prompt.md`](../issues/aeneas-prompt.md): P1 Issue 1 ("Unimplemented" and an internal error on the `FnOnce` impl of the trait-method item `Into::into` passed to `Option::map`) | 3 | Issue 1 FIXED: delete the patch, P01 and P02 become `ORIGINAL`. The hunk lies before patch 02's `prompt.rs` hunk and applies with or without it (human decision PD1, 2026-11-30) |
| [`14-capabilities.patch`](14-capabilities.patch) | `model/capabilities.rs` | J30, J44 (`patch-14`; J01–J29, J31–J43, J45–J47 `ORIGINAL`) | Aeneas workaround + library-gap workaround (no `prim`) | [`aeneas-capabilities.md`](../issues/aeneas-capabilities.md): C1 Issue 1 ("Arrow types are not supported yet" for the associated function item `ExtensionCapabilities::new` passed to `Option::get_or_insert_with`); C2 Issue 2 (`str::to_string` through `Display`, as `content-1`) | 6 | C1: Issue 1 FIXED; C2: Issue 2 and `content-1` FIXED; with both, delete the patch, J30 and J44 become `ORIGINAL`. The hunks lie before patch 02's `capabilities.rs` hunk and apply with or without it (human decisions JD1, JD2, 2026-12-01) |
| [`15-completion.patch`](15-completion.patch) | `model.rs` | F07–F09, F12 (`patch-15`; F01–F06, F10, F11, F13–F21 `ORIGINAL`) | `prim` wrapper (library gap) | [`aeneas-completion.md`](../issues/aeneas-completion.md): F1 Issue 1 (`format!`: `core::fmt::Arguments` is `Unit` in the Aeneas library, so the message of `CompletionInfo::{new, validate}` has no exact model; F08 and F09 call F07); Issue 2 (`CompletionContext::argument_names`, "Can't end abstraction … non-endable") needs no hunk, the function is not a target | 9 | Issue 1 FIXED (the library models `Arguments` and `alloc::fmt::format` for `Display` of `usize`): delete the patch, F07–F09 and F12 become `ORIGINAL`. The hunks lie before patch 02's `model.rs` hunk and apply with or without its new test module (human decisions FD1, FD2, 2026-12-01; the `RequestParamsMeta` impl of `CompleteRequestParams` is not a target, FD3) |
| [`16-subscriptions.patch`](16-subscriptions.patch) | `model.rs` | Z03, Z04, Z09 (`patch-16`; Z01, Z02, Z05–Z08, Z10–Z13 `ORIGINAL`) | Aeneas workaround + library-gap workaround (no `prim`) | [`aeneas-subscriptions.md`](../issues/aeneas-subscriptions.md): S1 Issue 1 (internal error on the signature of `Iterator::cloned`, as `elicit-2`) and Issue 2 (generated `Iterator` instances of `Filter`/`Map` with fields the library lacks, as `elicit-4`); S2 Issue 2 (the `array::IntoIter` instance with `all`) and the `ne` of `!=` (as patch 06 H9); S3 Issue 4 (`Into::into` as `FnOnce`, `subscriptions-5`; Issue 1 of `aeneas-prompt.md`, `prompt-1`) and Issue 2 (`Map`); Issue 3 (a loop inside the closure, `subscriptions-4`) is a form not adopted | 9 | S1: `subscriptions-1` and `subscriptions-2` FIXED; S2: `subscriptions-3` FIXED for `iter()` (the `!(a == b)` only by a new decision, as AD3); S3: `subscriptions-2`, `subscriptions-5` and `prompt-1` FIXED; with all three, delete the patch, Z03, Z04 and Z09 become `ORIGINAL`. The hunks lie before patch 15's and patch 02's `model.rs` hunks and apply with or without them (human decisions ZD1, ZD2, ZD3, ZD5, ZD5a, ZD5b, ZD5c, 2026-12-02: Z09 a target under caller-code premises, ZD2, ZD5, ZD5a, ZD5b and ZD5c; the `RequestParamsMeta` impl of `SubscriptionsListenRequestParams` is not a target, ZD3) |
| [`17-initialization.patch`](17-initialization.patch) | `model.rs` | I04, I16–I19, I22, and RP26, RP27 through its helpers (`patch-17`, lead decision RPD4; I01–I03, I05–I15, I20, I21, I23–I35 `ORIGINAL`) | `prim` wrappers (serde) + Aeneas workaround | [`aeneas-initialization.md`](../issues/aeneas-initialization.md): K1 Issue 1 (internal error on the `take_while` closure of `ProtocolVersion::known_up_to`, `initialization-1`; the loop forms hit nested borrows, `initialization-2`, `initialization-3`, alternative forms); D1 Issue 2 (the derived `Deserialize` visitors of `Implementation`, `Icon`, `IconTheme` reached by `serde_json::from_value`, `initialization-4`; the closure kept, Issue 3, `initialization-5`); D2 the generic `serde_json::to_value` and the derived `Serialize` impls have no exact model (reuses `encodeImplementation` of patch 09) | 10 | K1: `initialization-1` FIXED; D1, D2 never retire by an Aeneas fix alone: they stay while `serde_json`/`serde_core` are opaque (as the serde wrappers of patch 09). The hunks lie before patch 02's `model.rs` hunk and apply with or without its new test module; D1/D2's third diff hunk extends the module `prim` of patch 15 (human decisions ID1–ID4, 2026-12-02: ID1 the patch, models and scope I01–I35; ID2 the linkage rule for the committed-only SDK forwarding instance; ID3 the separate opaque owned-value decoder; ID4 not targets: the `RequestParamsMeta` impl of `InitializeRequestParams`, `Display` for `ProtocolVersion`, derived/serde/schemars impls) |
| [`18-sampling.patch`](18-sampling.patch) | `model.rs`, `lib.rs` (two crate attributes) | O05, O34 (with the private `validate_tool_use_result_balance`), O42–O45, and MH33 `ClientResult::empty` through the type of hunk R1 (its enum carries `CreateMessageResult`; lead decision MHD5, 2026-12-05) (`patch-18`; O01–O04, O06–O33, O35–O41 `ORIGINAL`) | `prim` wrappers (library gap) + Aeneas workarounds + generated-Lean name clash | [`aeneas-sampling.md`](../issues/aeneas-sampling.md): E1 Issue 1 (fatal `ty_regions` failure on `vec![x]` of a reference, `sampling-1`); V1 Issue 2 (return inside a nested loop, `sampling-2`) and Issue 3 (closures over `&&T`, `sampling-4`); V2 Issue 2 (`sampling-3`) and the two `format!` (`core::fmt::Arguments` is `Unit`, as patch 15); R1, R2 Issue 4 (a field or parameter named `model` shadows the Lean namespace `model`, `sampling-5`, check manual); V1, V2, R3 `!(a == b)` (as S2 of patch 16, AD3) | 12 | E1: `sampling-1` FIXED; V1: `sampling-2` and `sampling-4` FIXED and the crate loops over `&self.messages` translate; V2: `sampling-3` FIXED and likewise (its `format!` wrappers stay while `core::fmt::Arguments` is `Unit`); R1, R2: `sampling-5` gives buildable Lean (MANUAL); R3 and the `!(a == b)` of V1, V2 stay while `!=` adds `ne` to every instance. The `model.rs` hunks lie before patch 02's `model.rs` hunk; the prim hunk extends the module `prim` of patches 15 and 17. R1 makes the patched copy nightly-only (human decisions OD1–OD7, 2026-12-03) |
| [`19-toolcall.patch`](19-toolcall.patch) | `model.rs` | D04, D05, D07 (`patch-19`; D01–D03, D06, D08–D11 `ORIGINAL`) | `prim` wrappers (serde, opaque-crate enum) + Aeneas workaround | [`aeneas-toolcall.md`](../issues/aeneas-toolcall.md): H1 `Display` of the opaque `serde_json::Value` has no exact model (`ToString` through the Aeneas `Formatter`, as patch 12 C1; not an Aeneas issue); T1 Issue 1 (internal error on the `match` of a moved option and a borrowed `first()`, `toolcall-1`; the split form, Issue 2, `toolcall-2`, not adopted) and Issue 3 (`Value::Null` of the opaque crate, `toolcall-3`, as `meta-4`) | 6 | T1: `toolcall-1` FIXED gives back the upstream `match`; `toolcall-3` (and `meta-4`) FIXED with the mirror's constructor checked removes `prim::null_value`. H1 never retires by an Aeneas fix alone: it stays while `serde_json` is opaque (as the serde wrappers of patches 09 and 17). The hunks lie before patch 02's `model.rs` hunk; the prim hunk extends the module `prim` of patches 15, 17 and 18 (human decisions DD1–DD4, 2026-12-04: DD1 the patch and scope D01–D11; DD2 the models, the exact compact JSON text with the opaque `ExtModel.f64JsonText` and the separate opaque decoders; DD2a its 24-byte bound carried by the type; DD3 the custom `Deserialize` of `CallToolResult` not a target; DD4 not targets: the `RequestParamsMeta` impl, the derived `Default` of `CallToolRequestParams`, the derived, serde and schemars impls; lead decision DD5: the `index` lines of patches 15–18 left, as OD7) |
| [`20-reqparams.patch`](20-reqparams.patch) | `model.rs` | RP23–RP25, RP29 (`patch-20`; RP26, RP27 `patch-17` through the helpers of patch 17, lead decision RPD4; RP01–RP22, RP28, RP30–RP43 `ORIGINAL`) | `prim` wrappers (serde, opaque-crate enum) | [`aeneas-reqparams.md`](../issues/aeneas-reqparams.md): S1 Issue 2 (`into_json_value` builds variants of the opaque `serde_json::Value`, Aeneas fatal error, `reqparams-2`, as `meta-4`); S2 Issue 1 (the `match` on the opaque `Value` inside `impl Deserialize for NumberOrString`, Charon "reading the discriminant of an opaque enum", `reqparams-1`; the closure kept, the function item fails Aeneas as `meta-2`) | 13 | S1: only when `reqparams-2` (and `meta-4`) and `content-1` are FIXED (`into_json_value` also calls `s.to_string()` on an `Arc<str>`, `ToString` through `Display` and the Aeneas `Formatter`, which has no exact model), or `ToString` through `Display for Arc<str>` gets an exact model, can `prim::request_id_to_value` go; S2 never retires by an Aeneas fix alone: it stays while `serde_json`/`serde_core` are opaque (as the serde wrappers of patches 09 and 17). The hunks lie before patch 02's `model.rs` hunk; the prim hunk extends the module `prim` of patches 15, 17, 18 and 19 (human decisions RPD1–RPD3, 2026-12-04: RPD1 the patch and the two reused models; RPD2 scope RP01–RP43 with the three `Default` impls of `paginated_result!`, the `Deref`/`DerefMut` of `SubscriptionsListenResultMeta` left out; RPD3 the non-targets, `ListToolsResult` and `ListSkillsResult` deferred; lead decision RPD4 the linkage of RP26, RP27) |
| [`21-modelrest.patch`](21-modelrest.patch) | `model.rs` | MH36 (`patch-21`; MH33 `patch-18` through the type of hunk R1, no hunk of its own; MH01–MH32, MH34, MH35, MH37–MH39 `ORIGINAL`) | Aeneas workaround (no `prim`) | [`aeneas-modelrest.md`](../issues/aeneas-modelrest.md): T1 Issue 1 (a closure over `&mut T` used as `FnOnce(&mut T) -> bool` gets an ill-typed `FnOnce` instance, `modelrest-1`; `take_if` replaced by `as_ref().is_some_and(..)` then `take()`); Issue 2 (`Extensions`, dynamic trait types, `modelrest-2`) is worked around by a Charon `opaque` entry, not a hunk | 14 | T1: `modelrest-1` MANUAL with a buildable closure instance, and `Option::take_if` gets a model: delete the patch, MH36 becomes `ORIGINAL`. The hunk lies after every earlier non-test `model.rs` hunk (the module `prim` included) and before patch 02's `model.rs` hunk (human decisions MHD1–MHD4, 2026-12-05: MHD1 the patch and scope MH01–MH39; MHD2 the opaque type `Extensions`; MHD3 the `get_or_insert` model, `Deref`/`DerefMut` of `TaskStatusNotificationParams` not targets; MHD4 the non-targets; lead decisions MHD5: MH33 linkage `patch-18`, MHD6: the `const_string!` marker types and their impls not covered) |
| [`22-handler.patch`](22-handler.patch) | `handler/server/router/tool.rs`, `handler/server/tool_name_validation.rs`, `model.rs`, `service/server.rs` | HS01, HS02 (V1), HS04 with its helpers HS04a–HS04d (S1–S3; HS04b rewritten, HS04a, HS04c, HS04d new), HS05 (J1), HS15 (R1) (`patch-22`; HS03, HS06–HS14 `ORIGINAL`) | `prim` wrappers (`Pattern`, `format!`, `HashSet`, `tracing`, opaque-crate enum) + Aeneas workarounds | [`aeneas-handler.md`](../issues/aeneas-handler.md): S2 Issue 1 (unsupported nested borrows for the `if` that moves a `Cow<'static, str>` value, `handler-1`); S3 the iterator chain (`Iterator::filter`/`max_by`, `Filter::next`, `Option<&T>::cloned`: no models, generated `Iterator` instances as `subscriptions-2`) and Issue 2 (the `while` form, "Not implemented", `handler-2`, `patch=none`), so an early-return recursion (`partial_fixpoint`); R1 and the `char` patterns of V1 the `Pattern` trait (B2, as patches 04, 06, 07); the `format!` and `HashSet` code of V1 (library gap, no exact model; random order); J1 the opaque `serde_json::Value` (as `meta-4`); S1 and the events of V1 the `tracing` callsite statics (mixed recursive groups; not reduced) | 15 | S2: `handler-1` FIXED: back to the upstream `if`. S3: models of the four iterator externals (and the generated instances, `subscriptions-2`) FIXED: back to the chain; with `handler-2` FIXED alone, a loop instead of the recursion. R1, V1 (`char` patterns): the `Pattern` trait translates (B2). V1 (`format!`, `HashSet`), J1, S1 and the events of V1 never retire by an Aeneas fix alone: they stay while `core::fmt::Arguments` is `Unit`, `HashSet` iteration has no model, `serde_json` is opaque and the `tracing` events are I/O. The hunks lie before patch 02's hunks of the four files; J1 extends the module `prim` of patches 15–20 (human decisions HSD1–HSD8, 2026-12-07: HSD1 scope B, the targets HS01–HS15; HSD2 the patch, S3 a recursion with `partial_fixpoint`; HSD3 two opaque constants under the no-content rule; HSD5a (2026-12-08, replacing the HSD5 premise) the stack depth of S3 a stated exception, no length premise; HSD6 the explicit event targets; HSD8 the warning text one value per name; signed off by the human 2026-12-08) |
| [`23-transport.patch`](23-transport.patch) | `transport/common/http_header.rs`, `transport/common/server_side_http.rs`, `transport/streamable_http_server/session/local.rs`, `transport/streamable_http_server/tower.rs` | TR01 (H1), TR02 (H2), TR03 (U1), TR08 (E1), TR11 (Q1), TR12 with its helpers TR12a, TR12b (S1; new), TR13 with its helpers TR13a–TR13c (S2; new), TR14 (V1–V3), TR20 (A1), TR21 (through TR20), TR22 (A2), TR23 (A3), TR24 (O1), TR25 (O2), TR26 (O3) (`patch-23`; TR04–TR07, TR09, TR10, TR19, TR30–TR38, TR43, TR44 `ORIGINAL`) | `prim` wrappers (`Pattern`, `format!`, `Display`, the random UUID, `HeaderMap::get`, the boxed bodies) + rewrites (byte-range loops for a `split` and an iterator chain; `filter_map(..).any(..)` as one `any`) | [`aeneas-transport.md`](../issues/aeneas-transport.md): V2 Issue 1 (the instance of a trait with a generic method is emitted ill-typed, `transport-1`, `check=manual`); H1 Issue 2 (a constant of type `&[&str]`, `transport-2`, as patch 06 H1); H2, E1, Q1, S1, S2, A1, O2 the `Pattern` trait (B2, as patches 04, 06, 07, 22); S1 also the closure state of `split`, S2 the iterator chain (`flat_map`, `filter_map`, `all`: no models over the abstract `Iterator`); S1, S2 the slicing prims `slices` and `essence_slices` (a loop pushing borrowed slices into a `Vec`: Aeneas internal error "already registered mapping", measured 2026-12-10; Issue 3, `transport-3`, `patch=none`), `char_at`, `accept_count`, `accept_value` a design choice, `trim_start` (new, kept as `trim`); A3, O3 `filter_map` (`FilterMap` and its `next`, `Iterator::filter_map`: no models); A2, O1, O2 `str::trim` (translates inline with an unmodelled external, not an Aeneas issue; kept in prim for one model with the `trim` of patch 06); H1 the blanket `ToString` and `Display for HeaderName` (library gap, as patch 12 C1); Q1 `!=` regenerates `ne` of four `PartialEq` instances (as AD3); U1 the random source and `Display for Uuid`; V1 `format!` (`core::fmt::Arguments` is `Unit`); V1, V3 the `Body` instance of `Full`, whose `poll_frame` names the library axiom type `Pin` (the axiom audit rejects it) | 51 | V2: `transport-1` FIXED: back to `headers.get(..)` (with a model of `HeaderMap::get` and the `Sealed` instance). H1: `transport-2` FIXED: back to the constant. H2, E1, Q1 (`split_once`), S1, A1, O2 (`strip_suffix`): the `Pattern` trait translates (B2). A2, O1, O2 (`trim`), Q1 (`!=`): a model of `str::trim` and of the `ne` externals instead (no Aeneas fix needed; kept as prim wrappers for one model per expression, lead's call). S2, A3, O3: models of the iterator adapters over the abstract `Iterator` (and S2 also `Pattern`). H1 (`Display`), U1, V1, V3 never retire by an Aeneas fix alone: they stay while `core::fmt::Arguments` is `Unit`, the random source is I/O and `Pin` is a library axiom type. The hunks lie before patch 02's hunk of `tower.rs` (human decisions of 2026-12-08/09: scope M, the targets TR01–TR44, 18 of them `ORIGINAL`; HTTP response bodies opaque, the response head exact (TRD2 as worded on 2026-12-09); URI and Authority parsing opaque; an exact `from_utf8_lossy`; reviewed in translation review rounds 1–4 and a follow-up review (on the original tree), rebuilt from transcripts and reviewed in round 6, round 7, a follow-up review of the round-7 fixes and a final delta check (2026-12-09/10); signed off by the spec owner on 2026-12-10 (TRD10); TRD12 (2026-12-10): two patch-induced premises, header text only, hunks byte-identical; TRD26 (2026-12-11): the model-limit sentence aligned with `TRUSTED_BASE.md`, header text only, hunks byte-identical) |
| [`24-router.patch`](24-router.patch) | `handler/server/router.rs` | RT01 `list_tools_result` (L1), RT02 `list_prompts_result` (L2), RT03 `mark_tools_list_changed` (G1): three private functions the patch creates (`patch-24`; none `ORIGINAL`) | extraction into synchronous helpers + Aeneas workaround (no `prim`) | L1, L2 and the helper of G1: no Aeneas issue; `Router::handle_request` is async and `get_info` belongs to the same `Service` impl and calls the generic `ServerHandler`, so Charon stops on them ("Coroutine types are not supported yet", "Coroutines are not supported", "GATs cannot work with the `--lift-associated-types` option"; header, "Why each hunk is needed"); G1's closure: [`aeneas-router.md`](../issues/aeneas-router.md) Issue 1 ("Arrow types are not supported yet" for the trait-method item `Default::default` passed to `Option::get_or_insert_with`, `router-1`, as `capabilities-1`) | 4 | G1's closure: `router-1` FIXED: back to `Default::default` (the helper stays). L1, L2 and the helper of G1 never retire by an Aeneas fix alone: they stay while the async `handle_request` and the `Service` impl of `Router<S>` are not targets (Charon does not translate async functions). The hunks lie before patch 02's hunk of `router.rs` and apply with or without it (human decisions RTD1, RTD2, 2026-12-12: RTD1: scope A (a patch with hunks L1, L2, G1), no new model, no `opaque`, no `exclude`; signed off on 2026-12-13, RTD4; RTD2 the boundary test of the unstripped answer) |
| [`25-tool-router.patch`](25-tool-router.patch) | `handler/server/router/tool.rs` | TRR01 `new`, TRR02 `Default::default`, TRR03 `add_route` (A), TRR04 `merge` (M), TRR05 `remove_route`, TRR06 `has_route`, TRR07 `disable_route` (N2), TRR07a `notify_if_visible` (N2), TRR08 `enable_route` (N2), TRR09 `is_disabled`, TRR10 `with_disabled`, TRR11 `set_notifier` (N1), TRR12 `clear_notifier`, TRR13 `list_all` (L), TRR14 `get` (A), TRR15 `Add::add`, TRR16 `AddAssign::add_assign`, TRR17 `ToolRoute::name` (A) (`patch-25`, all eighteen: N1 changes the type `ToolRouter`; none `ORIGINAL`) | `prim` wrappers (the notifier trait object, the field read of the opaque `ToolRoute`, an iterator chain, `HashSet::extend`) | [`aeneas-tool-router.md`](../issues/aeneas-tool-router.md): N1 Issue 1 ("Dynamic trait types are not supported yet", `tool-router-1`); N2 Issue 2 ("Found a case of unsupported nested borrows", `tool-router-2`); A Issue 3 ("Unexpected error" on a field of the opaque `ToolRoute`, `tool-router-3`); L Issue 4 ("Unreachable"/"Internal error" on `list_all`'s chain, `tool-router-4`, and the `subscriptions-2` instances, `tool-router-5`); M Issue 5 (`subscriptions-2` through `HashSet::extend`, `tool-router-7`); N1 and A also Issue 6 (a loop fixed point after those errors, `tool-router-8`); the `opaque` entry of `ToolRoute` (Charon setting, not a hunk) Issue 7 (coroutines, GATs, `tool-router-9`, `patch=none`) | 21 | N1: `tool-router-1` and `tool-router-8` FIXED, and a model of `Arc<dyn Fn()>` calls in place of the ghost counter (a new trust decision). N2: when `tool-router-2` is FIXED, together with N1 (the counter model needs `&mut`; TRRD14 (3)). A: never by an Aeneas fix alone: an opaque type has no fields; it goes when `ToolRoute` is no longer opaque (Charon translates the type of `call`, Issue 7) and `tool-router-8` is FIXED. L: `tool-router-4` and `tool-router-5` (and `subscriptions-2`) FIXED. M: `tool-router-7` and `subscriptions-2` FIXED. The hunks lie before patch 02's hunk of `router/tool.rs` and apply with or without it (human decisions TRRD1–TRRD8, 2026-12-14: TRRD1 scope Medium (TRR01–TRR17, TRR07a; `IntoIterator` and the `WithToolAttr` builders not covered); TRRD2 `ToolRoute` opaque and the `HashMap`/`HashSet`/`Cow`/`prim` models; TRRD3 the notifier as a ghost call counter, backed by tests counting calls; TRRD4 the stable-sort model of `slice::sort_by` and the second `dupNamespace` exemption; TRRD5 and TRRD8 the review rule of the notifier counter, narrowed and clarified; TRRD6 the `Cow` models `Deref::deref` and `PartialEq<Cow>::eq` widened from `Type` to `Type _`; TRRD7 the boundary tests of translation review round 3; reviewed and signed off on 2026-12-14, TRRD9; the statements TRR01–TRR17, TRR07a signed off on 2026-12-14, TRRD16, and proved; header text changed after TRRD9, hunks byte-identical: its status lines with the records on 2026-12-14, and the mutant classes corrected after the public-branch review on 2026-12-15) |
| [`26-prompt-router.patch`](26-prompt-router.patch) | `handler/server/router/prompt.rs` | PRR03 `add_route` (A), PRR04 `merge` (through `add_route`), PRR07 `list_all` (L), PRR08 `Add::add`, PRR09 `AddAssign::add_assign` (through `merge`), PRR10 `PromptRoute::name` (A), PRR11 `with_route` (through `add_route`) (`patch-26`; PRR01 `new`, PRR02 `Default::default`, PRR05 `remove_route`, PRR06 `has_route`, PRR12 the identity `IntoPromptRoute` of `PromptRoute` `ORIGINAL`) | `prim` wrappers (the field read of the opaque `PromptRoute`, an iterator chain) | [`aeneas-prompt-router.md`](../issues/aeneas-prompt-router.md): A Issue 1 ("Unexpected error" on a field of the opaque `PromptRoute`, `prompt-router-1`, as `tool-router-3`); L Issue 2 (the `Iterator` instances of `hash_map::Values` and `iter::Map` with fields the library lacks, `prompt-router-2`, the symptom of `subscriptions-2`); the `opaque` entry of `PromptRoute` (Charon setting, not a hunk) Issue 3 (coroutines, GATs, `prompt-router-3`, `patch=none`). Not adopted: hunk C (`Clone` through a `prim` function), which builds but makes the linkage check fail (the shadowing of `alloc.borrow.Cow.Insts.CoreCloneClone`; a limit of the check, no reproducer) | 19 | A: never by an Aeneas fix alone: an opaque type has no fields; it goes when `PromptRoute` is no longer opaque (Charon translates the type of `get`, Issue 3). L: `prompt-router-2` and `subscriptions-2` FIXED, with models of `hash_map::Values` and `HashMap::values` (none today; A still needed for the closure's read of `attr`). The hunks lie before patch 02's hunk of `router/prompt.rs` and apply with or without it (human decisions PRRD1–PRRD3, 2026-12-15: PRRD1 scope PRR01–PRR12 (`PromptRoute::new`, `new_dyn`, the `(P, H)` and `#[prompt]` adapter impls, `IntoIterator`, `Clone`, `get_prompt` and `Debug` not covered); PRRD2 `PromptRoute` opaque and the models `From<String> for Cow<str>`, `prim::prompt_attr`, `prim::all_prompts`; PRRD3 the patch, the `prr_*` tests and the linkage-script entries to translation review; the patch and its tests signed off on 2026-12-16, PRRD4, the trust base accepted, PRRD5; the statements PRR01–PRR12 signed off on 2026-12-16, PRRD8, and proved, those of the `patch-26` targets on the patched copy, which is not proved equal to the unmodified code; header text changed after PRRD4, hunks byte-identical: its status lines with the sign-off record and with the records of the proofs on 2026-12-16) |
| [`27-http-checks.patch`](27-http-checks.patch) | `transport/streamable_http_server/tower.rs`; `service.rs` (hunk L2 only) | HV01 `bad_request_response` (B1), HV02 `forbidden_response` (B2), HV03 `parse_host_header` (H1), HV04 `validate_origin_header` (V2, D), HV05 `validate_dns_rebinding_headers` (V1, D), HV06 `Default` of `StreamableHttpServerConfig` (D), HV07 `with_allowed_hosts` (S1, D), HV08 `disable_allowed_hosts` (D), HV09 `with_allowed_origins` (S2, D), HV10 `enforce_origin_validation` (D), HV11 `disable_allowed_origins` (D) (`patch-27`; none `ORIGINAL`); signed off on 2026-12-19, PHD15 (PHD1–PHD5, PHD7): PH01 `validate_header_matches_init_body` (H, W, F, G, J), PH02 `validate_request_protocol_version_meta` (K, M, H, F, G, J), PH03 `validate_required_protocol_header` (K, H, J), PH04 `validate_required_protocol_meta` (K, M, J), PH05 `invalid_request_jsonrpc_response` (J), PH06 `invalid_params_jsonrpc_response` (J), PH07 `header_mismatch_jsonrpc_response` (J), PH08 `is_legacy_request` (L1, K, H, M, L2), PH09 `message_has_per_request_protocol_version` (M), PH10 `method_not_allowed_response` (N), PH11 `validate_standard_headers` (H, K, A, T, J) (`patch-27`; none `ORIGINAL`) | newtype of a trait object + `prim` wrappers (header reads, boxed bodies, `tracing` events) + Aeneas workaround (loops); PH: `prim` wrappers (serialized error body, body checks after serialization, a `tracing` event, `format!`, the `_meta` read, header reads, the 405 body) + Aeneas workarounds (helper functions, closures for function items) + `!=` written as `!eq` (G, for the linkage check) | [`aeneas-http-checks.md`](../issues/aeneas-http-checks.md): D Issue 1 (Charon panics on the vtable of an `async_trait` trait, `http-checks-1`) and Issue 2 ("Dynamic trait types are not supported yet", `http-checks-2`, as `tool-router-1`); H1, V1, V2 Issue 3 (the callsite statics of a `tracing` event, `http-checks-3`); S1, S2 Issue 4 (`Into::into` as a function value, `http-checks-4`, as `subscriptions-5`); the header reads of H1 and V2, and B1, B2: no error, but externals without a model (no reproducer); PH: J Issue 5 (`http-checks-5`), T Issue 6 (Charon, `http-checks-6`), W Issue 3, M Issue 7 (`http-checks-7`), H Issues 8 and 9 (`http-checks-8`, `http-checks-9`), K Issues 10 and 11 (`http-checks-10`, `http-checks-11`; two PH08 forms without a reproducer), L1, L2 Issue 12 (`http-checks-12`); F, A, N: no error, but externals without a model (no reproducer); G: the `ne` field that `!=` adds to every `PartialEq` instance breaks the linkage check (not an Aeneas issue, as 06 H9 and 16 S2; no reproducer) | 13 + 7 (`ph_*`) | D: `http-checks-1` and `http-checks-2` FIXED, with a model of the trait object type. H1, V1, V2: `http-checks-3` FIXED and models for what an inline event then reaches; the header reads need models of `HeaderMap::get` and its sealed trait. S1, S2: `http-checks-4`, `subscriptions-5` and `subscriptions-2` FIXED. B1, B2: with models of `Full`, `BodyExt::boxed` and the body trait. The hunks lie before patch 02's hunk of `tower.rs` and apply with or without it. **Signed off** on 2026-12-17, HVD6 (human decisions HVD1 and HVD2, 2026-12-17: HVD1 the scope; HVD2 the patch, with the changed public type of hunk D in the translated copy only, the models, the pin `tokio-util 0.7.20` and the `hv_*` tests to translation review); the statements HV01–HV11 signed off on 2026-12-18, HVD8, and proved, about the patched copy, which is not proved equal to the unmodified code; header text changed after HVD6, hunks byte-identical (its sentence on patch-induced premises). PH hunks (**signed off** on 2026-12-19, PHD15; the statements PH01–PH11 and PHC1–PHC6 signed off on 2026-12-20, PHD24, and proved, about the patched copy; header text changed after PHD15, hunks byte-identical): J, T never by an Aeneas fix alone while `serde_json`/`serde_core` are opaque (and T while `mcp_headers` is not covered); W as H1; M with `http-checks-7` and `http-checks-2` FIXED and a model of `Extensions`; H with `http-checks-8`, `http-checks-9` FIXED; K with `http-checks-10`, `http-checks-11` FIXED and the two unreproduced PH08 forms measured; L1, L2 with `http-checks-12` FIXED; F, A, N with models of `format!`, the `HeaderMap` iterators and the body types; G not before the `ne` fields are accepted (as 16 S2) |
| [`28-enterprise.patch`](28-enterprise.patch) | `transport/auth/enterprise.rs` | signed off on 2026-12-22, EMD12 (EMD1, EMD3, 2026-12-21; EMD5, 2026-12-22): EM01 `validate_endpoint` (E1), EM03 `parse_scope` (S1, with the new module `prim`) (`patch-28`; EM02 `is_scope_token` and EM04 `Resource::is_exact` `ORIGINAL`) | Aeneas workaround (nested `match` for nested patterns) + `!=` written as `!a.eq(b)` (E1, for the linkage check, as 27 G; EMD5) + `prim` wrappers (S1: the two `str::split` expressions and the `all` of `parse_scope`) | [`aeneas-enterprise.md`](../issues/aeneas-enterprise.md): E1 Issue 1 (the nested patterns, internal error, `enterprise-1`); S1 the `Pattern` trait gap B2 (no new reproducer) and Issue 2 (the `all` closure, internal error, `enterprise-2`); Issue 3 (`enterprise-3`, `patch=none`) the `while let` form of `all`, not adopted; the `!=` part of E1: the `ne` field that `!=` adds to every `PartialEq` instance breaks the linkage check (not an Aeneas issue, as 06 H9, 16 S2 and 27 G; no reproducer) | 7 (`em_*`) | E1: `enterprise-1` FIXED, and `!=` not before the `ne` fields are accepted (as 16 S2). S1: `split` with models of the `Pattern` trait (B2); `all` with `enterprise-2` FIXED and a model of `Iterator::all` over `hash_set::Iter` (`subscriptions-2`). The hunks lie before patch 02's hunk of `enterprise.rs` and apply with or without it. **Signed off** on 2026-12-22, EMD12 (human decisions EMD1–EMD4 of 2026-12-21, accepted for review, and EMD5 of 2026-12-22); the statements EM01–EM04 and EMC1–EMC6 signed off on 2026-12-23, EMD16, and proved, EM01 and EM03 about the patched copy, which is not proved equal to the unmodified code; header text changed after EMD12, hunks byte-identical (its status and its sentence on patch-induced premises) |
| [`29-skill-catalog.patch`](29-skill-catalog.patch) | `handler/server/skill_catalog.rs` | signed off on 2026-12-24, SCD9 (SCD1, SCD4, 2026-12-23; SCD5, SCD6, 2026-12-24): SC01 `parent` and SC02 `file_name` (P1), SC03 `uri_of` (U1), SC04 `is_textual` (T1), SC05 `mime_type_of` (M1), SC06 `is_manifest` (I1), SC07 `check_walked` (C1), SC08 `directory_child` (D1), with the new module `prim` in P1, U1, T1, M1 and C1 (`patch-29`; none `ORIGINAL`) | `prim` wrappers (P1, M1, T1: the `str` Pattern API; U1: `String::from(URI_SCHEME)` and `format!`; C1: the iterator chains and the two `format!`) + Aeneas workarounds (U1: the byte loop as `for &byte in path.as_bytes()` with `char::from(byte)`; D1: the function item of `Option::map(Into::into)` as the closure `\|m\| m.into()`, as 13 P1, SCD5) + `!=` written as `!a.eq(b)` (I1, for the linkage check, as 27 G and 28 E1) | [`aeneas-skill-catalog.md`](../issues/aeneas-skill-catalog.md): P1, M1, T1 the `Pattern` trait gap B2 (no new reproducer) and, for the `map_or` form of P1, Issue 1 (non-endable closure abstractions, `skill-catalog-1`); U1 Issue 2 (a `String` built from a constant before the loop, "Joining region abstractions", `skill-catalog-2`) and Issue 3 (`byte as char` in the loop, "Unreachable", `skill-catalog-3`); C1 Issue 4 (`find` over `slice::Iter`, a lifetime constraint, `skill-catalog-4`) and the library gap `subscriptions-2` for `filter`, `count`, `map`, `sum`; D1 the function item `Into::into` (as `subscriptions-5`, no new reproducer); the two `format!` of C1 and the one of U1: no error, but externals without a model (no reproducer); I1: the `ne` field that `!=` adds to every `PartialEq` instance breaks the linkage check (not an Aeneas issue, as 06 H9, 16 S2, 27 G and 28 E1; no reproducer) | 9 (`sc_*`) | P1, M1, T1: with models of the `Pattern` trait (B2; P1's `map_or` form also `skill-catalog-1` FIXED). U1: `skill-catalog-2` and `skill-catalog-3` FIXED, a model of `Iterator::next` of `core::str::iter::Bytes` for the loop `for byte in path.bytes()`, and `format!` with a model of `alloc::fmt::format` and `UpperHex`. C1: `skill-catalog-4` and `subscriptions-2` FIXED with models of `Filter`, `count`, `Map`, `sum`, and `format!` as U1. D1: `subscriptions-5` FIXED. I1 not before the `ne` fields are accepted (as 16 S2). The hunks lie before patch 02's hunk of `skill_catalog.rs` and apply with or without it. **Signed off** on 2026-12-24, SCD9 (human decisions SCD1–SCD4 of 2026-12-23, accepted for review, and SCD5, SCD6 of 2026-12-24); the statements SC01–SC08 and SCC1–SCC5 signed off on 2026-12-25, SCD14, and proved, all eight about the patched copy, which is not proved equal to the unmodified code; header text changed after SCD9, hunks byte-identical (its status and its sentence on patch-induced premises) |
| [`30-mcp-param-headers.patch`](30-mcp-param-headers.patch) | `transport/common/mcp_headers.rs` | signed off on 2026-12-28, PAD12 (PAD1–PAD7, 2026-12-25; PAD8–PAD10, 2026-12-27; PAD11, 2026-12-28): PA01 `validate_param_header_annotations` (A, G), PA02 `property_annotations` (through PA03), PA03 `collect_property_annotations` (C, G), PA04 `param_header_annotations` (H), PA05 `has_off_chain_annotation`, PA06 `schema_map_has_off_chain_annotation` and PA07 `subschema_has_off_chain_annotation` (O), PA08 `extract_name` (N, G), PA09 `primitive_to_string` (P), PA10 `value_at` (V, G), with nine new functions in the module `prim` of patch 07 (P, A) (`patch-30`; none `ORIGINAL`) | `prim` wrappers (`ToString` of `bool` and `Number`, `[&str]::join`, `str::chars().all`, five `format!`) + Aeneas workarounds (the variants of the opaque `Value` read through its accessors; the method tables as `matches!` patterns; the helper `value_get` for `Value::get`; the loop body in `check_annotation`; the loops and adaptors as recursions over the same iterators, ten `partial_fixpoint` definitions, PAD3) | [`aeneas-param-headers.md`](../issues/aeneas-param-headers.md): P, C, H, A, O Issue 1 (Charon: a `match` on a variant of the opaque `Value`, `param-headers-1`, as `reqparams-1`); N Issues 2 and 3 (a constant of type `&[&str]` and `str::to_owned` as a function value, `param-headers-2`, `param-headers-3`) and the array-literal form, which builds but declares `Aeneas.Std.toStr.congr_simp` (the linkage check; no reproducer); G: no error, but the sealed trait `serde_json::value::Index` without models (no reproducer); C Issue 4 (`param-headers-4`); H Issue 5 (`param-headers-5`) and the loop form (as `transport-3`); V Issues 6 and 7 (`param-headers-6`, and `param-headers-7`, `patch=none`, the loop form); A Issues 8, 9 and 10 (`param-headers-8`, `param-headers-9`, and `param-headers-10`, `patch=none`, the closure form) and `join`, `chars().all`, `format!` (library gaps, no reproducer); O Issue 11 (`param-headers-11`) and the `for`-loop form, which Lean cannot prove monotone (no reproducer) | 13 (`pa_*`) | P, C, H, A, O never by an Aeneas fix alone while `serde_json` is opaque (Issue 1); beyond it N with `param-headers-2` and `param-headers-3` FIXED (or the array-literal form accepted by the linkage check); G with models of `Index` for `str` and `&T`; P with a model of `ToString` through `Display`; C with `param-headers-4` FIXED; H with `param-headers-5` FIXED; V with `param-headers-6` FIXED (or `param-headers-7` and the loop form); A with `param-headers-8` and `param-headers-9` (or `param-headers-10`) FIXED and models of `join`, `chars().all` and `format!`; O with `param-headers-11` FIXED and a model of `any` (or Lean accepting an Aeneas `loop` inside a `partial_fixpoint` group). The hunks lie before patch 02's hunk of `mcp_headers.rs` and apply with or without it. **Signed off** on 2026-12-28, PAD12 (human decisions PAD1–PAD7 of 2026-12-25, accepted for review, PAD8–PAD10 of 2026-12-27 and PAD11 of 2026-12-28); the statements PA01–PA10 and PAC1–PAC5 signed off on 2026-12-28, PAD18, and proved, all ten about the patched copy, which is not proved equal to the unmodified code; header text changed after PAD12, hunks byte-identical (its status and its sentence on patch-induced premises) |

**Last check of the drafted issues:** `scripts/aeneas-issues.sh` with `nightly-2026.12.24-e70d34e`
(Charon `0.1.343`, Rust `nightly-2026-11-25`), 2026-12-29, for the Aeneas upgrade of 2026-12-29
(human decisions AU11–AU14), after the marker changes AU13a and AU13b, exit 0: of the 91 standalone
reproducers 90 STILL PRESENT and `meta-1` (`patch=none`) FIXED; Issue 6 of
`aeneas-elicitation-schema.md` and Issue 6 of `aeneas-meta.md` SKIPPED (no standalone reproducer);
the manual checks `content-2` (the same Charon pattern error, exit 101) and `elicit-1` (the
generated Lean byte-identical) unchanged. A run with `nightly-2026.12.08-0a8562f` the same day: exit
1, 89 STILL PRESENT, and `prompt-router-3` and `tool-router-9` ERROR (no pattern matched), since
their markers now record the symptom of the new bundle; every other reproducer but `meta-1` (FIXED
with the new bundle, STILL PRESENT with the old; Charon and Aeneas exit 0 with both) has the same
verdict and the same Charon and Aeneas exit codes under both bundles. Per hunk: keep for each of the
65 hunks of the per-hunk summary (08 E6, E7, E8, 09 M1, M2, M4, M5, M6, 10 T1, 11 L1, 12 C1, 13 P1,
14 C1, C2, 15 F1, 16 S1, S2, S3, 17 K1, 18 E1, R1, R2, V1, V2, 19 T1, 20 S1, S2, 21 T1, 22 S2, 23
H1, V2, 24 G1, 25 A, L, M, N1, N2, 26 A, L, 27 D, H, H1, J, K, L1, L2, M, S1, S2, T, V1, V2, W, 28
E1, S1, 29 C1, P1, U1 and 30 A, C, H, N, O, P, V); no retirement candidate. Before the marker
changes, the same day (exit 1): `meta-1` FIXED, so 09 M4 was named a retirement candidate, and
`prompt-router-3` and `tool-router-9` (both `patch=none`) ERROR: Charon 0.1.343 translates the
coroutine but still flags the LLBC with errors (three warnings instead of the two recorded ones,
among them the drop glue of the `async` block ignored), exit 0, and Aeneas still fails on the
`async` block (exit 1); the limit behind the `opaque` entries of `PromptRoute` and `ToolRoute` is
still present, only its symptom changed (AU13a: the markers now expect the new symptom). The
in-context trial of M4 (patch 09 with only M4 reverted, the Charon settings unchanged) shows it
still needed: Charon flags the LLBC with "reading the discriminant of an opaque enum" (`model.rs`
382, the `Deserialize` of `NumberOrString`, as `reqparams-1`), so the translation stops before
Aeneas, and Aeneas run on that LLBC fails on the derived `Deserialize` visitors and on
`serde_core::de::Unexpected` (the other reasons in the header of patch 09); M4 stays while
`serde_json` and `serde_core` are opaque (AU13b: the new reproducer `meta-7` names M4 for the first
of these reasons, `meta-1` is `patch=none`). Among the hunks a reproducer names, no retirement
candidate is confirmed. The deletion trials of step 8 for the 76 hunks that no reproducer names (the
61 of 2026-12-12 below, the two of patch 03, and 24 L1, L2, 27 B1, B2, F, A, N, G, 29 T1, M1, I1, D1
and 30 G), run on 2026-12-29 with this toolchain, record only (96 trials, each a hunk, a part or a
variant alone, as on 2026-12-12): no retirement candidate. Every trial rerun from 2026-12-12 reaches
the same stage with the same result (05 H3 stops in Charon with other coroutine messages; 04 H9, 06
H9b and 18 R3 now add five `ne`). Needed (the translation stops without them), besides the hunks the
paragraph below lists so: 03 1, 2 and 29 T1, M1, D1. Kept, the translation succeeding but the `lake
build` failing on externals without a model, besides those below: 27 B1, B2, F, A, N, G, 29 I1 and
30 G. 24 L1 and L2 stop in Charon (their `start_from` entries name the removed helpers); with the
helpers kept, unused, the translation, the build and the linkage check pass, as the async code they
restore is translated neither way, and the helpers, targets RT01 and RT02, would then no longer be
the code the SDK runs (as 05 H6k, whose linkage check now passes too). Records:
`../evidence/README.md`, "Aeneas upgrade of 2026-12-29" and "Hunk-deletion trials of 2026-12-29
(step 8, Aeneas nightly-2026.12.24-e70d34e)".

Before 2026-12-29: `scripts/aeneas-issues.sh` with `nightly-2026.12.08-0a8562f`
(Charon `0.1.338`, Rust `nightly-2026-11-25`), 2026-12-11, for the Aeneas upgrade of 2026-12-11
(human decisions AU5–AU8): all 47 standalone reproducers STILL PRESENT, Issue 6 of
`aeneas-elicitation-schema.md` and Issue 6 of `aeneas-meta.md` SKIPPED (no standalone reproducer).
Per hunk: keep for each of the 31 hunks of the per-hunk summary (08 E6, E7, E8, 09 M1, M2, M4, M5,
M6, 10 T1, 11 L1, 12 C1, 13 P1, 14 C1, C2, 15 F1, 16 S1, S2, S3, 17 K1, 18 E1, R1, R2, V1, V2, 19
T1, 20 S1, S2, 21 T1, 22 S2 and 23 H1, V2); no retirement candidate among them. Of the hunks no
reproducer names, patch 03 was re-measured by re-translating without it: both of its workarounds are
still needed (Aeneas "Unreachable" at `request_state.rs` lines 531:21-533:21 and "Arrow types are
not supported yet" with an internal error at lines 137:4-137:48, as in its header). The
hunk-deletion trials of step 8 that this upgrade deferred (human decision AU7) were run on
2026-12-12 with the same toolchain, record only (human decision AU10): 79 trials for the 61 hunks of
patches 04–07, 08 E1–E5, 09 M3, 17 D1, D2, 18 R3, 19 H1, 22 S1, S3, V1, J1, R1 and 23 H2, U1, E1,
S1, S2, Q1, V1, V3, A1–A3, O1–O3 (59 deletions of a whole hunk and 20 trials of a part or variant),
each tried alone: a whole hunk, a part of one, or a variant (a smaller form, or the hunk's other
changes with a function kept that a Charon `start_from` entry names); two whole-hunk trials (05 H1,
05 H6) with an adjustment of another hunk of the same patch so that the copy compiles. No retirement
candidate under step 8. Needed (the translation stops without it): 04 H1 (Charon, GATs of
hybrid-array), H2, H3, H5–H8; 05 H1–H5, H8, H9; 06 H1, H2, H4–H8, H10; 07 M1, M2, M4; 08 E3; 17 D1;
22 J1, R1, S1, V1; 23 H2, E1, S1, S2, Q1, A1, O2 (most of them the `Pattern` trait). The translation
succeeds without the hunk (or the part), but the hunk is kept: the `lake build` then fails on an
external without a model or on a name clash: 04 H4, H9 (decision of 2026-11-25); 05 H7, 06 H3
(`Url`); 06 H9 (`ToString`, `ne`); 07 M3 (`format!`, base64); 08 E1, E2, E4, E5; 09 M3; 17 D2; 18
R3; 19 H1; 23 U1, V1, V3, A2, A3, O1, O3; and the parts 05 H6f (`Iterator::filter`), 06 H5a
(`str::trim`), 06 H5b (`Result::or_else`); the `lake build` fails on Aeneas printing the char
literal `'\''` unescaped, M2's own reason: 07 M2q; Charon and Aeneas exit 0, but the script's target
check fails (two helper targets without a definition): 22 S3 (its two helper targets HS04c, HS04d
carry proofs; no models of the four iterator externals `Iterator::filter`, `max_by`, `Filter::next`,
`Option<&T>::cloned`) and 06 H8b (the two helpers carry proofs); 05 H6k (the async shell of H6)
builds, but the translated helper is then no longer called. 07 M1's `.copied()` is still needed in
context (Aeneas "Internal error" at `mcp_headers.rs` 67:7-67:50). The measured reasons of 06 H4, H5
and H8 supersede those of row 06 above and of the header of patch 06 (left unchanged by the lead
under the record-only scope of AU10): H4's `Host<&str>::clone` now translates, and H4 stays for the
fn-item and let-else errors; H5's `or_else` meets no fn-item limitation, and H5 stays for
`str::trim` and `Result::or_else`, which have no models, and for the `tracing` events; H8's closure
translates (its "nested borrows" retire-when is met), and H8 stays for `Pattern` (`strip_suffix`)
and for its two helper targets, which carry proofs. Per hunk, with the errors, their locations and
the differences from the header reasons: `../evidence/README.md`, "Hunk-deletion trials of
2026-12-12 (AU7)". A later retirement of any of these hunks is the human's call (human decision
AU10).

Before 2026-12-11: `scripts/aeneas-issues.sh` with `nightly-2026.11.28-b434e6e` (Charon `0.1.329`,
Rust `nightly-2026-11-25`), 2026-11-30 for sixteen reproducers and 2026-12-01 for the two of patch
14 and the two of `aeneas-completion.md`, and 2026-12-02 for the five of `aeneas-subscriptions.md`
and the five of `aeneas-initialization.md`: all thirty standalone reproducers STILL PRESENT
(`capabilities-1`, `capabilities-2`, `completion-1`, `completion-2` (run 2026-12-01), `content-1`,
`content-2`, `elicit-1`–`elicit-5`, `meta-1`–`meta-5`, `prompt-1`,
`subscriptions-1`–`subscriptions-5` (run 2026-12-02), `initialization-1`–`initialization-5` (run
2026-12-02), `task-1`, `task-2`, `tool-1`; of these, `elicit-1` and `content-2` are manual checks
(and `completion-1`, whose marker gained `check=manual` on 2026-12-01), `meta-3`, `task-2`,
`subscriptions-4`, `initialization-2`, `initialization-3`, `initialization-5` show alternative forms
not adopted, `initialization-4` the serde errors behind hunk D1 (`patch=none`), `content-2` the
Charon pattern limit behind the B30 start point and `completion-2` the error on a function that is
not a target, with `patch=none`); and 2026-12-04 for the two of `aeneas-reqparams.md`, `reqparams-1`
and `reqparams-2`, STILL PRESENT (keep 20 S1, S2); and 2026-12-05 for the two of
`aeneas-modelrest.md`, `modelrest-1` (`check=manual`; both patterns match) and `modelrest-2`
(`patch=none`, the `Extensions` limitation behind the Charon `opaque` entry), STILL PRESENT (keep 21
T1); and 2026-12-07 for the two of `aeneas-handler.md`, `handler-1` and `handler-2` (`patch=none`,
the `while` form of S3), STILL PRESENT (keep 22 S2); and 2026-12-09 for the two of
`aeneas-transport.md`, `transport-1` (`check=manual`; the pattern matches) and `transport-2`, STILL
PRESENT (keep 23 H1, V2); and 2026-12-10 for `transport-3` (`patch=none`, the loop of borrowed
slices behind `prim::slices` and `prim::essence_slices` of 23 S1, S2), STILL PRESENT, in a run of
all 47 standalone reproducers, all STILL PRESENT; Issue 6 of `aeneas-elicitation-schema.md` and
Issue 6 of `aeneas-meta.md` have no standalone reproducer (SKIPPED). Per hunk: keep for 08 E6, E7,
E8, 09 M1, M2, M4, M5, M6, 10 T1, 11 L1, 12 C1, 13 P1, 14 C1, C2, 15 F1, 16 S1, S2, S3, 17 K1, 18
E1, R1, R2, V1, V2, 19 T1, 20 S1, S2, 21 T1, 22 S2 and 23 H1, V2 (no retirement candidate; list
completed on 2026-12-11: the record of 2026-12-10 omitted the hunks of patches 18–20, which that
run's per-hunk summary lists).

With `nightly-2026.12.08-0a8562f` there is no retirement candidate under step 8 among the hunks a
reproducer names, the two hunks of patch 03, the hunks of patches 04–07 and the other hunks no
reproducer names (the trials of 2026-12-12, AU7, above); with this toolchain none of them retires
without a new model or dropping proved targets. Patches 03–07 have no issue file; their reproducers
were kept outside the repository, so an upgrade re-checks them by re-translating without the hunk;
so are the hunks no reproducer names (08 E1–E5, 09 M3, 17 D1, D2, 18 R3, 19 H1, 22 S1, S3, V1, J1,
R1; 23 H2, U1, E1, S1, S2, Q1, V1, V3, A1–A3, O1–O3, the `Pattern` trait and library gaps, measured
in the patch header). Patch 24 (2026-12-12, same toolchain): `scripts/aeneas-issues.sh router-1`
STILL PRESENT (keep 24 G1); its L1, L2 and the helper of G1 are named by no reproducer, as they work
around no Aeneas issue (Charon does not translate the async methods of the `Service` impl; measured
in the patch header). Patch 25 (2026-12-14, same toolchain): `scripts/aeneas-issues.sh tool-router-1
… tool-router-9` (exit 0) all nine STILL PRESENT (`tool-router-6` the loop form of L, not adopted,
and `tool-router-9` the coroutines behind the `opaque` entry of `ToolRoute`, both `patch=none`);
keep 25 N1, N2, A, L, M. Patch 26 (2026-12-15, same toolchain): `scripts/aeneas-issues.sh
prompt-router-1 prompt-router-2 prompt-router-3` (exit 0) all three STILL PRESENT (`prompt-router-3`
the coroutines behind the `opaque` entry of `PromptRoute`, `patch=none`); keep 26 A, L. Patch 27
(2026-12-17, same toolchain): `scripts/aeneas-issues.sh http-checks-1 … http-checks-4` (exit 0) all
four STILL PRESENT; keep 27 D, H1, V1, V2, S1, S2; B1 and B2 are named by no reproducer, as they
avoid external functions without a model, not an error (measured in the patch header). Its PH hunks
(2026-12-19, same toolchain): `scripts/aeneas-issues.sh http-checks-1 … http-checks-12` (exit 0) all
twelve STILL PRESENT; keep 27 J, T, W, M, H, K, L1, L2; F, A and N are named by no reproducer (no
error), nor G (the linkage check), nor are two PH08 forms of K (no standalone reproducer). Patch 28
(2026-12-21, same toolchain): `scripts/aeneas-issues.sh enterprise-1 enterprise-2 enterprise-3`
(exit 0) all three STILL PRESENT (`enterprise-3` the `while let` form of `all`, not adopted,
`patch=none`); keep 28 E1, S1; the `!=` part of E1 is named by no reproducer (the linkage check),
nor are the two `split` moves of S1 (the known `Pattern` gap B2). Patch 29 (2026-12-24, same
toolchain): `scripts/aeneas-issues.sh skill-catalog-1 skill-catalog-2 skill-catalog-3
skill-catalog-4` (exit 0) all four STILL PRESENT (`skill-catalog-1` the `map_or` form of P1, not
adopted); keep 29 P1, U1, C1; the `Pattern` moves of P1, T1 and M1 (B2), D1 (a function item, as
`subscriptions-5`), the `format!` of U1 and C1 (externals without a model) and I1 (the linkage
check) are named by no new reproducer. Patch 30 (2026-12-25, same toolchain, signed off by PAD12):
`scripts/aeneas-issues.sh param-headers-1 … param-headers-11` (exit 0) all eleven STILL PRESENT
(`param-headers-7` and `param-headers-10` alternative forms, not adopted, `patch=none`); keep 30 A,
C, H, N, O, P, V; G (externals without a model), the array-literal form of N (the linkage check),
the `prim` parts of P and A (library gaps), the loop form of H (as `transport-3`) and the `for`-loop
form of O (Lean monotonicity) are named by no reproducer.

### What each patch changes

Moved here from [`../../docs/TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md) ("Patches" and
"Trust items by area"), which keep a summary. Each patch header explains every hunk: the error
it avoids and why the computed values are unchanged. None is proved equivalent to the unpatched
code. Patches 03–30 add and change no test; patch 02 holds the boundary tests of patches 03, 06, 07,
08, 09, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29 and 30
(those of patch 03: the 12
tests of R09–R12 and R15), and of the `resource.rs` builders and their model (decision UD1) and the
`model/annotated.rs` builders and their chrono models (decisions AND3–AND5).

- **01** (rule D2): the `request_state_wire` refactor of `RequestStateCodec` and its
  byte-identity regression tests (non-test lines equal those of the original refactor commit
  `f8fb6a7`), reviewed and signed off; its equivalence with the unpatched code is tested
  (regression tests, about 2.9M differential `open` calls).
- **02** (test only, H3): 349 `#[cfg(test)]` boundary tests (34 for Phase 2 boundary cases no
  upstream test covers, 12 for R09–R12 and R15, 13 for the paths of patch 06, 5 for patch 07, 7 for
  patch 08, 10 for patch 09, 7 for patch 10, 3 for patch 11, 4 for the `resource.rs` builders
  U01–U19 and their model, decision UD1, 7 for patch 12 and the `content.rs` targets B01–B30 and
  their model, decision BD2, 3 for patch 13 and the `prompt.rs` targets P01–P14, decision PD1, and 6
  for patch 14 and the `capabilities.rs` targets J01–J47 and their models, decisions JD1, JD2, and
  bug H45, JS2, and 9 for patch 15 and the `model.rs` completion targets F01–F21 and its model,
  decision FD1, and 9 for patch 16 and the `model.rs` subscription targets Z01–Z13 and their models,
  decision ZD1, and 10 for patch 17 and the `model.rs` initialization targets I01–I35 and their
  models, decision ID1, and 12 for patch 18 and the `model.rs` sampling targets O01–O45 and their
  models, decisions OD1, OD2, and 6 for patch 19 and the `model.rs` tool-call targets D01–D11 and
  their models, DD tests, and 13 for patch 20 and the `model.rs` request/notification parameter
  builders RP01–RP43 and their models, decision RPD1, RP tests, and 14 for patch 21 and the second
  half of `model.rs` MH01–MH39 and its model, decision MHD1, MH tests, and 6 for the
  `model/annotated.rs` targets AN01–AN05 and their chrono models, no translation patch, decisions
  AND3–AND5, AN tests, and 15 for patch 22 and the `handler/server` targets HS01–HS15 and their
  models, decisions HSD1, HSD2, HS tests, and 51 for patch 23 and the `transport/` targets TR01–TR44
  and their models, decisions TRD1–TRD4, TR tests, and 4 for patch 24 and the `Router` results
  RT01–RT03, decisions RTD1, RTD2, RT tests, and 21 for patch 25 and the `ToolRouter` registration
  and visibility API TRR01–TRR17, decisions TRRD1–TRRD7, TRR tests, and 19 for patch 26 and the
  `PromptRouter` registration API PRR01–PRR12, decisions PRRD1–PRRD4, PRR tests, and 13 for patch 27
  and the `Host` and `Origin` checks HV01–HV11, decisions HVD1, HVD2, HV tests, signed off with
  patch 27, HVD6, and 7 for the PH hunks of patch 27 and the protocol-header checks PH01–PH11,
  decisions PHD1–PHD5, PHD7, PH tests, and 7 for patch 28 and the enterprise-managed checks
  EM01–EM04, decisions EMD1–EMD4, EM tests, signed off with patch 28, EMD12, and 9 for patch 29 and
  the skill-catalog helpers SC01–SC08, decisions SCD1, SCD4, SC tests, signed off with patch 29,
  SCD9, and 13 for patch 30 and the x-mcp-header annotation checks PA01–PA10, decisions PAD1, PAD2,
  PAD8, PAD10, PAD11, PA tests, signed off with patch 30, PAD12). It changes no translated item (the
  re-translation is byte-identical); 1179 library tests pass on the patched copy (with the features
  `auth-enterprise-managed`, EMD2, and `skills-fs`, SCD2).
- **03** (+6/−2 lines of `request_state.rs`; reviewed and signed off 2026-11-24): `let ttl =
  options.ttl;` before the `match` in `seal_at` (matching on a field read through a shared
  reference stops Aeneas with "Unreachable"; the value is `Copy`), and an explicit `match` in
  place of `.map_err(RequestStateError::Deserialization)` in `open_json_with` (Aeneas: "Arrow
  types are not supported yet"). With it, and with `serde_core` moved from `exclude` to
  `opaque`, `seal`, `seal_with`, `seal_at`, `with_rs1_signing`, `with_rs1_fallback`,
  `open_json`, `open_json_with` and `new_with_keyring` translate with real bodies. Same
  computation, covered by the existing tests and the boundary tests of patch 02.
- **04** (hunks H1–H9 on `model/skill.rs`; reviewed in 3 rounds, signed off 2026-11-25): the
  private module `prim` of twelve one-line wrappers of the original expressions (SHA-256, `str`
  patterns, percent-encoding, NFKC; opaque), and nine functions rewritten to use them or loops
  without an early return, keeping the computed values. Two patch-induced premises, unreachable
  in practice: H2/H4 collect the NFKC form into a `Vec<char>` (K13: `NfkcFits`, the length bound
  of `nfkc_spec`); `prim::split_slash`/`split_percent` (H5, H6) collect into a `Vec<String>`,
  panicking at `24 * parts > isize::MAX` (K13, K16: premise `hlen`; impossible on x86_64, where a
  `&str` has fewer than 2^57 bytes). K01–K04, K08–K12 and K17–K20 do not depend on it (linkage
  `ORIGINAL`).
- **05** (hunks H1–H9 on `transport/auth/metadata_resolver.rs` and `transport/auth.rs`): the
  module `prim` (`trim_end_dots`, `ends_with`, `contains`, `system_lookup`, `proxy_env_values`)
  and the newtype `Lookup(Arc<dyn Resolve>)`, both opaque; private helpers `with_base_url`,
  `proxy_host`, `allowed_addresses` split out of `with_lookup`, `with_proxy_hosts` and
  `resolve` (the pure parts, which are what is verified; the async shells are not); rewrites of
  `new`, `allowing_private_addresses`, `normalize_host`, `is_loopback_metadata_host`, and
  parameter renames in `literal_ip`/`allows_url`. The Charon `opaque` entry `url` is narrowed to
  `url::Url`. Backed by differential tests. N01 and N08 do not depend on it (linkage
  `ORIGINAL`).
- **06** (hunks prim, H1–H10 on `transport/auth.rs`): the opaque module `auth::prim` (string
  helpers, `str::trim`, the issuer-URL rewrite, and the four tracing events of
  `resolve_resource_metadata_url`, with their original `target`; their callsite metadata, module
  path and line, differs); the constant `CLOUD_METADATA_HOSTS` inlined; parameter renames (`url`
  shadows the crate in Lean); private helpers `is_allowed_disallowed_host`, `trim_root_slash`,
  `is_root_url`; and the checks of A08–A10 moved into helpers
  `check_authorization_response_issuer`, `check_authorization_metadata_issuer`,
  `check_resource_metadata_resource` (that of A10 takes the base URL). A08/A09 return a private
  `IssuerError` with the three `AuthError` variants and payloads they produce, because
  `AuthError` (a `Box<dyn Error>` field) cannot be translated; the one-line `validate_*`
  wrappers that map back to `AuthError`, or read `&self`, are unverified glue. `a != b` is
  written `!(a == b)` (with `#[allow(clippy::nonminimal_bool)]`), so that Aeneas does not
  regenerate every `PartialEq` instance. Backed by the patch-02 boundary tests (decision AD5)
  and the review differentials. Every A04–A10 target is `patch-06` (none `ORIGINAL`).
- **07** (hunks prim, M1–M4 on `transport/common/mcp_headers.rs`): the opaque module
  `mcp_headers::prim` (the control/non-ASCII test, `str` prefix/suffix helpers, the `format!` of
  the Base64 sentinel, `BASE64_STANDARD` encode/decode, each the original expression) and
  rewrites of `requires_base64` (G01), `is_tchar` (G02, the quote written `c ==
  char::from(b'\'')` because Aeneas prints `'\''` as invalid Lean), `encode_header_value` (G03)
  and `decode_header_value` (G04). Backed by the patch-02 boundary tests (decision GD3). Every G
  target is `patch-07`.
- **08** (hunks prim, E1–E8 on `model/elicitation_schema.rs`, decision XD1): the opaque module
  `elicitation_schema::prim` (`titles_mismatch_message`, the original `format!`; `sorted_keys`,
  the original `keys().cloned().collect()`), error literals built with `.to_owned()` instead of
  `.to_string()`, the `for` loops with an early return rewritten with `iter().all`, and the
  `zip`/`map`/`collect` chain of the enum `build`s replaced by a translated helper
  `const_titles`; it keeps every returned value. It changes X29, X32, X33, X35–X38, X40, X74 and
  X75; the other 65 elicitation targets are `ORIGINAL`. Not observable in returned values:
  `ElicitationSchemaBuilder::build` computes the key list before its check (one more allocation
  on the error path; in the model the list is `collectVec`, so the error path too needs `24 *
  len ≤ isize::MAX`, true of every Rust map), and the `one_of`/`any_of` vectors may get another
  capacity (visible only through `Vec::capacity`; capacity is not modelled). Backed by the
  patch-02 boundary tests (decision XD8).
- **09** (hunks prim, M1–M6 on `model/meta.rs`, decision YD2): the opaque module `meta::prim` (13
  one-line wrappers, each the original expression: the `Value::String` constructor,
  `Map::extend`, the serde decoders and encoders of `ProgressToken`, `ProtocolVersion` (decoding
  only), `Implementation`, `ClientCapabilities`, `LoggingLevel` and `RequestId`, with the
  `expect` messages unchanged); `get_str` written as a `match`; `to_string` written `to_owned`;
  `decode_value` and `insert_serialized` taking the decoder closure and the encoded value; and
  the key constants of `missing_required_keys` bound to locals; evaluation order and returned
  values kept. Backed by the patch-02 boundary tests and the translated-configuration probe
  [`../evidence/meta-probe/`](../evidence/meta-probe/) (decisions YD2, YD6). It changes all
  targets but Y01, Y09 and Y24 (`ORIGINAL`).
- **10** (hunk T1 on `model/task.rs`, decision QD2): the three error literals of
  `TryFrom<DetailedTaskWire> for DetailedTask` (Q09) come from an opaque module `task::prim`,
  each the original literal `.to_owned()` built only on `None` as before (Aeneas prints a `"`
  inside a string literal unescaped into Lean; draft issue in
  [`../issues/aeneas-task.md`](../issues/aeneas-task.md)), with
  `#[allow(clippy::redundant_closure)]` (function items in place of the closures hit an Aeneas
  name clash). Backed by the patch-02 boundary tests (decision QD2). It changes only Q09; the
  other 15 targets are `ORIGINAL`. The SDK type `rmcp::model::mrtr::InputRequest` is opaque
  (decision QD1; a Charon setting, not part of the patch).
- **11** (hunk L1 on `model/tool.rs`, decisions LD1, LD2): the
  `Value::Object` constructor of `Tool::schema_as_json_value` (L18) comes from an opaque module
  `tool::prim` (`object_value`, the original constructor on the moved map; Aeneas cannot build a
  variant of the external enum `serde_json::Value`, as hunks M2/M5 of patch 09; draft issue in
  [`../issues/aeneas-tool.md`](../issues/aeneas-tool.md)). Backed by the patch-02 boundary
  tests. It changes only L18; the other 17 targets are `ORIGINAL`. Its hunk applies only after
  patch 02 (its trailing context includes the blank line that patch 02's `tool.rs` hunk adds after
  `impl Tool`), so a change to that hunk requires regenerating patch 11.
- **12** (hunk C1 on `model/content.rs`, decisions BD1, BD2, 2026-11-30): the MIME type of
  `ContentBlock::embedded_text` (B21) is built with `"text/plain".to_owned()` instead of
  `.to_string()` (the blanket `ToString` over `Display` of `str` has no exact model, as for hunks
  E2–E5 of patch 08 and H9 of patch 06; `ToString` for `str` is specialised to `String::from`,
  which is `to_owned`; draft issue in [`../issues/aeneas-content.md`](../issues/aeneas-content.md)).
  No `prim` module and no `opaque` entry. Backed by the patch-02 boundary tests. It changes only
  B21; the other 29 targets are `ORIGINAL`. The start point of B30 (the impl for `()`) is the impl
  pattern `{impl rmcp::model::content::IntoContents for _}`, allowed by the `IMPL_MULTI` list of
  `scripts/aeneas-translate.sh` (a script setting, not part of the patch).
- **13** (hunk P1 on `model/prompt.rs`, human decision PD1, 2026-11-30): the
  description of `Prompt::new` (P01) and `Prompt::from_raw` (P02) is converted with
  `description.map(|d| d.into())` instead of `description.map(Into::into)` (Aeneas cannot
  translate the `FnOnce` impl of the trait-method item `Into::into`, related to hunk M1 of patch
  09 and the function-item clash that patch 10 avoids; draft issue in
  [`../issues/aeneas-prompt.md`](../issues/aeneas-prompt.md)). The closure captures nothing and
  calls the same `Into::into` of the caller's instance, once on `Some`, never on `None`. No
  `prim` module, no `opaque` entry and no new model. Backed by the patch-02 boundary tests. It
  changes only P01 and P02; the other 12 targets are `ORIGINAL`.
- **14** (hunks C1 and C2 on `model/capabilities.rs`, human decision JD1, 2026-12-01): in the two
  `enable_tasks` (J30 of `ServerCapabilitiesBuilder`, J44 of `ClientCapabilitiesBuilder`), the
  extension map is created with the closure `|| ExtensionCapabilities::new()` instead of the
  function item `ExtensionCapabilities::new` (Aeneas: "Arrow types are not supported yet"), with
  `#[allow(clippy::redundant_closure)]`, and the key is built with `to_owned` instead of
  `to_string` (no exact model of `ToString` for `str`, as hunk C1 of patch 12); draft issues in
  [`../issues/aeneas-capabilities.md`](../issues/aeneas-capabilities.md). The closure captures
  nothing and calls the same `BTreeMap::new` once, only on `None`. No `prim` module, no `opaque`
  entry. Backed by the patch-02 boundary tests. It changes only J30 and J44; the other 45 targets
  are `ORIGINAL` (their linkage through the widened `str` instances: human decision JD4). The six
  external models the targets reach are human decision JD2; the skills functions of
  `capabilities.rs` are not targets (JD3).
- **15** (hunk F1 and the module `prim` on `model.rs`, human decision FD1, 2026-12-01): the
  `format!` of the error message of `CompletionInfo::new` (F07) and `CompletionInfo::validate` (F12)
  moves, unchanged, into the opaque `model::prim::too_many_values_message(len, max)`, called with
  the same two arguments (`values.len()`, `Self::MAX_VALUES`) at the same point (only when the
  length exceeds 100); `core::fmt::Arguments` is `Unit` in the Aeneas library, so the formatted text
  has no exact model otherwise (as hunk E1 of patch 08 and `wrap_sentinel` of patch 07; draft issue
  in [`../issues/aeneas-completion.md`](../issues/aeneas-completion.md)). One `opaque` entry
  (`rmcp::model::prim`) and one exact model (the decimal text of `Display for usize`). Backed by the
  patch-02 boundary tests. It changes F07 and F12; F08 `with_all_values` and F09 `with_pagination`
  call F07, so their linkage is `patch-15` too; the other 17 targets are `ORIGINAL`.
  `CompletionContext::argument_names` (FD2) and the `RequestParamsMeta` impl of
  `CompleteRequestParams`, `meta` and `meta_mut` (FD3), are not targets (decisions of 2026-12-01).
- **16** (hunks S1–S3 on `model.rs`, human decision ZD1, 2026-12-02): S1 replaces the chain
  `requested.iter().filter(|uri| accepted.contains(uri)).cloned().collect()` of
  `SubscriptionFilter::intersection` (Z03) by a call of the new private associated function
  `accepted_uris`, a `for` loop over the slice that pushes a clone of each URI `accepted` contains;
  S2 iterates the three flag pairs of `SubscriptionFilter::is_subset_of` (Z04) with `iter()` and
  `|&(accepted, requested)|` instead of `into_iter()`, and writes `!(accepted == Some(true))` for
  `accepted != Some(true)`, with `#[allow(clippy::nonminimal_bool)]`; S3 replaces
  `Some(uris.into_iter().map(Into::into).collect())` of
  `SubscriptionFilterBuilder::resource_subscriptions` (Z09) by a `for` loop pushing `uri.into()`.
  The same items are visited, tested, cloned or converted in the same order; only the capacity of
  the built vectors may differ, which no target result exposes. The original S3 chain also calls
  `size_hint` of the caller's iterator (through `Map::size_hint`) once after the first item and
  whenever the vector is full, and reserves its lower bound plus one; the loop does not. The results
  are equal when the caller's iterator is finite, no impl, written outside the standard library, of
  an unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`,
  `TrustedRandomAccess`, `TrustedRandomAccessNoCoerce`, `TrustedStep`) applies to the caller's
  iterator or anything it is built from (the std impls, e.g. of `vec::IntoIter`, `array::IntoIter`,
  `Map`, `Take`, are allowed; ZD5c, amending ZD5b), and its `size_hint` returns, without side effect
  or panic, a lower bound not exceeding the remaining items (a `size_hint` that never returns makes
  the original hang while the loop returns; a larger bound can make the original panic with
  "capacity overflow" where the loop succeeds; an unbounded std iterator such as `repeat` makes it
  panic at once while the loop converts until memory runs out; a finite length whose vector would
  exceed `isize::MAX` bytes makes both fail, at different points, the original with "capacity
  overflow" before any item on the `TrustedLen` path or after the first item on the general path,
  `spec_from_iter_nested.rs` lines 24–30): the caller-code premise of Z09 (human decisions ZD2, ZD5,
  ZD5a, ZD5b, ZD5c, 2026-12-02). Std `TrustedLen` iterators take `spec_from_iter_nested.rs` lines
  46–63 (`size_hint().1` before any `next`, then `extend_trusted`, whose `for_each` is a `fold`;
  their `size_hint` is exact). Std iterators (e.g. `vec::IntoIter<T0>`, `binary_heap::IntoIter<T0>`
  and std adapters over them such as `Filter`, `Take`, `Skip`, `Enumerate`, `Zip`) reach
  `from_iter_in_place` (`in_place_collect.rs` lines 249–337, selected at lines 227–247) when the
  source item type `T0` and `String` meet the layout condition of `in_place_collectible` (lines
  168–190: the same alignment and, for a one-to-one chain, `T0` at least as large as `String`); it
  writes into the source buffer, does not allocate from `size_hint` (not exact for `Filter`), and
  calls `try_fold` (`collect_in_place`, lines 375–386) or, for a std `TrustedRandomAccessNoCoerce`
  chain such as `vec::IntoIter<T0>` with `T0: Copy` (`NonDrop`, `into_iter.rs` lines 579–593),
  `__iterator_get_unchecked` for the indices `0..len` (lines 389–413; `Map` applies the caller's
  `into` to each, `map.rs` lines 134–141), rust-src of `nightly-2026-11-25`. On each of these paths
  the caller's `into` is called once per item, in order, so they agree with the loop. An impl of one
  of these five traits written outside the standard library (possible on nightly, with `unsafe
  impl`) could pair an honest `size_hint` with a `fold` yielding other items than `next`, which
  `extend_trusted` would collect, or a `size` and `__iterator_get_unchecked` disagreeing with
  `next`, which the in-place path uses (`in_place_collect.rs` lines 389–413); it matters even when
  it is not on the caller's outer type, since std adapters inherit these impls from the iterators
  they wrap: `Map` and `Take` inherit `TrustedLen` (`map.rs` lines 194–199, `take.rs` line 263),
  `Zip` inherits `TrustedRandomAccessNoCoerce` and `InPlaceIterable`
  (`core/src/iter/adapters/zip.rs` lines 421–424 and 471), and `Range<A>` is `TrustedLen` for every
  `A: TrustedStep` (`core/src/iter/range.rs` line 1350; `TrustedStep` at
  `core/src/iter/traits/marker.rs` lines 116–118); so it is outside the premise (ZD5c). S1 is not
  affected: the size hint it reads is that of the std `Cloned<Filter<slice::Iter>>`, lower bound 0,
  with no side effect. Aeneas stops on `Iterator::cloned` and on the function item `Into::into`, and
  the `Iterator` instances it generates for `Filter`, `Map` and `array::IntoIter` have fields the
  library's `Iterator` structure lacks; `!=` adds `ne` to every `PartialEq` instance (draft issues
  in [`../issues/aeneas-subscriptions.md`](../issues/aeneas-subscriptions.md)). No `opaque` entry;
  five exact `Option` models (`filter`, `is_none_or`, `flatten`, `Clone`, `get_or_insert_default`).
  Backed by the patch-02 boundary tests. The other ten targets are `ORIGINAL`; the
  `RequestParamsMeta` impl of `SubscriptionsListenRequestParams` is not a target (scope Z01–Z13,
  human decision ZD3, 2026-12-02).
- **17** (hunks K1, D1, D2 on `model.rs`, human decision ID1, 2026-12-02): K1 replaces the
  `KNOWN_VERSIONS.iter().take_while(|version| version.as_str() <= max.as_str()).count()` of
  `ProtocolVersion::known_up_to` (I04) by `Self::count_known_up_to(max.as_str())`, a `while` loop in
  a new private helper whose state is the index and the `&str`, with the predicate in a second,
  loop-free helper `known_at_most(index, max)` (`index < len && KNOWN_VERSIONS[index].as_str() <=
  max`): the same versions are compared in the same order and the count stops at the same first
  `false`; `max.as_str()` (no side effect) is evaluated once instead of once per item. D1 and D2
  move the `serde_json::from_value(value.clone()).ok()` of `server_info_from_meta` and the
  `serde_json::to_value(server_info).expect(..)` of `set_server_info_on_meta`, unchanged, into the
  module `rmcp::model::prim` of patch 15 (`implementation_from_value`, `implementation_to_value`),
  called with the same arguments at the same points; the closure of D1 stays, with
  `#[allow(clippy::redundant_closure)]` (the function item breaks Aeneas). Aeneas reports an
  internal error on the `take_while` closure and fails on the derived `Deserialize` visitors;
  without D2 the generic `to_value` and the derived `Serialize` impls would need models that do not
  exist (draft issues in [`../issues/aeneas-initialization.md`](../issues/aeneas-initialization.md)).
  No new `opaque` entry; one new opaque outcome (`decodeImplementationOwned`) and the reused
  `encodeImplementation`. Backed by the patch-02 boundary tests. It changes I04 and, through the
  helpers, I16–I19 and I22; the other 29 targets are `ORIGINAL`. Through the same helpers it also
  changes RP26, RP27 `SubscriptionsListenResultMeta::{server_info, set_server_info}` of the
  request/notification parameter cycle, which have no hunk of their own (linkage `patch-17`, lead
  decision RPD4, 2026-12-04). Not targets (human decision ID4, 2026-12-02): the `RequestParamsMeta` impl of
  `InitializeRequestParams`, `Display` for `ProtocolVersion`, the derived, serde and schemars impls.
  The separate opaque decoder is human decision ID3, the linkage rule for the committed-only
  derived `Default` of `MetaObject` human decision ID2 (both 2026-12-02).
- **18** (hunks E1, V1, V2, R1, R2, R3 on `model.rs`
  and `lib.rs`): E1 replaces the `vec![item]` of `SamplingContent::iter` (O05) by `Vec::new()`
  and `push` (Aeneas aborts on the boxed array of a reference; capacity 4 instead of 1, not
  observable through the returned iterator). V1 moves the loop of
  `CreateMessageRequestParams::validate` (O34) over the messages into `validate_messages(&[_])`
  and its body into `validate_message`, calls `any` on `msg.content.iter()` instead of on a
  collected `Vec<&_>` (one more allocation per call) and writes `!(a == b)`; V2 moves the loops of
  the private balance check into `collect_pending`, `push_tool_use_ids` and
  `take_tool_result_ids` (same pushes, `contains`, `retain` and early return, in the same order),
  the `retain` closure with `!(a == b)`, and the two `format!` unchanged into the module
  `rmcp::model::prim` (`unmatched_tool_result_message`, `unbalanced_tool_use_message`). R1 gives the
  field `model` of `CreateMessageResult` the Lean name `model_id` (`#[aeneas::rename]`, with
  `#![feature(register_tool)]` and `#![register_tool(aeneas)]` in `lib.rs`: the patched copy then
  needs a nightly toolchain), R2 renames the parameters `model` of `new` and `with_model`, R3
  writes `!(a == b)` in `validate` (O45). Draft issues in
  [`../issues/aeneas-sampling.md`](../issues/aeneas-sampling.md). No new `opaque` entry; models
  for `Vec::retain` and the two messages (one new opaque predicate,
  `ExtModel.nonAsciiDebugEscaped`). It changes O05, O34 and O42–O45; the other 39 targets are
  `ORIGINAL` (human decisions OD1–OD7, 2026-12-03: OD1 the patch, R1's nightly-only patched copy
  accepted; OD2 the models and the opaque predicate; OD3 the linkage environment of
  `scripts/linkage/make_env.py`; OD4 not targets: `SamplingContent::{into_vec, is_empty, len,
  first}`, the `RequestParamsMeta` impl, the derived, serde and schemars impls, the `STOP_REASON_*`
  constants; OD5 the four f32 setters kept; OD6 impl patterns spelling type arguments; OD7 the
  stale `index` lines of patches 15–17 left).
- **19** (hunks H1 and T1 on `model.rs`): H1
  replaces the `value.to_string()` of `CallToolResult::{structured, structured_error}` (D04, D05)
  by `prim::value_to_string(&value)`, the same expression in the module `rmcp::model::prim` (the
  `Display` of the external `serde_json::Value` has no exact model; the wrapper has the exact
  model `ExtModel.jsonText`, the compact JSON text, with only a float's text opaque). T1 replaces
  the `match` of `CallToolResult::into_typed` (D07) on `(self.structured_content,
  &self.content.first())` by two early returns in the same order (`from_value` of a present
  structured content; `from_str` of the first block's text through a let chain) and builds the
  final `Value::Null` in `prim::null_value()` (Aeneas internal error on the `match`; fatal error on
  a variant of the opaque crate's enum). Draft issues in
  [`../issues/aeneas-toolcall.md`](../issues/aeneas-toolcall.md). No new `opaque` entry; models for
  the two wrappers and for `serde_json::{from_value, from_str}` (three new opaque constants:
  `ExtModel.f64JsonText`, `ExtModel.serdeJsonFromValue`, `ExtModel.serdeJsonFromStr`). It changes
  D04, D05 and D07; the other eight targets are `ORIGINAL` (human decisions DD1–DD4, 2026-12-04:
  DD1 the patch and scope D01–D11; DD2 the models and the three opaque constants; DD2a the
  24-byte bound `ExtModel.f64JsonTextMaxBytes` carried by the type of `ExtModel.f64JsonText`; DD3 not a target:
  the custom `Deserialize` of `CallToolResult` with `deserialize_present_value`, Charon stops on
  the derived `Deserialize` of `ContentBlock`; DD4 not targets: the `RequestParamsMeta` impl of
  `CallToolRequestParams` (as FD3), the derived `Default` of `CallToolRequestParams`, the serde,
  schemars and derived impls; lead decision DD5: the stale `index` lines of patches 15–18 left, as
  OD7).
- **20** (hunks S1 and S2 on `model.rs`): S1 replaces the `subscription_id.into_json_value()` of
  `SubscriptionsListenResultMeta::{new, set_subscription_id}` (RP23, RP25) by
  `prim::request_id_to_value(subscription_id)`, the same call in the module `rmcp::model::prim`
  (`into_json_value` builds `Value::Number`/`Value::String` of the opaque crate: Aeneas fatal
  error). S2 replaces the closure body `RequestId::deserialize(value).ok()` of
  `SubscriptionsListenResultMeta::subscription_id` (RP24) by `prim::request_id_from_value(value)`,
  the same expression in prim, keeping the closure with `#[allow(clippy::redundant_closure)]` (the
  local `Deserialize` of `NumberOrString` matches on the opaque `Value`: Charon error). The prim
  `use` line gains `Deserialize` and `RequestId`. Draft issues in
  [`../issues/aeneas-reqparams.md`](../issues/aeneas-reqparams.md). No new `opaque` entry and no
  new opaque constant: the two wrappers reuse the reviewed `NumberOrString` codecs of patch 09
  (`ExtModel.encodeNumberOrString`, `ExtModel.decodeNumberOrString`). It changes RP23–RP25 and,
  through RP23, RP29 `SubscriptionsListenResult::complete`; RP26, RP27 go through patch 17; the
  other 37 targets are `ORIGINAL` (human decisions RPD1–RPD3, 2026-12-04: RPD1 the patch and the
  models; RPD2 the scope RP01–RP43, with the three `Default` impls generated by
  `paginated_result!` and without the `Deref`/`DerefMut` of `SubscriptionsListenResultMeta`; RPD3
  not targets: the `RequestParamsMeta` impls (as FD3), the custom `Deserialize`, the `JsonSchema`,
  `Deref` and `DerefMut` impls of `SubscriptionsListenResultMeta`, the derived, serde and schemars
  impls, `ListToolsResult` and `ListSkillsResult` deferred to the second half of `model.rs`; lead
  decision RPD4: RP26, RP27 linkage `patch-17`).
- **21** (hunk T1 on `model.rs`): T1 replaces the `result_type.take_if(|result_type|
  result_type.is_complete())` of `ServerResult::strip_result_type_for_legacy_peer` (MH36) by `if
  result_type.as_ref().is_some_and(|result_type| result_type.is_complete()) { result_type.take(); }`
  (a closure over `&mut T` used as `FnOnce(&mut T) -> bool` gets an ill-typed `FnOnce` instance in
  the Lean output, and `Option::take_if` has no model; the predicate takes `&self`, so the test on
  `as_ref()` and the following `take()` compute what `take_if` computes). Draft issues in
  [`../issues/aeneas-modelrest.md`](../issues/aeneas-modelrest.md). No `prim` function, no new
  `opaque` entry for the patch; the Charon `opaque` entry of the type `Extensions` (MH32, MH38,
  MH39; human decision MHD2) and the exact model of `Option::get_or_insert` (MH37, MHD3) are not
  part of it. It changes MH36 only; MH33 goes through patch 18 (lead decision MHD5); the other 37
  targets are `ORIGINAL` (human decisions MHD1–MHD4, 2026-12-05: MHD1 the patch and the scope
  MH01–MH39; MHD2 `Extensions` opaque; MHD3 the `get_or_insert` model, the `Deref`/`DerefMut` of
  `TaskStatusNotificationParams` not targets; MHD4 not targets: the `RequestParamsMeta` impls (as
  FD3), the `ts_union!` `From` impls, the derived, serde and schemars impls; lead decision MHD6:
  the `const_string!` marker types and their impls not covered).
- **22** (hunks R1, V1, J1, S1–S3 on `handler/server/router/tool.rs`,
  `handler/server/tool_name_validation.rs`, `model.rs` and `service/server.rs`; reviewed in three
  translation rounds, signed off by the human 2026-12-08): R1 replaces the
  `error.message.starts_with(PREFIX)` of `into_tool_argument_error` (HS15) by
  `prim::starts_with(&error.message, PREFIX)`, the same call in a new module `router::tool::prim`
  (`Pattern` trait). V1 moves the `format!` of the too-long message, the six `char`-pattern tests,
  the `HashSet` collection and `format!` of the invalid-characters warning (as
  `invalid_chars_message`, `None` where the original `if` is not taken) and the body of
  `issue_tool_name_warning` (its five `tracing::warn!` with the explicit target
  `rmcp::handler::server::tool_name_validation`, the target they had) into a new module
  `tool_name_validation::prim`, and uses `to_owned` instead of `to_string` for the literals (HS01,
  HS02). J1 moves the `json!` of `ErrorData::unsupported_protocol_version` (HS05) into
  `model::prim`. S1 moves the two `tracing` events of `negotiate_protocol_version` (HS04) into a new
  module `service::server::prim`, with the explicit target `rmcp::service::server`. S2 moves the
  fallback `if` into the new function `fallback_version` (HS04a; nested borrows). S3 replaces the
  `filter(..).max_by(..).cloned()` of `newest_version_with_initialize` (HS04b) by the early-return
  recursion `newest_index_with_initialize` (HS04c, translated with `partial_fixpoint`) over
  `is_newer_with_initialize` (HS04d), which keeps the last of equal maxima as `max_by` does; in a
  debug build it takes one stack frame per element (about 96 bytes, measured on aarch64-apple-darwin
  in 2 MiB and 8 MiB threads; 80 bytes on x86_64-unknown-linux-gnu in a reviewer's replica), where
  the chain uses constant stack. No patch-induced premise: the stack depth is a stated exception
  (the model has no stack, the abort is not modelled, and the HS04 statements and those of the
  helpers HS04a–HS04c take no length premise; HSD5a, 2026-12-08, replacing the premise of HSD5). The
  panic of `RandomState::new` in `invalid_chars_message` on a failing operating-system random source
  is exception (N) for HS01 and HS02 (accepted by the human 2026-12-08). The events keep their
  target, their other callsite metadata (module path, line, name, identity) changes (HSD6); J1, S2
  and V1 drop `requested`, `preferred_fallback`, the two `HashSet`s and the `Vec<String>` of quoted
  characters earlier than upstream (memory only, not modelled); the three event functions are
  modelled as `ok ()`. Draft issues in [`../issues/aeneas-handler.md`](../issues/aeneas-handler.md).
  Three new `opaque` entries (the three new prim modules) and two new opaque constants,
  `ExtModel.toolNameInvalidCharsMessage` (one text per name, while Rust's text can vary between
  calls, HSD8) and `ExtModel.unsupportedProtocolVersionData`, under the no-content rule (41 in all;
  HSD3). It changes HS01, HS02, HS04, HS05 and HS15; HS03 and HS06–HS14 are `ORIGINAL` (human
  decisions HSD1–HSD8, 2026-12-07: HSD1 scope B, the targets; not covered: `Router`, `ToolRouter`,
  `PromptRouter`, the contexts, the schema caches, the generic `IntoCallToolResult` for `T:
  IntoContents`; HSD2 the patch; HSD5a, 2026-12-08, the stack depth a stated exception).
- **23** (hunks H1, H2, U1, E1, S1, S2, Q1, V1–V3, A1–A3, O1–O3 on
  `transport/common/http_header.rs`, `transport/common/server_side_http.rs`,
  `transport/streamable_http_server/session/local.rs` and
  `transport/streamable_http_server/tower.rs`; reviewed in translation review rounds 1–4 and a
  follow-up review (on the original tree), rebuilt from transcripts and reviewed in round 6, round
  7, a follow-up review of the round-7 fixes and a final delta check (2026-12-09/10); signed off by
  the spec owner on 2026-12-10 (TRD10)): four new private modules `prim` hold the original `str`
  pattern calls (`find`, `strip_prefix`, `split_once`, `trim`, `trim_matches`, `strip_suffix`; H2,
  E1, Q1, A1, A2, O1, O2), the `Display` of a `HeaderName` (H1), `Uuid::new_v4().to_string()` (U1),
  the `format!`, `HeaderMap::get` and the two boxed `Full` bodies of
  `validate_protocol_version_header` (V1–V3). They also hold six new functions of S1 and S2 that are
  not upstream expressions (`char_at`, `slices`, `accept_count`, `accept_value`, `essence_slices`,
  `trim_start`). H1 iterates the four elements of `RESERVED_HEADERS` as a local array. S1 rewrites
  `split_unquoted` (TR12) as `split_unquoted_ranges` (TR12a), a loop over the chars that threads the
  two flags of the original closure through `unquoted_step` (TR12b) and records byte ranges, whose
  slices it returns through a `Vec`; S2 rewrites the iterator chain of `accepted_media_types` (TR13)
  as loops over the `Accept` values (`push_accepted_essences`, `accepted_essence_range`,
  `parameter_is_acceptable`, TR13a–TR13c) that collect the byte ranges of the accepted essences. A3
  and O3 fold the `filter_map` closure of `host_is_allowed` and `origin_is_allowed` into the `any`
  closure. Q1 writes `!(whole == "0")` with `#[allow(clippy::nonminimal_bool)]`; two narrow
  `dead_code` allows keep clippy unchanged (the `http_header.rs` prim, whose callers are unused
  under the translated features, and `split_unquoted` and `prim::slices`, which only tests call
  after S2). Two patch-induced premises from one bound, unreachable in practice (TRD12):
  `prim::slices` and `prim::essence_slices` collect into a `Vec<&str>`, panicking at
  `16 * pieces > isize::MAX` where upstream's lazy `split` and chain do not (TR12: premise (F);
  TR13: `AcceptFits` clause (1); at least 2^59 pieces or kept essences). Stated exceptions: the
  eager evaluation of S1 and S2 (time; the memory of the two collected `Vec`s is modelled by the
  size bound of `ExtModel.collectVec`, TRD12, TRD26), the panic of `Uuid::new_v4` on a failing
  random source and the single opaque `uuidRandomBits` (the same session id on every call in the
  model; that Rust's ids differ, and that each of their 122 random bits varies, is checked only by
  the patch-02 tests `tr_session_id_distinct_values` and `tr_session_id_random_bits_vary`). Four new
  `opaque` entries (the four prim modules) and twelve new `opaque` declarations (the URI parser,
  `textBody`, `uuidRandomBits` and four carriers; 53 in all). It changes TR01–TR03, TR08, TR11–TR14
  and TR20–TR26 (TR21 through TR20); TR04–TR07, TR09, TR10, TR19, TR30–TR38, TR43 and TR44 are
  `ORIGINAL` (human decisions of 2026-12-08/09: scope M, the targets; HTTP bodies opaque; URI and
  Authority parsing opaque, the latter exact since 2026-12-17, HVD3, HVD6; an exact
  `from_utf8_lossy`; not covered: the request `_meta` through `Extensions`, the other tower
  validators, the `mcp_headers` additions, the client worker helpers, SSE reconnection and replay).
  Draft issues in [`../issues/aeneas-transport.md`](../issues/aeneas-transport.md).
- **24** (hunks L1, L2, G1 on `handler/server/router.rs`; RTD1, 2026-12-12: scope A (a patch with
  hunks L1, L2, G1); signed off on 2026-12-13, RTD4): L1 and L2 move the `ListToolsResult { tools,
  ..Default::default() }` and `ListPromptsResult { prompts, ..Default::default() }` results of the
  `tools/list` and `prompts/list` arms of the async `Router::handle_request`, unchanged, into the
  private functions `list_tools_result` (RT01) and `list_prompts_result` (RT02), which the arms call
  with the same `list_all()` vector inside the same `Ok`; G1 moves the statement of `get_info` after
  the handler's `get_info` into the private `mark_tools_list_changed` (RT03), which takes the
  handler's value and returns it, with the function item `Default::default` written as the closure
  `|| crate::model::ToolsCapability::default()` and `#[allow(clippy::redundant_closure)]` (Aeneas:
  "Arrow types are not supported yet"; draft issue in
  [`../issues/aeneas-router.md`](../issues/aeneas-router.md)). The closure captures nothing and
  calls the same derived `Default` once, only on `None`. No `prim` module, no `opaque` entry, no new
  model: the translation reaches the `Default` of `ListToolsResult` (MH10) and `ListPromptsResult`
  (RP32), the derived `Default` of `ToolsCapability` and the reviewed `Option::get_or_insert_with`
  model (JD2). Backed by the patch-02 RT tests, which use only the upstream API and pass with and
  without the patch; they also pin that the Router's two arms do not strip `result_type` for a peer
  on a version older than 2026-07-28 and do not fill the cache hints for a 2026-07-28 peer, in
  fourteen request contexts, thirteen of which arise under `serve_server` (including inline requests
  the handler rejects, and 2026-07-28 through peer info, which the handshake never leaves stored
  but a later `initialize` in the session stores as given) and one, no version, only under
  `serve_directly` (RTD2; the observations for the owner are in
  [`../evidence/README.md`](../evidence/README.md), patch 24, RTD3). All three targets are new
  functions of the patch (linkage `patch-24`); not covered: `Router`, `ToolRouter`, `PromptRouter`
  themselves and the other `Router` methods.
- **25** (hunks N1, N2, A, L, M on `handler/server/router/tool.rs`; human decisions TRRD1–TRRD8 of
  2026-12-14; reviewed and signed off on 2026-12-14, TRRD9; the statements TRR01–TRR17, TRR07a
  signed off on 2026-12-14, TRRD16, and proved): N1 moves the notifier trait object `Arc<dyn Fn() +
  Send + Sync>` of `ToolRouter`, unchanged, into the newtype `prim::Notifier` (built by
  `prim::notifier(f)`, the original `Arc::new(f)`); N2 makes `notify_if_visible` take `&mut self`
  and call the callback through `prim::notify` (`(notifier.0)()`, the original call); A reads the
  field `attr` of a `ToolRoute` through `prim::tool_attr` (`&route.attr`) in `ToolRoute::name`,
  `add_route` and `get` (whose `Option::map` becomes the equivalent `match`); L moves `list_all`'s
  chain `values().filter(..).map(..).collect()` unchanged into `prim::visible_tools` (the sort stays
  in `list_all`); M moves `merge`'s `disabled.extend(other.disabled)` unchanged into
  `prim::extend_names`. One new Charon `opaque` entry, the type `ToolRoute` (TRRD2; its field `call`
  reaches the async service layer); the module `prim` is opaque since patch 22. Models
  (TRRD2–TRRD6): `ToolRoute` abstract over `ExtModel.ToolRouteCarrier` with the opaque projection
  `ExtModel.toolAttr`; `prim::Notifier` a ghost call counter (`notifier` 0, `notify` plus one);
  `slice::sort_by` a stable insertion sort, exact for a total-preorder comparator; `Cow`'s `Borrow`,
  `Ord` and `Hash` (and the `Cow` models `Deref::deref` and `PartialEq<Cow>::eq` widened to `Type
  _`, human decision TRRD6); `HashMap::into_values`, `IntoValues::next`, `HashMap::remove`;
  `HashSet::new`, `contains`, `remove`; `visible_tools` and `extend_names` exact up to the order of
  the association lists (and, for `visible_tools`, up to the recursive clone of each `Tool`; clones
  and drops of caller data are not modelled: TRUSTED_BASE, bullet "`ToolRouter` registration and
  visibility", item (6)). Two new `opaque` constants (55 in all). No patch-induced premise. Backed
  by the 21 `trr_` tests of patch 02 (12 of them count the notifier's calls per operation with an
  `AtomicUsize`, TRRD3; together they pin `list_all`, `get`, `has_route`, `is_disabled`, H70's
  replacement, H85's missing notifications, and H87's (O1) re-keying by `merge` and listing of equal
  names), which use only the public API, the pub fields and `ToolRoute::attr` and pass with and
  without the patch; 30 mutants, all killed (27 of the lines the patch adds or of the
  functions it changes, 3 in `remove_route` and `disable_route` code it does not change)
  (`../evidence/README.md`, "`ToolRouter` externals"). All eighteen targets have linkage `patch-25`;
  not covered (TRRD1): `IntoIterator::into_iter` (its `IntoValues` instance hits `subscriptions-2`),
  the `WithToolAttr` builders (Charon errors through their bounds), `with_route`, `with_sync_tool`,
  `with_async_tool`, `bind_peer_notifier`, `deferred_peer_notifier`, `call`, `Clone` and `Debug` of
  `ToolRouter`. Draft issues in
  [`../issues/aeneas-tool-router.md`](../issues/aeneas-tool-router.md).
- **26** (hunks A, L on `handler/server/router/prompt.rs`; human decisions PRRD1–PRRD3 of
  2026-12-15; signed off on 2026-12-16, PRRD4; the statements PRR01–PRR12 signed off, PRRD8, and
  proved on 2026-12-16): A reads the field `attr` of a `PromptRoute` through `prim::prompt_attr`
  (`&route.attr`) in `PromptRoute::name` and `add_route`; L moves `list_all`'s chain
  `values().map(..).collect()` unchanged into `prim::all_prompts` (the sort stays in `list_all`).
  Two new Charon `opaque` entries: the module `prim` (new) and the type `PromptRoute` (PRRD2; its
  field `get` reaches the async service layer). Models (PRRD2, PRRD5): `PromptRoute` abstract over
  `ExtModel.PromptRouteCarrier` with the opaque projection `ExtModel.promptAttr`; `From<String> for
  Cow<str>` (`Cow::Owned`); `prompt_attr` exact for the abstract type; `all_prompts` exact up to the
  order of the association list and the clone of each `Prompt`; the other externals are earlier
  models. Two new `opaque` constants (57 in all). No patch-induced premise. Backed by the 19 `prr_`
  tests of patch 02 (they pin `list_all`'s byte order, stability and whole `Prompt`, empty values
  included, the name and not the title as key, name and sort key, the replacement of a route of the
  same name, the right operand of `merge`, `+` and `+=` winning, the unvalidated and untrimmed
  names, `Cow::Owned` keys, exact lookups and removal, and, through the pub field `map`, the key
  against the attr name, removal by key and `merge`'s re-keying; observations O1–O11,
  `../evidence/README.md`, patch 26; the eleventh test and several checks are AI-drafted reviewer
  proposals adopted in the fix round of translation review round 1, the last eight tests those of
  round 2), which use only the public API, the pub field `map` and `PromptRoute::attr` and pass with
  and without the patch. Mutation check: 75 mutants run, 66 distinct (the 26 of the translation
  stage and the reviewers' sets of rounds 1 and 2), all killed, none equivalent (13 further mutants
  tried in round 3 survive: `../evidence/README.md`); `list_all` with `sort_unstable_by` (round-1
  M9) is killed by a test that compares `list_all` with the stable sort of a second iteration of the
  pub `map`, which relies on two iterations of an unchanged std `HashMap` yielding the same order
  (true for the pinned std, not a documented guarantee); under the order rule no Lean statement uses
  the order of prompts of equal names (`../evidence/README.md`, "`PromptRouter` externals"). PRR03,
  PRR04, PRR07–PRR11 have linkage `patch-26`; PRR01, PRR02, PRR05, PRR06 and PRR12 are `ORIGINAL`
  (no hunk touches them; with `PromptRoute` in `SDK_OPAQUE` and its block the third of
  `SDK_EXTERNAL`). Not adopted: hunk C (`Clone` of `PromptRoute` through a `prim` function),
  measured: it builds, but `HashMap::clone` emits `alloc.borrow.Cow.Insts.CoreCloneClone`, which the
  linkage check refuses as shadowing (XD2 not widened). Not covered (PRRD1): `PromptRoute::new`,
  `new_dyn`, the `IntoPromptRoute` impls of `(P, H)` and of the `#[prompt]` adapter,
  `IntoIterator::into_iter` (`subscriptions-2`), `Clone` of `PromptRouter` and of `PromptRoute`, the
  async `get_prompt`, `Debug`. Draft issues in
  [`../issues/aeneas-prompt-router.md`](../issues/aeneas-prompt-router.md).
- **27** (hunks D, B1, B2, H1, V1, V2, S1, S2 on `transport/streamable_http_server/tower.rs`; human
  decisions HVD1 and HVD2 of 2026-12-17; signed off on 2026-12-17, HVD6): D gives the public field
  `session_store` of `StreamableHttpServerConfig` the type `Option<prim::SharedSessionStore>`, a
  newtype of the original `Arc<dyn SessionStore>` with `Clone`, `Deref`, `Debug` and `From`; B1 and
  B2 build the bodies of `bad_request_response` and `forbidden_response` with `prim::text_body` of
  patch 23; H1 and V2 read the `Host` and `Origin` values through `prim::get_header` of patch 23
  (`HeaderMap::get` with the key `"host"` or `"origin"` in place of the constant `HOST` or `ORIGIN`;
  the patch header argues that both read the same value); H1, V1 and V2 move seven `tracing` events
  into `prim::warn_*` functions with the original target; S1 and S2 write the chains
  `into_iter().map(Into::into).collect()` of `with_allowed_hosts` and `with_allowed_origins` as
  loops; as hunk S3 of patch 16, the loops agree with upstream's `collect` only under the Rust-level
  iterator condition of decisions ZD5–ZD5c (stated in HV07 and HV09, HVD8): `collect` also calls the
  iterator's `size_hint` and may consume it through `fold` or `try_fold`. The module `prim` is that
  of patch 23 (no new Charon `opaque` entry). **Hunk D changes a public type, in the translated copy
  only:** code that assigns `Some(arc)` needs `Some(arc.into())` there, and the integration tests
  `test_streamable_http_event_store` and `test_streamable_http_session_store` do not compile on the
  copy as they are. Models (HVD2): `CancellationToken` and `prim::SharedSessionStore` abstract over
  carriers, the opaque constant `ExtModel.newCancellationToken`, fourteen further functions and
  constants, exact except `Builder::header` (the error `MaxSizeReached`, a stated exception) and the
  seven events (`ok ()`). Three new `opaque` constants. No patch-induced premise (the statements of
  HV01–HV11, HVD8, have none). Backed by the 13 `hv_` tests of patch 02, which pass with and without
  the patch; 98 mutants, all killed in one run, and seven more from the follow-up review, killed in
  a separate run. All eleven targets have linkage `patch-27`. Observations O1–O13,
  `../evidence/README.md`, patch 27. Draft issues in
  [`../issues/aeneas-http-checks.md`](../issues/aeneas-http-checks.md). **Signed off** on
  2026-12-19, PHD15 (human decisions PHD1–PHD4 of 2026-12-18, PHD5 and PHD7 of 2026-12-19): the PH
  hunks for the protocol-header checks PH01–PH11, on `tower.rs` and one line of `service.rs`. J
  moves the serialization of the error body of the three JSON-RPC responses into
  `prim::jsonrpc_error_body`; T moves the tail of `validate_standard_headers`
  (`serde_json::to_value`, the `tools/call` schema lookup, `mcp_headers::validate_request_headers`)
  into `prim::body_headers_check`; W moves the `tracing` event of PH01 into
  `prim::warn_init_version_mismatch`; F moves three `format!` into `prim`; M reads the `_meta`
  through `prim::request_meta`; H reads `MCP-Protocol-Version` through `prim::get_header` of patch
  23 and the new `prim::contains_header`, writes two `and_then` closures as `match` and moves the
  header fallback of `is_legacy_request` into `prim::header_protocol_version`; K adds the private
  helpers `is_initialize_request`, `is_discover_request`, `request_of`, `initialize_version`,
  `standard_headers_request_id` and `validate_initialize_method_header`; A reads at most the first
  two `Mcp-Method` values (as the original's two `next`) into a `Vec` through `prim::header_values`
  (`take(2)`, PHD7) and compares through `prim::is_initialize_value`; N builds the 405 body with
  `prim::static_text_body` of patch 23; L1 and L2 pass closures for two function items; G (added at
  the translation stage, PHD5) writes the two `!=` of `&str` in PH01 and PH02 as `!a.eq(b)`, as 06
  H9 and 16 S2, so that no `PartialEq` instance gains the field `ne` and the linkage check passes.
  `#[allow(clippy::redundant_closure, reason = "..")]` on the two `let` statements of
  `is_legacy_request` whose closures call a function (PHD3, PHD9). Models (PHD2): four `opaque`
  constants (`extensionsRequestMeta`, `jsonRpcErrorBody`, `toolsCallName`,
  `standardHeadersOutcome`), the `Arc::clone`, `ALLOW`, `METHOD_NOT_ALLOWED` and the twelve PH
  `prim` functions; PH11 is exact for its gate and `initialize` branch only. No patch-induced
  premise (the statements PH01–PH11 and PHC1–PHC6, signed off on 2026-12-20, PHD24, have none).
  Backed by the 7 `ph_*` tests of patch 02, which pass with and without the patch; 136 mutants
  ([`../evidence/ph-mutants/`](../evidence/ph-mutants/README.md)), 133 killed, 3 equivalent. All
  eleven targets have linkage `patch-27`. Observations O1–O22, `../evidence/README.md`,
  "Protocol-header check externals" (classified, PHD13, PHD28: bugs H97–H99, the rest recorded
  behaviours).
- **28** (hunks E1 and S1 on `transport/auth/enterprise.rs`; human decisions EMD1–EMD4 of
  2026-12-21, accepted for translation review, and EMD5 of 2026-12-22; signed off on 2026-12-22,
  EMD12): E1 writes the three nested patterns `Some(Host::Domain(host))`, `Some(Host::Ipv4(ip))`,
  `Some(Host::Ipv6(ip))` of the `match` on `url.host()` in `validate_endpoint` as one arm
  `Some(host) => match host { .. }` with the same bodies, and `url.scheme() != "https"` as
  `!url.scheme().eq("https")`, as patch 27 hunk G, with no `allow` attribute (EMD5); S1 moves the
  two `scope.split(' ')` expressions and `scopes.iter().all(|s| is_scope_token(s))` of `parse_scope`
  unchanged into the new private module `prim` (`split_space_set`, `split_space_count`,
  `all_scope_tokens`; a new Charon `opaque` entry, EMD4). Models (EMD4): two `opaque` constants
  (`urlUsername`, `urlPassword`), exact models of `PartialEq<[U; N]>` for `&[T]`, `Vec::as_slice`,
  `HashSet::len` and the three `prim` functions (`all_scope_tokens` through the restated
  `ExtModel.isScopeToken`, whose agreement with the translated `is_scope_token` is proved, model law
  `is_scope_token_eq_isScopeToken`, EMD6). No patch-induced premise (the statements EM01–EM04 and
  EMC1–EMC6, signed off on 2026-12-23, EMD16, have none; the case hypotheses of EMC1, EMC2 and EMC5
  select inputs, EMD13). Backed by the 7 `em_*` tests of patch 02 (EMD10), which pass with and
  without the patch; 70 mutants ([`../evidence/em-mutants/`](../evidence/em-mutants/README.md)), 64
  killed, 6 equivalent. EM01 and EM03 have linkage `patch-28`, EM02 and EM04 `ORIGINAL` (certified
  by `scripts/check-original-linkage.sh`, locally and on GitHub CI). Observations O1–O25,
  `../evidence/README.md`, "Enterprise-managed checks" (classified, EMD17: O1–O5, O8–O15 and O25
  recorded behaviours, O6, O7 and O16–O24 neutral facts, no bug; EMD9, EMD11). Draft issues in
  [`../issues/aeneas-enterprise.md`](../issues/aeneas-enterprise.md).
- **29** (hunks P1, U1, T1, M1, I1, C1 and D1 on `handler/server/skill_catalog.rs`; human decisions
  SCD1–SCD4 of 2026-12-23, accepted for translation review, and SCD5, SCD6 of 2026-12-24; signed off
  on 2026-12-24, SCD9): a new private module `prim` holds original expressions of the file
  unchanged: `path.rsplit_once('/')` of `parent` and `file_name` (P1, the `map_or` written as a
  `match` with the same arms), `rsplit_once('.')` of `mime_type_of` (M1), `starts_with("text/")` of
  `is_textual` (T1), `String::from(URI_SCHEME)` and `format!("%{byte:02X}")` of `uri_of` (U1),
  and the `find`, the count and `u64` sum of the `File` entries and the two `format!` of
  `check_walked` (C1), nine functions (`rsplit_once_slash`, `rsplit_once_dot`, `starts_with`,
  `uri_scheme`, `percent_byte`, `first_unsupported`, `file_count_and_bytes`,
  `unsupported_message`, `over_limit_message`; a new Charon `opaque` entry, SCD4, SCD6); U1 also
  writes the loop `for byte in path.bytes()` as `for &byte in path.as_bytes()` and `byte as char`
  as `char::from(byte)`; I1 writes `entry.kind != Kind::Directory` in `is_manifest` as
  `!entry.kind.eq(&Kind::Directory)`, as patch 27 hunk G, with no `allow` attribute; D1 writes
  `file.mime_type.map(Into::into)` of `directory_child` as `file.mime_type.map(|m| m.into())`
  (SCD5, as patch 13 hunk P1). Models (SCD4, SCD6): nine exact models of the `prim` functions
  (`FunsExternal.lean`; those of `rsplit_once_slash` and `rsplit_once_dot` over the helper
  `ExtModel.rsplitOnceByte`), no `opaque` constant, no axiom. No patch-induced premise (the
  statements SC01–SC08 and SCC1–SCC5, signed off on 2026-12-25, SCD14, have none). Backed by the 9
  `sc_*` tests of patch 02, which pass with and without the patch; 53 mutants
  ([`../evidence/sc-mutants/`](../evidence/sc-mutants/README.md)), 52 killed, 1 equivalent. All
  eight targets SC01–SC08 have linkage `patch-29`. Observations O1–O15, `../evidence/README.md`,
  "Skill-catalog helpers" (classified, SCD15: O1–O3, O5–O9 and O11 recorded behaviours, O4, O10 and
  O12–O15 neutral facts, no bug; SCD7, SCD8). Draft issues in
  [`../issues/aeneas-skill-catalog.md`](../issues/aeneas-skill-catalog.md).
- **30** (hunks N, G, P, C, H, V, A and O on `transport/common/mcp_headers.rs`; human decisions
  PAD1–PAD7 of 2026-12-25, accepted for translation review, PAD8–PAD10 of 2026-12-27 and PAD11 of
  2026-12-28; signed off on 2026-12-28, PAD12): nine new
  functions in the module `prim` of patch 07 hold original expressions of the file unchanged:
  `b.to_string()` and `n.to_string()` of `primitive_to_string` (P), and `annotation.path.join(".")`,
  `header.chars().all(is_tchar)` and the five `format!` of `validate_param_header_annotations` (A)
  (`bool_to_string`, `number_to_string`, `join_dot`, `all_tchar`, `not_string_message`,
  `empty_message`, `not_token_message`, `duplicate_message`, `type_message`; under the existing
  Charon `opaque` entry of that module); the variants of `serde_json::Value` are read through
  `as_str`, `as_bool`, `as_number`, `as_object` and `as_array` (P, C, H, A, O); N writes the method
  tables of `extract_name` as `matches!` patterns with the same elements in the same order and
  `map(str::to_owned)` with a closure; G adds the private `value_get` for `Value::get` with a `&str`
  key; A moves the loop body of `validate_param_header_annotations` into the private
  `check_annotation`, called with `?` (the forms of C, P and A: PAD7); C, H, V and O write the
  `for` loop of `collect_property_annotations`, the `filter_map(..).collect()` of
  `param_header_annotations`, the `try_fold` of `value_at` and the three `any` of the off-chain
  scan as private recursions over the same iterators (`collect_property_entries` with
  `push_property_annotation`, `push_param_header_annotations`, `value_at_keys`,
  `entries_have_off_chain_annotation`, `schemas_have_off_chain_annotation`,
  `items_have_off_chain_annotation`), translated as ten
  `partial_fixpoint` definitions (PAD3), whose stack use per item is a stated exception, not a
  premise (PAD4). No `allow` attribute. Models (PAD2): exact models of four `Value` accessors,
  `Map::{contains_key, iter, values}`, the types `map::Iter` and `map::Values` and their `next`, and
  the nine `prim` functions (with the helper `ExtModel.optionStrDebug?`), no `opaque` constant, no
  axiom; the model law `Proofs.External.Base64Std.all_tchar_eq_all_isTchar` ties the model of
  `all_tchar` to the G02 definition `isTchar` (PAD5). No patch-induced premise (the statements
  PA01–PA10 and PAC1–PAC5, signed off on 2026-12-28, PAD18, take only Lean-only size premises that
  every Rust value meets, among them (C), the bound of the Aeneas `Vec::push`, PAD13). The linkage
  check takes four new controls and two changed caps (PAD3, PAD6). Backed by the 13 `pa_*` tests of
  patch 02, which pass with and without the patch; 92 mutants
  ([`../evidence/pa-mutants/`](../evidence/pa-mutants/README.md)), all killed; and the differential
  test [`../evidence/pa-param-headers-diff/`](../evidence/pa-param-headers-diff/README.md). All ten
  targets PA01–PA10 have linkage `patch-30`. Observations O1–O15, `../evidence/README.md`,
  "`mcp_headers.rs` x-mcp-header annotation checks" (classified, PAD19: O1–O9, O12 and O15 recorded
  behaviours, O10, O11, O13 and O14 neutral facts, no bug; O4 with the sentence of PAD20). Draft
  issues in [`../issues/aeneas-param-headers.md`](../issues/aeneas-param-headers.md).

## Adding a patch

Derived from what patches 04, 05, 08, 09 and 10 needed (decisions XD1–XD9, YD1–YD6, QD1–QD3,
the headers of 04 and 05). A patch is the last resort after `exclude` and before `opaque`
([`../../docs/TOOLCHAIN.md`, "When translation
fails"](../../docs/TOOLCHAIN.md#when-translation-fails)). It is added in two stages: at
translation, before the cycle's statements are written, and at cycle close, once they are signed
off and proved.

### At translation (with review and human adoption)

In order, in a scratch clone first and then in the PR:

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
   a `<!-- repro: … -->` line (fields in the header of `scripts/aeneas-issues.sh`: `patch` and
   `hunk` for the hunk it justifies, several reproducers may name one hunk; `patch=none` with a
   `note` for an alternative form not adopted, for a workaround that is not a hunk, or, by a
   recorded human decision, for a FIXED reproducer whose hunk is still needed for another reason
   (step 8 of the upgrade procedure); `check=manual` when the symptom is generated text, not an
   error) and run the script once.
5. **Wire the scripts and settings.** `crates/rmcp/Cargo.toml`: the new `start_from` entries
   (an impl method as `{impl Trait for Type}::method`, decision QD2) and the `opaque` entry of
   the `prim` module, each with its reason; remove the `exclude` entries the patch makes
   unnecessary (patch 03 removed those of eight R functions and moved `serde_core` from
   `exclude` to `opaque`). `scripts/aeneas-translate.sh`: the Lean names in `TARGETS` and in a
   new `PATCHNN_TARGETS`, added to the two loops that use the lists, and a `PINNED_DEPS` entry
   for every crate whose source a new model cites or the translation reads (patch 04:
   `percent-encoding`, `unicode-normalization`, `unicode-general-category`; patch 05: `url`).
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
10. **Review and adoption.** Two independent reviews with the checklist
    ([`../../docs/REVIEW_CHECKLIST.md`](../../docs/REVIEW_CHECKLIST.md), "Translation and
    linkage", "External models"), then the human decision that adopts the patch, the models and
    the settings (recorded with an ID, as XD1, YD2, QD2).

### At cycle close (records, registry row, last-check line)

When the cycle's statements are signed off and proved:

1. **Evidence.** A section `## <area> externals (translation patch NN, targets …)` in
   [`../evidence/README.md`](../evidence/README.md): each model, its Rust sources and the tests
   that back it.
2. **Registry row.** Add the row to the [Registry](#registry) (targets and linkage, what each
   hunk works around, the boundary tests in 02, when each hunk can be retired) and the entry
   under [What each patch changes](#what-each-patch-changes).
3. **Last-check line.** Run `scripts/aeneas-issues.sh` and update the "Last check of the drafted
   issues" paragraph under the registry (date, toolchain, the result per reproducer and per
   hunk).
4. **Records.** The summary of [`../../docs/TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md)
   ("Patches", "Charon settings", "External models"); the decisions of the cycle in
   [`../../docs/DECISIONS.md`](../../docs/DECISIONS.md); linkage in
   [`../../README.md`, "The contract"](../../README.md#the-contract) and the rows of
   [`../../specs/README.md`](../../specs/README.md).
5. **Review** of the records with the checklist ("Results and records").

## On an Aeneas/Charon upgrade

Derived from the upgrades of 2026-11-24 (lead decisions N1, N5, N8–N11) and 2026-11-29 (human
decisions AU1–AU4; record in [`../evidence/README.md`](../evidence/README.md), "Citation re-check
of the Aeneas upgrade of 2026-11-29"). The upgrade is its own PR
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
   `scripts/lean_guard.py` and the comments of `scripts/lean-guard.sh`. Then, before the first
   `lake build`, run `lake build aeneas:release` (as job `check` of `lean-build.yml` does), so that
   the archive of the pinned tag replaces the previous tag's library in the package's build
   directory (otherwise the first `lake build` compiles the Aeneas modules from source), and
   `scripts/lean-guard.sh aeneas-archive` (human decision AU14).
4. **Rust side.** Update the default channel and `RUSTC_VV_PINNED` in
   `scripts/aeneas-translate.sh` to the bundle's `rust-toolchain`; `RUST_NIGHTLY` in
   `.github/workflows/aeneas-translation.yml` and `RUST_NIGHTLY`/`RUSTUP_TOOLCHAIN` in
   `.github/workflows/patched-tests.yml` (each checked against the script by the workflow's
   consistency step). `lean-build.yml` has no Rust channel; update its header comment, which
   names the pinned tag (step 12).
5. **Re-translate** with `scripts/aeneas-translate.sh` (twice, byte-identical). If a patch no
   longer applies or a target fails, fix the hunk (a new error is a new hunk with its reason).
6. **Classify the diff** of `formal/translation/`: `Source:` line numbers only; renames forced by
   the new standard library or by generated names (e.g. `alloc.sync.Arc` to `alloc.rcs.arc.Arc`,
   closure-instance names), which are meaning-preserving and re-signed as one batch (AU3); and
   body changes, each reviewed like a translation change. Update the models and proofs that
   name renamed constants.
7. **Diff the external templates.** Keep a copy of the `*External_Template.lean` files (git-ignored,
   next to `Funs.lean`) from before step 5 and diff the regenerated ones against it. A model that
   the new Aeneas library now provides is dropped from
   `../Rmcp/FunsExternal.lean`/`TypesExternal.lean` (or adjusted to the library's signature) and
   moves to the Aeneas trust item, as lead decision N8 did for four standard-library models (record
   it in [`../../docs/TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md), "External models"); a new
   template entry needs a model. A model whose template entry is no longer generated and that
   nothing else references is dropped in the upgrade PR, or kept by a recorded human decision
   (precedent AU6).
8. **Retire workarounds.** Run `scripts/aeneas-issues.sh`. Its per-hunk summary names a hunk a
   retirement candidate only when every reproducer naming that patch and hunk is FIXED (08 E7 needs
   `elicit-2`, `elicit-3` and `elicit-5`); a `patch=none` reproducer (an alternative form not
   adopted, a workaround that is not a hunk, or a FIXED reproducer made `patch=none` by the first
   rule at the end of this step) never makes a candidate, and a MANUAL one is checked by hand.
   Delete a hunk only when every reproducer naming it is FIXED, then confirm by re-translation (its
   targets translate), build (`lake build --wfail …`) and linkage
   (`scripts/check-original-linkage.sh`: the affected targets now translate from the unmodified
   source; move them out of `PATCHNN_TARGETS` and the `patchNN` set, and drop the `prim` opaque
   entry and the models nothing uses any more); a patch with no hunk left is deleted and its targets
   become `ORIGINAL`. For patches 03–07 (no issue file) and the hunks no reproducer names, try
   deleting each workaround hunk once. Retiring a hunk is a trust change (linkage, models,
   statements): the upgrade PR records the candidates, and each patch is retired in a follow-up PR
   of its own, with review and human sign-off. Record the result line under the
   [Registry](#registry) and update the "Still present" paragraphs of the issue files. A reproducer
   that is FIXED while an in-context trial shows its hunk still needed becomes `patch=none` (its
   `note` naming the fix and the reproducer the hunk now depends on) only by a recorded human
   decision, together with a new reproducer of the remaining reason that names the hunk and expects
   the first error of that in-context trial (precedent AU13b: `meta-1` and `meta-7`). In an upgrade,
   adding a reproducer that names a hunk, or changing one (its `rust` source or any field of its
   marker, `check=manual` included), is a check change: it needs a recorded human decision and a run
   of the new or changed reproducer with the bundles before and after the upgrade; where the hunk
   was a retirement candidate before the change, also the in-context trial that shows the hunk still
   needed; and the result line keeps the per-hunk summary of the run before the change (as the
   record of 09 M4 does). A new or changed `expect` pattern is specific to the symptom, never a
   generic "Internal error" alone (as AU13a, a recorded decision and runs with both bundles for two
   `patch=none` markers whose change turned ERROR into STILL PRESENT). These rules are part of the
   human decision AU14. In a dependency pin bump, which is not an upgrade, a marker that pins that
   dependency at the version of the translation follows the pin when runs with both versions give
   the same outcomes (for each reproducer the same verdict and the same Charon and Aeneas exit
   codes, the same messages after normalising paths, version strings, progress output (cargo's
   status lines included) and timings,
   and the same per-hunk summary; human decision SJ2b), recorded with the per-hunk summary;
   otherwise these rules apply (human decision SJ2a).
9. **Build and audit.** `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal`; the
   `lean-guard.sh` checks `sources`, `build-log`, `axioms` (still 0 trusted and 0 native-code
   axioms), `claims` and `aeneas-archive`; check that no statement under `formal/specs/` and no
   `#print axioms` list changed, or record each change for re-sign-off.
10. **Re-check the citations.** Every `rust-src` citation of the models, and the modelled behaviour
    behind it, against the new toolchain's `rust-src` (method and result as in the evidence record
    of AU2); also the citations under `formal/proofs/` and `formal/specs/`, and, for a crate whose
    `PINNED_DEPS` entry changes, every citation of that crate (source comparison as in the records
    of SJ1, SP1, CP1 and TP1). In every upgrade, diff `backends/lean` of the Aeneas package between
    the old and the new commit and record the changed files; a changed or removed definition that
    the translation, a model or a proof reaches is reviewed as a trust change, and a cited file is
    re-checked. If the Rust channel and its `rust-src` digest and the dependency pins
    (`PINNED_DEPS`) are unchanged and every generated `Source:` field is identical, record that; the
    library diff is then the only re-check.
11. **Linkage and tests.** `scripts/check-original-linkage.sh` and `scripts/linkage/controls.py`;
    `scripts/aeneas-translate.sh --check-deps`, the crate's library tests and the meta probe on
    the patched copy; clippy of the new nightly on the patched and the unpatched copy (add the
    `clippy` component if the bundle's toolchain lacks it); a new lint from a patch gets a
    narrow `allow` as a recorded decision (AU4).
12. **Sweep the old names.** `git grep -n '<old tag>\|<old channel>\|<old Charon version>' --
    ':!formal/translation'` and update every statement of the current toolchain: the
    "Toolchain" paragraph of
    [`../../README.md`](../../README.md#what-is-proved-and-how-it-is-built), the "Tools"
    section and "Trust items by area" of
    [`../../docs/TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md), the Lean docstrings that state
    the toolchain, [`../evidence/meta-probe/README.md`](../evidence/meta-probe/README.md), and
    the comments of `formal/lakefile.toml` and `.github/workflows/lean-build.yml`. If the Lean
    toolchain changes, `lean_toolchain` in `veriapps-build.toml` too; and read the descriptions in
    [`../../SPEC/Challenge/`](../../SPEC/README.md) again, for each claim whose statement or
    definitions changed. Statements
    of history stay, marked as such ("until <date>").
13. **Pins, CI and records.** The translation pin (`../translation-pins.txt`); the toolchain
    tables of [`../../docs/TOOLCHAIN.md`](../../docs/TOOLCHAIN.md) and
    [`../../specs/README.md`](../../specs/README.md); the decisions in
    [`../../docs/DECISIONS.md`](../../docs/DECISIONS.md); the evidence record; the registry.
14. **Review and decision.** Two independent reviews with the checklist
    ([`../../docs/REVIEW_CHECKLIST.md`](../../docs/REVIEW_CHECKLIST.md), "Translation and
    linkage", "External models"), then the human decision that accepts the new toolchain, the
    re-signed renames and the retirement candidates, recorded as a decision row (as AU1–AU4) in
    [`../../docs/DECISIONS.md`](../../docs/DECISIONS.md).
