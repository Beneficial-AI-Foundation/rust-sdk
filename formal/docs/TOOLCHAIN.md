# Toolchain, translation and CI

The pinned toolchain, the translated configuration, the commands, the linkage check and what CI
checks; then the contributor's view of installing and translating. Paths are relative to
`formal/` unless they start with `scripts/`, `crates/` or `.github/`. The patch process,
including adding a patch and upgrading Aeneas, is in
[`../trusted/patches/README.md`](../trusted/patches/README.md).

## Toolchain

The toolchain pin is the Aeneas release tag in `lakefile.toml` (`rev`); the bundle components
follow from it. The Lean dependencies are pinned by commit in `lake-manifest.json`, and
`scripts/lean-guard.sh sources` fails unless the manifest lists exactly the recorded packages at
the recorded commits: Aeneas at `e70d34ee2348bcac07f69e6ae5b0c874781d2965` with `url`, `inputRev`
and `subDir` equal to the lakefile's `git`, `rev` and `subDir`; Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`); and the eight packages Mathlib brings in
(`MANIFEST_PACKAGES` in `scripts/lean_guard.py`, updated in the same PR as the Aeneas rev); and
unless `lean-toolchain` is exactly `leanprover/lean4:v4.36.0` (`LEAN_TOOLCHAIN`, same rule).
Whether the Mathlib pin and its prebuilt oleans belong to the trusted base, and how they are
checked, is an open scope question for the human.

| Component | Version | Source |
|---|---|---|
| Aeneas | `nightly-2026.12.24-e70d34e` (commit `e70d34ee`) | `rev` in `lakefile.toml` |
| Charon | `0.1.343` (commit `bea3fcc2`) | release bundle |
| Rust | `nightly-2026-11-25` (`rustc 1.102.0-nightly (739adecd4 2026-11-24)`) | the bundle's `rust-toolchain` |
| Lean | `v4.36.0` (Mathlib `v4.36.0`) | the bundle's `backends/lean/lean-toolchain`, copied to `lean-toolchain` |

Until 2026-12-29: Aeneas `nightly-2026.12.08-0a8562f` (commit `0a8562fa`), Charon `0.1.338` (commit
`3f69bd9f`), the same Rust and Lean; until 2026-12-11 Aeneas `nightly-2026.11.28-b434e6e` (commit
`b434e6e8`), Charon `0.1.329` (commit `d8d7ce8d`), the same Rust and Lean; until 2026-11-29 Aeneas
`nightly-2026.11.24-fb44cb4` (commit `fb44cb40`), Charon `0.1.324` (commit `695be3d6`), Rust
`nightly-2026-09-17`, the same Lean; until 2026-11-24 Aeneas `nightly-2026.08.20-5d08da4`. Commit
`e70d34ee` carries two release tags on 2026-12-29, `nightly-2026.12.24-e70d34e` and
`nightly-2026.12.25-e70d34e` (the same sources, rebuilt assets: five of the six assets have other
digests; `lean-build-aeneas-aarch64-unknown-linux-gnu.tar.gz` is identical, sha256 `138de081…`).
Lake downloads the Lean-library archive of the tag that `git describe --tags --exact-match` gives
for the checked-out commit (annotated tags first; both tags here are lightweight),
`nightly-2026.12.24-e70d34e`, so that tag is pinned (the rule of human decision AU1; human decision
AU11); with the other one, `scripts/lean-guard.sh aeneas-archive` fails on the platforms whose
Lean-library archive has another digest (macOS arm64 and Linux x86_64, not Linux aarch64), because
the downloaded archive does not have the digest committed for the pinned tag. (On 2026-12-11 the
same rule chose `nightly-2026.12.08-0a8562f` of the four tags of commit `0a8562fa`, human decision
AU5, and on 2026-11-29 `nightly-2026.11.28-b434e6e` of the two tags of commit `b434e6e8`.)

The release assets are checked against the sha256 values in `trusted/aeneas-bundle.sha256` (see
[`TRUSTED_BASE.md`, "Tools"](TRUSTED_BASE.md#tools)).

Dependency versions the external models rely on are pinned in `scripts/aeneas-translate.sh`
(`PINNED_DEPS`): `hmac 0.13.0`, `sha2 0.11.3`, `base64 0.23.1`, `digest 0.11.3`, `zeroize 1.9.2`,
`chrono 0.4.46`, `serde_json 1.0.158`, `serde_core 1.0.230` (traits translated opaque), `zmij
1.0.23` (the float formatter of `serde_json`, cited by the 24-byte bound of `ExtModel.f64JsonText`;
decision DD2a), `percent-encoding 2.3.2`, `unicode-normalization 0.1.26`, `unicode-general-category
1.1.0` (the skills models), `url 2.5.9` (`url::host::Host` and `url::parser::ParseError` are
translated from its source; the `Url` models cite it) and `tracing 0.1.45` (the event macros whose
callsite statics hunks S1 and V1 of patch 22 move out of the translation and whose `target:` they
keep; decisions HSD7, TP1), and `http 1.6.0`, `bytes 1.12.2`, `http-body 1.1.0` (the `Body` and
`Frame` citations of the opaque body models), `http-body-util 0.1.5` and `uuid 1.26.1` (the
transport models of translation patch 23), and `tokio-util 0.7.20` (the opaque type
`CancellationToken` and its `new`, translation patch 27; HVD2, HVD6). The script fails on a
source other than crates.io or another version of a pinned crate. The version that counts is the one
`rmcp` itself uses: a version reached, in the normal-edge tree of `rmcp` for the translated
configuration (`cargo tree`), through edges whose intermediate packages are all pinned crates
(`rmcp` -> `hmac` -> `digest` counts; `rmcp` -> `oauth2` -> `sha2` does not). It must be unique and
equal the pin; other versions used only by other crates (`oauth2` brings `sha2 0.10`, `digest 0.10`,
`base64 0.22`) are logged and allowed. `Cargo.lock` is git-ignored and `scripts/apply-patches.sh`
never copies it into `.llbc/work/`, so every run resolves the dependencies afresh (this needs the
crates.io index).

**Toolchain of these results.** Since the Aeneas upgrade of 2026-12-29 (human decisions AU11–AU14;
on GitHub CI on BAIF `main` since the merge of BAIF PR #65 (`e1a7207`, 2026-12-30)) every result is
checked with Aeneas `nightly-2026.12.24-e70d34e`, Charon `0.1.343`, Rust `nightly-2026-11-25` and
Lean `v4.36.0` (above). That upgrade kept the Rust nightly, Lean, Mathlib and every package Mathlib
brings in; the regenerated `Funs.lean`, `Types.lean` and functions template are byte-identical, as
multisets of blocks, to the translation before it (`nightly-2026.12.08-0a8562f`), only the block
order changed, and the types template is byte-identical; no model, proof, statement or
`#print axioms` list changed; the Aeneas Lean library changed only in the model of `Vec::insert`
with its lemma, which nothing here reaches, and in the file names its extraction attributes store;
the `rust-src` citations are those of the same toolchain (record in `trusted/evidence/README.md`,
"Aeneas upgrade of 2026-12-29"). From 2026-12-11 until 2026-12-29 (human decisions AU5–AU8; on
GitHub CI on BAIF `main` since the merge of BAIF PR #50 (`6135bab`, 2026-12-12)) every result was
checked with Aeneas `nightly-2026.12.08-0a8562f`, Charon `0.1.338`, Rust `nightly-2026-11-25` and
Lean `v4.36.0`. The upgrade of 2026-12-11 kept the Rust nightly, Lean, Mathlib and every package
Mathlib brings in; the regenerated `Funs.lean` and `Types.lean` are byte-identical, as multisets of
blocks, to the translation before that upgrade (`nightly-2026.11.28-b434e6e`), only the block order
changed; the functions template no longer declares `core::error::Error::source` (Charon no longer
emits it; no generated definition called it), so its model `core.error.Error.source.default` and the
lemma `core.error.Error.source.default_spec` were dropped (human decision AU6, 2026-12-11; nothing
else referenced them); no other proof, statement or `#print axioms` list changed, and the `rust-src`
citations are those of the same toolchain (record in `trusted/evidence/README.md`, "Citation
re-check of the Aeneas upgrade of 2026-12-11"). Until 2026-12-11 the results were checked with
Aeneas `nightly-2026.11.28-b434e6e` and Charon `0.1.329` (human decisions AU1–AU3, 2026-11-29). The
upgrade of 2026-11-29 from `nightly-2026.11.24-fb44cb4` changed no statement under `formal/specs/`
and no `#print axioms` list; it renamed the `Arc` models (`alloc.sync.Arc` to `alloc.rcs.arc.Arc`)
with the three restated `Arc` laws of `proofs/Proofs/Internal/External.lean`, the instance type of
the `Arc` `From` model (`AllocatorNightly`) and the generated names of nine closure instances (six
`_meta` closures, referenced by no hand-written Lean, and those of `is_sha256_digest`,
`is_allowed_disallowed_host` and `is_same_origin`, named in proofs), all re-signed as one batch
(decision AU3), and re-checked every `rust-src` citation of the models (no behaviour change).

## Translated configuration

`scripts/aeneas-translate.sh` fixes it:

```
--target x86_64-unknown-linux-gnu --no-default-features
--features request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,auth-enterprise-managed,skills-fs --lib
--config profile.dev.overflow-checks=true --config profile.dev.debug-assertions=true
```

The feature list is human decision **H1** (one configuration for all targets);
`auth-enterprise-managed` was added by human decision **EMD2** (2026-12-21; signed off with the
translation stage on 2026-12-22, EMD12) for EM01–EM04 (it adds no crate; the effect on the
translation of the earlier targets is in the evidence README, "Enterprise-managed checks");
`skills-fs` was added by human decision **SCD2** (2026-12-23; signed off with the translation stage
on 2026-12-24, SCD9) for SC01–SC08 (it adds 16 crates to the build, none of them translated; the
earlier translation is byte-identical up to the position of five items in `Funs.lean`: evidence
README, "Skill-catalog helpers"). The module docstrings of the proof and spec files of earlier
cycles name the configuration of their own cycle (for example without `skills-fs`) and are kept as
written (SCD2, the lead's part); the build checks every statement against the current translation,
made with the configuration above. Local runs on macOS with the bundle's binaries need
`DYLD_FALLBACK_LIBRARY_PATH=/usr/lib` (the bundle links `libiconv` from a Nix store path); CI on
Linux does not.

The two `--config` options are passed to every cargo call (also through Charon; command-line
`--config` has the highest precedence). Arithmetic is checked and panics on overflow, which is
what Aeneas models as failure (with `overflow-checks=false`, `i + 1#usize` would become
`Std.Usize.wrapping_add`). Nothing else may change the build, so the script refuses to run when:

- a variable that changes how cargo or rustc build is set: `RUSTFLAGS`, `RUSTC*`, `RUSTDOC*`,
  `CHARON_*`, `AENEAS_*`, every `CARGO_*` except `CARGO_HOME`, `CARGO_TARGET_DIR` (overridden),
  `CARGO_TERM_*`, `CARGO_NET_*`, `CARGO_HTTP_*`, `CARGO_INCREMENTAL`,
  `CARGO_REGISTRIES_CRATES_IO_PROTOCOL`, and every `RUSTUP_*` except `RUSTUP_TOOLCHAIN` (set by
  the script) and `RUSTUP_HOME`;
- the selected toolchain is not the pinned nightly: with `RUSTUP_TOOLCHAIN` set to the bundle's
  channel, `rustc -vV` (whose sysroot provides the `librustc_driver` that `charon-driver` loads)
  must report commit-hash `739adecd444342128b4ef32cbbd8352856cb1651`, commit-date `2026-11-24`,
  release `1.102.0-nightly`, and `charon toolchain-version` must print the bundle's channel;
- a `.cargo/config` or `.cargo/config.toml` exists in the source, the work copy or any ancestor
  of the work directory (`apply-patches.sh` never copies `.cargo/` and refuses any `.cargo` entry,
  symlinks included, in `.llbc/work/`). Cargo runs with an isolated `CARGO_HOME`
  (`.llbc/cargo-home`) holding only symlinks to the real registry and git caches, so
  `~/.cargo/config.toml` is not read;
- the workspace or `crates/rmcp` manifest has `[profile]`, `[patch]`, `[replace]` or
  `cargo-features`;
- a dependency of `rmcp` does not come from crates.io, or a pinned crate resolves to another
  version (see "Toolchain");
- `crates/rmcp/build.rs` does not have the pinned sha256, or its output is not empty (it prints no
  `cargo:` directive);
- after Aeneas, a target has no `def` in `Funs.lean`, a `_` glob of `start_from` does not match
  exactly one Rust item in `translation.json` (exception: `rmcp::model::skill::_::new` and
  `…::_::with_meta` must match exactly the `rust_name`s listed in `MULTI`, five and two methods),
  or a generated file contains `sorry`.

The Charon settings (`start_from`, `exclude`, `opaque`) are in `[package.metadata.charon]` of
`crates/rmcp/Cargo.toml`, each entry with its reason; the pinned Charon reads them itself. The
script fails if that table has any other key (Charon ignores a misspelt key and accepts keys such as
`include` or `rustc.flags` that widen the translation) or an empty list, or if the LLBC was produced
for another target. These top-level fields of the LLBC (`has_errors`, and `preset`, `runtime_checks`
and `target_information` of `translated`) are read once by `python3 -I` into a small JSON document,
which `jq` then checks (human decision **SCD3**, 2026-12-23; signed off with the translation stage
on 2026-12-24, SCD9): `jq` refuses a document nested deeper than its parsing limit (256 levels in jq
1.7.1 as shipped with macOS; an object counts twice), and the LLBC of a long `match` on string
literals exceeds it (`mime_type_of` of `handler/server/skill_catalog.rs`, SC05: 182 levels); a
missing field becomes `null` and fails its check as before. Python reads the file as bytes
(`json.load` detects the UTF encoding, so the locale does not matter); a file that is not JSON, or
whose top level or `translated` is not an object, stops the script with an error. Since Charon
`0.1.324` (pinned: `0.1.343`) the LLBC no longer records Charon's options (lead decision **N1**), so
the script requires the preset `Aeneas` and `runtime_checks.overflow_checks = true` in the LLBC and
checks `translation.json` against the lists: no item matches an `exclude` pattern; every function
matching an `opaque` pattern has no body and every local function without a body matches one; every
type or global matching an `opaque` pattern is emitted into an `*External_Template.lean` file and
every local one emitted there matches one; every `start_from` pattern matches an item. Since patch
10 (decision QD2), a trait-impl method is a start point of the form `{impl Trait for Type}::method`
(Charon accepts an impl only as the first path element, without the trait's generic arguments); the
script checks that each such pattern names exactly one local function. Since patch 12 (decision
BD2), an impl glob `{impl Trait for _}::method` is allowed only when listed in `IMPL_MULTI` of
`scripts/aeneas-translate.sh`, and must name exactly the methods listed there: the one entry,
`{impl rmcp::model::content::IntoContents for _}::into_contents`, reaches B28–B30, as Charon cannot
name the impl for `()` (B30) otherwise. Since decision VD1, an `IMPL_MULTI` entry may also be a
typed pattern `{impl Trait for Type}::method`, which must name exactly the listed impls of the trait
for that type: Charon's `--start-from` refuses trait arguments ("does not support trait generics"),
so the ten `From` impls of `mrtr.rs` (V01–V10) are reached through four entries
`{impl core::convert::From for T}::from`, for `CallToolResponse`, `GetPromptResponse`,
`ReadResourceResponse` and `ServerResult`. The `ServerResult` entry also lists the 20 `From` impls
that `ts_union!` generates in `model.rs`; they are translated but are not targets (decision VD2).
Since decision OD6 (patch 18), the self type of an impl pattern may spell its type arguments, as
Charon accepts and the settings check compares: O04 and O09/O10 start from `SamplingContent<T>`, O24
from `SamplingContent<rmcp::model::SamplingMessageContentBlock>`; two typed `IMPL_MULTI` entries
reach O09/O10 and O20–O22. `rmcp::model::extension::Extensions` is opaque, the type only (MHD2;
dynamic trait types). It is the third SDK item in `SDK_OPAQUE` of
`scripts/check-original-linkage.sh`, and its template block is the last entry of `SDK_EXTERNAL` (the
first until the HS start points changed Aeneas's order, decision HSD4; the second until the PRR
start points put the block of `PromptRoute`, decision PRRD2, before it).

## Commands

From the repository root:

```bash
scripts/aeneas-install.sh      # bundle into .aeneas/<tag>/, Rust nightly, Lean toolchain
scripts/aeneas-translate.sh    # copy + patches (.llbc/work/), version check, Charon, Aeneas,
                               # target, glob and sorry checks, then formal/translation/
scripts/check-original-linkage.sh <scratch-dir>   # ORIGINAL linkage check
scripts/aeneas-issues.sh       # re-run the standalone reproducers of trusted/issues/ with the
                               # pinned bundle: STILL PRESENT / FIXED per reproducer, and the
                               # patch hunks that are retirement candidates
```

`scripts/aeneas-issues.sh` (`--list`, `--work DIR`, `--keep`, `--tag TAG`, IDs) writes nothing
into the repository; its marker format and verdicts are described in its header, and its use in
[`../trusted/patches/README.md`, "On an Aeneas/Charon
upgrade"](../trusted/patches/README.md#on-an-aeneascharon-upgrade) (step 8).

### The linkage check

`scripts/check-original-linkage.sh` decides whether a record may say `linkage: ORIGINAL`. It copies
the tracked files into `<scratch-dir>` (outside the repository), drops from the copy's Charon
settings the start points that need a translation patch (`rmcp::model::request_state{,_wire}`;
K05–K07, K13–K16; N03, N05–N07, N10, N11 and the helpers `with_base_url`, `proxy_host`,
`allowed_addresses`; X29, X32, X33, X35–X38, X40, X74, X75; the 24 patch-09 `meta.rs` targets; Q09;
L18; B21, the patch-12 `content.rs` target; P01, P02, the patch-13 `prompt.rs` targets; J30, J44,
the patch-14 `capabilities.rs` targets; F07–F09, F12, the patch-15 completion targets of `model.rs`;
Z03, Z04, Z09, the patch-16 subscription targets of `model.rs`; I04, I16–I19, I22, the patch-17
initialization targets of `model.rs`, and RP26, RP27 `SubscriptionsListenResultMeta::{server_info,
set_server_info}`, which reach the patch-17 helpers without a hunk of their own (lead decision RPD4;
in the `patch17` set and `PATCH17_TARGETS`); O05, O34, O42–O45, the patch-18 sampling targets of
`model.rs`; D04, D05, D07, the patch-19 tool-call targets of `model.rs`; RP23–RP25
`SubscriptionsListenResultMeta::{new, subscription_id, set_subscription_id}` and RP29
`SubscriptionsListenResult::complete`, the patch-20 targets of the request/notification parameter
builders of `model.rs` (the `patch20` set); MH36 `ServerResult::strip_result_type_for_legacy_peer`,
the patch-21 target of the second half of `model.rs` (the `patch21` set), and MH33
`ClientResult::empty`, which reaches the type `CreateMessageResult` of hunk R1 of patch 18 without a
hunk of its own (lead decision MHD5; in the `patch18` set and `PATCH18_TARGETS`); HS01
`validate_and_warn_tool_name`, HS02 `validate_tool_name`, HS04 `negotiate_protocol_version`, HS05
`ErrorData::unsupported_protocol_version` and HS15 `into_tool_argument_error`, the patch-22 targets
of `handler/server` (the `patch22` set; `PATCH22_TARGETS` also lists the helpers HS04a–HS04d, which
are reached from HS04 only; decision HSD2); TR01 `validate_custom_header`, TR02
`extract_scope_from_header`, TR03 `session_id`, TR08 `EventId::from_str`, TR11
`quality_is_acceptable`, TR12 `split_unquoted`, TR13 `accepted_media_types`, TR14
`validate_protocol_version_header` and TR20–TR26 `normalize_host` … `origin_is_allowed`, the 15
patch-23 targets of `transport/` (the `patch23` set; `PATCH23_TARGETS` also lists the helpers TR12a,
TR12b and TR13a–TR13c, which are reached from TR12 and TR13 only; decision TRD1; the other 18
transport start points are `ORIGINAL` and kept); RT01 `list_tools_result`, RT02
`list_prompts_result` and RT03 `mark_tools_list_changed`, the three patch-24 targets of
`handler/server/router.rs` (the `patch24` set, the same as `PATCH24_TARGETS`; decisions RTD1, RTD4);
the 17 start points TRR01–TRR17 of `handler/server/router/tool.rs`, the patch-25 targets
(`ToolRouter::{new, add_route, merge, remove_route, has_route, disable_route, enable_route,
is_disabled, with_disabled, set_notifier, clear_notifier, list_all, get}`, `Default`, `Add` and
`AddAssign` for `ToolRouter`, and `ToolRoute::name`; the `patch25` set; `PATCH25_TARGETS` also lists
the private TRR07a `notify_if_visible`, which is reached from TRR07 and TRR08 only; hunks N1 (the
type `ToolRouter`) and A (the read of `attr` in `ToolRoute::name`) change them, so none is
`ORIGINAL`; decision TRRD1); PRR03 `add_route`, PRR04 `merge`, PRR07 `list_all`, PRR08 `Add`,
PRR09 `AddAssign`, PRR10 `PromptRoute::name` and PRR11 `with_route`, the seven patch-26 targets of
`handler/server/router/prompt.rs` (the `patch26` set, the same as `PATCH26_TARGETS`; decisions
PRRD1, PRRD3; PRR01 `new`, PRR02 `Default`, PRR05 `remove_route`, PRR06 `has_route` and PRR12 the
identity `IntoPromptRoute` of `PromptRoute` are `ORIGINAL` and kept); HV01–HV11 and PH01–PH11,
the twenty-two patch-27 targets of `transport/streamable_http_server/tower.rs` (the `patch27` set,
the same as `PATCH27_TARGETS`; none is `ORIGINAL`; decisions HVD1, HVD2, HVD6, PHD1, PHD3, PHD15);
EM01 `validate_endpoint` and EM03 `parse_scope`, the two patch-28 targets of
`transport/auth/enterprise.rs` (the `patch28` set, the same as `PATCH28_TARGETS`; decisions EMD1,
EMD3, EMD12; EM02 `is_scope_token` and EM04 `Resource::is_exact` are `ORIGINAL` and kept); SC01
`parent`, SC02 `file_name`, SC03 `uri_of`, SC04 `is_textual`, SC05 `mime_type_of`, SC06
`is_manifest`, SC07 `check_walked` and SC08 `directory_child`, the eight patch-29 targets of
`handler/server/skill_catalog.rs` (the `patch29` set, the same as `PATCH29_TARGETS`; none is
`ORIGINAL`; decisions SCD1, SCD4, SCD9); the `IMPL_MULTI` start point of B28–B30 (decision BD2) and
the four typed `IMPL_MULTI` entries of V01–V10 (decision VD1) are kept, as these targets are
`ORIGINAL`) and the opaque entries that exist only in the patched copy
(`…::request_state_wire::prim`, `…::request_state::_::now_ms`, `rmcp::model::skill::prim`,
`rmcp::model::elicitation_schema::prim`, `rmcp::model::meta::prim`, `rmcp::model::task::prim`,
`rmcp::model::tool::prim`, `rmcp::model::prim` (patch 15; since patch 17 it also holds the serde
wrappers `implementation_from_value` and `implementation_to_value`, since patch 18 the error texts
`unmatched_tool_result_message` and `unbalanced_tool_use_message`, since patch 19 the wrappers
`value_to_string` and `null_value`, since patch 20 the wrappers `request_id_to_value` and
`request_id_from_value`, since patch 22 the wrapper `unsupported_protocol_version_data`),
`rmcp::service::server::prim`, `rmcp::handler::server::tool_name_validation::prim`,
`rmcp::handler::server::router::tool::prim` (patch 22),
`rmcp::handler::server::router::prompt::prim` (patch 26),
`rmcp::transport::auth::metadata_resolver::{Lookup, prim}`, `rmcp::transport::auth::prim`,
`rmcp::transport::common::mcp_headers::prim`, and the four of patch 23,
`rmcp::transport::common::http_header::prim`, `rmcp::transport::common::server_side_http::prim`,
`rmcp::transport::streamable_http_server::tower::prim` and
`rmcp::transport::streamable_http_server::session::local::prim`; the module
`rmcp::transport::auth::enterprise::prim` of patch 28 (EMD3, EMD4, EMD12); the module
`rmcp::handler::server::skill_catalog::prim` of patch 29 (SCD4, SCD9); patches 16, 17, 18, 19, 20,
21, 24, 25 and 27 add none (patch 27 extends the `prim` of `tower.rs`); the Charon `opaque`
entries `ToolRoute` of the patch-25 cycle and `PromptRoute` of the patch-26 cycle are SDK types,
kept, see (a)), and translates it with `aeneas-translate.sh` under `RMCP_NO_PATCHES=1` and
`RMCP_TARGET_SET=phase2` (no patch; only ORIGINAL targets checked; the translate script then also
fails if a target in `PATCH04_TARGETS`, `PATCH05_TARGETS`, `PATCH06_TARGETS`, `PATCH07_TARGETS`,
`PATCH08_TARGETS`, `PATCH09_TARGETS`,
`PATCH10_TARGETS`, `PATCH11_TARGETS`, `PATCH12_TARGETS`, `PATCH13_TARGETS`, `PATCH14_TARGETS`,
`PATCH15_TARGETS`, `PATCH16_TARGETS`, `PATCH17_TARGETS`, `PATCH18_TARGETS`, `PATCH19_TARGETS`,
`PATCH20_TARGETS`, `PATCH21_TARGETS`, `PATCH22_TARGETS`, `PATCH23_TARGETS`, `PATCH24_TARGETS`,
`PATCH25_TARGETS`, `PATCH26_TARGETS`, `PATCH27_TARGETS`, `PATCH28_TARGETS` or `PATCH29_TARGETS`
translates from the unmodified source, which would mean the patch list disagrees
with the call graph). These switches are refused unless the output goes to a scratch directory
outside the repository. Then:

- **(a) source pinning**: the `crates/rmcp/src` tree id, a digest of every other tracked file under
  `crates/` plus the root `Cargo.toml`, and a digest of `crates/rmcp/Cargo.toml` without its Charon
  table equal those of upstream `7caec76`, and `crates/`, `Cargo.toml` and `formal/translation/` are
  clean. A patch to the body of an `opaque` SDK item would be invisible, so the SDK-side opaque list
  must be exactly the types `AuthorizationManager` (**H4**), `rmcp::model::mrtr::InputRequest`
  (decision QD1), `rmcp::model::extension::Extensions` (decision MHD2),
  `rmcp::handler::server::router::tool::ToolRoute` (decision TRRD2; no unmodified-source start point
  reaches it) and `rmcp::handler::server::router::prompt::PromptRoute` (decisions PRRD2,
  PRRD5; the `ORIGINAL` targets PRR01, PRR02, PRR05, PRR06 and PRR12 reach it), in this
  order (`SDK_OPAQUE`); the unmodified-source types template may declare exactly the three
  abstract-type blocks of `InputRequest`, `PromptRoute` and `Extensions`, in Aeneas's order,
  `InputRequest` first, then `PromptRoute`, then `Extensions` (`SDK_EXTERNAL`; the order Aeneas
  emits since the HS start points, decision HSD4, and the PRR start points), and no other block
  citing `crates/rmcp/src` in a template; and the
  SDK-side `exclude` list (without the `rmcp::model::request_state` entries) exactly `["serde"]`.
- **Step 4, text pre-check** (fail-closed, not the guarantee): every block of the unpatched
  translation equals the committed one up to the `Source:` field, and no committed-only declaration,
  nor a name Lean generates for a committed-only structure, inductive or class (`mk`, `rec`,
  `casesOn`, `noConfusion`, projections, …), shadows an identifier of an ORIGINAL block. The scan
  reads only the layout Aeneas emits and stops with "cannot be scanned" on anything else (unknown
  header commands, `where`/`let rec`, `extends`, interpolated strings, unusual structure layouts,
  non-ASCII letters, …). Since patch 30 (human decision PAD3, 2026-12-25, signed off by PAD12) the
  committed translation may also hold the header blocks `mutual` and `end` of its mutually recursive
  groups (each block exactly that word, alternating `mutual`, `end` and closed), which open no
  namespace; each declaration inside a group is scanned as a block of its own. Only `Funs.lean` may
  hold them (human decision PAD6, 2026-12-25, signed off by PAD12); in `Types.lean` and the
  templates they are refused. It does not read names resolved through the type of a term (field
  notation, leading dot) or other generated names; step 5 covers them. Since patch 08 (decisions
  XD2, XD5): an identifier directly before `:=` that is a binder (`let`, `have`, a named argument)
  or a structure-instance field is not read as a lookup; a standard-library trait-instance block
  (e.g. `String`'s `Eq`, `Ord`, `Clone`; a `Source:` under `/rustc/`, `STD_SRC`) may differ from the
  committed one only by fields that only the committed block sets, because other committed code uses
  more of that trait. Since patch 23 (human decision TRD6, 2026-12-09) the same holds for exactly
  three blocks of a dependency, by exact name and source: three of the instances that
  `#[derive(Clone, Eq, PartialEq, Hash)]` generates (the `Clone` is not translated) for
  `http::HeaderName` in the pinned `http-1.6.0` (`src/header/name.rs` line 32; `HTTP_SRC` and
  `HTTP_DERIVED`: the `PartialEq`, `Eq` and `Hash` instances, of which the `Eq` gains
  `assert_fields_are_eq` on the committed side only); any other block of `http` (e.g. the `Debug` of
  `http::Error`), or one of another version, is compared as text, and these three are excluded from
  the SDK forwarding-instance rule below as the std instances are. And `P.m` is accepted when `P` is
  such a committed-only instance whose field is literally `m := P.m` (both readings name the same
  function). Since patch 09 (decision YD2): when such an instance becomes an `impl_def` because of
  the committed-only fields, its head is compared token by token (lexer tokens), ignoring layout and
  comments; string literals are compared exactly. Since patch 17 (decision ID2): a committed-only
  SDK trait instance (source under `crates/rmcp/src/`) that an ORIGINAL block names, e.g. the
  derived `Default` of `MetaObject` that I17 reaches, is accepted for the identifier `P.f` only in
  the exact Aeneas layout: its docstring closed only at the end of the line directly above
  `@[reducible]`, the only line before `def`, with no nested `/-`, and every field literally `f :=
  P.f`; step 5 still compares the elaborated environments.
- **Step 5, the elaborated comparison** (decides `ORIGINAL`). `scripts/linkage/make_env.py` builds
  two Lean environments the same way, `<scratch-dir>/env0` (unmodified-source translation) and
  `env1` (committed), each with its own generated External templates as externals
  (`scripts/linkage/repair_template.py` repairs the one known template printing bug, a fn item as
  `FnOnce` printed `A → R → A → R`, identically on both sides), reusing `formal/.lake/packages`. It
  fails unless `Aeneas.olean` and `Mathlib.olean` are already built there (run `lake exe cache get
  && lake build Aeneas` in `formal` first), so it writes only inside `<scratch-dir>`. Since decision
  OD3 (patch 18) both environments set `autoImplicit = false`, as `formal/lakefile.toml` does for
  `Rmcp`, and declare the root types `F32` and `F64`, which the generated templates do not declare,
  as `opaque … : Type` (no axiom; the same two declarations on both sides); without them an
  undeclared `F32` became an implicit variable per declaration and neither environment built.
  `scripts/linkage/Dump.lean` and `compare_env.py` then require: every non-auxiliary constant of
  `Rmcp.Types`/`Rmcp.Funs` of env0 exists in env1 with the same module, kind, universe parameters,
  canonical type and canonical body (binder names, hygiene and metadata dropped; auxiliary constants
  and theorems replaced by their content); every external of env0 has the same type in env1;
  instance and reducibility entries of env0 are unchanged (a new instance only a generated `SizeOf`
  (`<T>._sizeOf_inst`) or `Aeneas.Std.Discriminant` (`instDiscriminant…`) instance of a
  committed-only inductive, default priority, global, in `Rmcp.Types`); no persistent environment
  extension grows except those measured to grow with new declarations (`GROW_OK`, per module; since
  patch 22 also `Lean.Elab.PartialFixpoint.eqnInfoExt` and `recExt` of `Rmcp.Funs`, for the
  `partial_fixpoint` of HS04c that only the committed translation has, decision HSD2, and since
  patch 30 for its ten, decision PAD3 (signed off by PAD12), capped by `GROW_MAX` at 11 more
  `eqnInfoExt` entries (one per definition) and 13 more `recExt` entries (one per definition and one
  per mutual group, measured 2026-12-25) than the unmodified side, so a further `partial_fixpoint`
  fails the check until it has its own decision), so notation, macros, syntax, `export` and
  unification hints may not; every constant only env1 declares is under `rmcp.` or is such an
  instance. Step 5 first runs `scripts/lean-guard.sh sources` and stops if it fails (it runs Lean on
  committed code); the CI stale-translation check is its other gate. Stated limits: (1) the
  hand-written `trusted/Rmcp/*.lean` (both sides use the templates); (2) attributes that committed
  code attaches to existing constants (`simp`, `inline`, `grind`, `elab_as_elim`; `implemented_by`
  is banned), which change proof automation or compilation hints, not what any constant is.
  Dependency resolution beyond `PINNED_DEPS` is shared by both sides, not pinned by the check. A
  widened standard-library instance (step 4) passes step 5 only if each committed-only field is
  definitionally equal, with the hand-written models, to the value the unmodified side gets, or is
  projected by no definition reachable from the unmodified-source translation or the models
  (`scripts/linkage/Widen.lean`); code outside both environments (`specs/`, `proofs/`, downstream
  users) is not inspected. The controls of the elicitation-stage rules run with
  `scripts/linkage/controls.py` (111 cases: 59 before decision BD2, six for `IMPL_MULTI` (BD2), five
  for its typed entries (VD1), one for decision ZD4, eight negative cases of the SDK
  forwarding-instance rule of decision ID2, two for the linkage environment of decision OD3 and six
  negative cases for the `Extensions` block of decision MHD2: either block alone, the `Extensions`
  block with other source lines or another type, the two blocks in the other order, and the
  `Extensions` block in the functions template, and four in group B for the extension counts of
  decision HSD2, each refused: a further `partial_fixpoint` (since decision PAD3, a
  twelfth: `eqnInfoExt` at 12; before it a second), a further `recExt` entry (a fourteenth; before
  PAD3 a second), a well-founded recursion (`Lean.Elab.WF.eqnInfoExt`) and a `partial_fixpoint` in
  `Rmcp.Types`; and four in group A for decisions PAD3 and PAD6 (signed off by PAD12), on the
  `mutual`/`end` frame of the committed groups: a group left open, a doubled `mutual`, an `end` with
  no `mutual` and a closed pair in `Types.lean`, each refused; patches 13, 14 and 15 add none,
  decisions PD1, JD1 and FD1; and six in group A for the `http` instances of patch 23: a changed
  shared field of the `Eq` of `HeaderName`, that block from another version of `http` and from
  another line of `name.rs` (decision TRD6; review TT2-a-6), each refused, and the `Debug` of
  `http::Error`, its `fmt` and the type `http::Error` copied from the committed side to
  the unmodified side (they are committed-only), accepted as such, refused with a field only the
  committed side sets, and refused so with its `Source:` moved to the derive line of `HeaderName`;
  and one in group D for decision TRRD2: a block of the opaque SDK type `ToolRoute` in the
  unmodified-source template, refused; and five in group D for decision PRRD2, the third allowed
  block, of the opaque SDK type `PromptRoute`: missing, with other source lines, with another type,
  after `Extensions`, and in the functions template, each refused; and one in group D for decision
  HVD2 (signed off, HVD6): a block of the patch-27 type `prim::SharedSessionStore` in the
  unmodified-source template, refused; and one in group D for decisions PHD2 and PHD3 (signed off,
  PHD15): a block of the patch-27 function `prim::request_meta` in the unmodified-source functions
  template, refused with a message naming `tower.rs`; and one in group D for decisions EMD3 and EMD4
  (signed off, EMD12): a block of the patch-28 function `prim::split_space_set` in the
  unmodified-source functions template, refused with a message naming `enterprise.rs`; and one in
  group D for decision SCD4 (signed off, SCD9): a block of the patch-29 function
  `prim::percent_byte` in the unmodified-source functions template, refused with a message naming
  `skill_catalog.rs`). Since patch 25 the case "the Extensions block before InputRequest refused"
  (formerly "the two blocks in the other order refused") moves the block with two edits, as the
  committed template holds the blocks of `prim::Notifier`, `ToolRoute` and, since patch 26,
  `PromptRoute` between them. Since decision MHD2 the cases "InputRequest block accepted" and "a
  second SDK block refused" are named "the Extensions and InputRequest blocks accepted" and "a third
  SDK block refused"; since decision PRRD2 the first is named "the Extensions, PromptRoute and
  InputRequest blocks accepted", and (fix round of its translation review round 1) "a third SDK
  block refused", "the Extensions block alone refused" and "the InputRequest block alone refused"
  are named "a fourth SDK block refused", "the blocks without InputRequest refused" and "the blocks
  without Extensions refused", and (round 2) "the two blocks in the other order refused" is named
  "the Extensions block before InputRequest refused" (no change of the cases). Since decision ZD4
  the case "b committed-only instance field naming another function" is rebuilt, as the ORIGINAL Z05
  makes the `Clone` instance of `String` translated on both sides: the unmodified side drops that
  instance block, both sides drop the instance from the Z05 block, and a positive twin ("… naming
  the same function") is added. Since decision ID2 the two MR1 cases "b comment moved across a token
  boundary" and "b comment kept at its token boundary" use the `Ord` instance of `String`, as the
  ORIGINAL I03 `has_initialize` adds `lt` to the `PartialOrd` instances and makes that of `String`
  `impl_def` on both sides. Since decision JD4 the positive control (the run itself) expects 5
  standard-library trait instances equal up to committed-only fields (3 before: J07 and J08 reach
  the widened `str` instances `Ord`, `PartialOrd` and `Eq`, accepted as YD5 for `String`). Since
  the `ORIGINAL` transport targets (decision TRD6) the `Ord` instance of `String` sets `min` on both
  sides and is `impl_def` on both: the cases of a changed shared field, a changed instance type and
  the rewrapped and commented heads use the `Eq` instance of `str` (still `def` on the unmodified
  side), the group-B cases the `PartialOrd` instance of `String` and its committed-only field `le`,
  and the positive control expects 6 instances (the `Eq` of `HeaderName` added). The group-B case
  "TR4 not defeq, projected in env0" sets the external projections to none (review TT1-a-1), so it
  tests the env0 rule alone.

The negative controls of steps 4 and 5 are archived (see [`DECISIONS.md`,
"Archive"](DECISIONS.md#archive)). `aeneas-translation.yml` runs the check after the
stale-translation check, with `formal/.lake/packages` cached under its own key prefix
`lean-packages-`, written by its own runs on `main` (`lean-build.yml` keeps a separate cache, key
prefix `lean-packages-imported-`; a stated residual risk; the cache-free `check` job of
`lean-build.yml` is the clean build).

### Scratch runs and the Lean build

**Scratch runs.** For a scratch source, set `RMCP_SOURCE_ROOT`, `RMCP_LLBC_DIR` and
`RMCP_TRANSLATION_DEST` together. Paths are canonicalised; the scripts refuse an output directory
inside the repository for a scratch source, one that contains the repository, or one that holds
anything but an earlier output (`Rmcp/`, `translation.json`). Because the work directory gets
`rsync --delete` and `rm -rf`, they refuse an `RMCP_LLBC_DIR` that is `/`, `$HOME`, the repository
or contains one of them, contains the source or lies inside it (except `<source>/.llbc`), has a
symlinked `work/`, `out/`, `cargo-home/` or `target/`, or is non-empty without the marker file
`.rmcp-llbc-dir`. Use a new or empty directory (`scripts/llbc-dir-guard.sh`).

In `formal/`:

```bash
lake exe cache get
../scripts/lean-guard.sh sources
set -o pipefail; lake build --wfail 2>&1 | tee .lake/build.log    # .lake/ is git-ignored
../scripts/lean-guard.sh build-log .lake/build.log
../scripts/lean-guard.sh axioms            # only after a successful lake build
../scripts/lean-guard.sh claims            # only after a successful lake build
../scripts/lean-guard.sh aeneas-archive
```

`../scripts/lean-guard.sh fresh` is for CI only (first step after checkout): it fails when
`formal/.lake` exists, which is normal locally.

Run `axioms` only after a `lake build` that succeeded: it audits the `.olean` files as they are.
It fails if a project module's source changed after its `.olean` was built (it compares the source
hash in Lake's `.trace` file), but an `.olean` left from an earlier build of a module the roots no
longer import is not audited, and a failed build can leave older `.olean` files.

**Build gate.** Every library sets `warningAsError`, and CI runs `lake build --wfail`, which fails
on any warning in this project's modules, including `sorry`, and on any warning replayed from a
dependency. The Aeneas library builds without warnings, so the build-log allowlist is empty (lead
decision **N10**).

A file could switch `warningAsError` off, hide messages (`#guard_msgs (drop all) in`) or use a
construct the kernel does not check, so `scripts/lean-guard.sh` (run by CI; checks in
`scripts/lean_guard.py`, Python 3.11 or later, `scripts/lean-axiom-audit.lean` and
`scripts/lean-claims.lean`) also fails if:

- `lakefile.toml` is not exactly the five libraries (`Rmcp` in `translation/`, `RmcpExternal` in
  `trusted/`, `Defs` and `Specs` in `specs/`, `Proofs` in `proofs/`, fixed roots), each with
  exactly `name`, `srcDir`, `roots` and `leanOptions = { warningAsError = true }` (for `Rmcp`
  and `RmcpExternal` exactly `{ warningAsError = true, autoImplicit = false }`, human decisions
  XD3 and XD9, so that an undefined name in the generated translation or a trusted model is a
  build error); the package
  sets anything but `name`, `defaultTargets`, one `[[require]]` (aeneas) and the libraries; or
  `lakefile.lean` exists;
- `lake-manifest.json` or `lean-toolchain` differ from the recorded values (see "Toolchain"; elan
  runs whatever toolchain the file names, so CI checks it before installing elan); git tracks
  anything under a `.lake` directory (Lake loads a committed `lakefile.olean` as code); a `.lake`
  directory other than `formal/.lake` exists; a file is named with a case variant of `.lean`; or
  a symlink exists under `formal/`;
- a `.lean` file under `formal/` (except `.lake/` and `specs/Drafts/`; generated files included)
  contains, as a whole token (no letter, digit, `_`, `'`, `!` or `?` directly before or after):
  - `warningAsError`, `sorry`, `sorryAx`, `admit`, `native_decide`, `bv_decide`, `skipKernelTC`,
    `proofAsSorry`, `implemented_by`, `extern`, `unsafe`, `ofReduceBool`, `ofReduceNat`,
    `trustCompiler`; the `native` option of `decide`; any `debug.` option;
    `set_option linter.<name> false` (allowed in `translation/`, and the exact
    `linter.dupNamespace` exceptions of `trusted/`, `zeroize`,
    `alloc.borrow.Cow.Insts.CoreBorrowBorrow.borrow` (decision TRRD4) and `bytes.bytes.Bytes`; also
    caught with `«…»`-quoted name components); `axiom` outside `trusted/`;
  - in `translation/`, the option names `autoImplicit` and `relaxedAutoImplicit` at all (decision
    XD3); elsewhere, `set_option` of either with any value but `false` (quoted or not, the `… in`
    form included); in every file, a comment between `set_option` and its value;
  - a keyword or name that runs code during the build (`META_WORDS` in `scripts/lean_guard.py`:
    `run_cmd`, `run_tac`, `elab`, `macro`, `syntax`, `initialize`, `simproc`, `eval%`, `trace`,
    `addDecl`, `modifyEnv`, the metaprogramming monads `IO`, `CoreM`, `MetaM`, `TacticM`, … and
    `Elab`), derived from the pinned toolchain and packages: every syntax whose elaborator or macro
    reaches an evaluation primitive or builds such syntax;
  - any `#` command except `#check`, `#print` and `#guard_msgs`; `#guard_msgs` only in
    `specs/Specs.lean`, `specs/Specs/` and `proofs/Proofs/Internal/`, and only as `#guard_msgs in`
    followed by one `#print axioms <name>` line;
  - an attribute not in `ATTR_ALLOWED` (what Aeneas emits, and lemma tags, simp sets,
    reducibility, compiler and documentation flags such as `simp`, `instance`, `ext`, `grind`,
    `step`, `progress`, `inline`). Any other attribute can hand its declaration to code the build
    runs; extending the list is a reviewed change of `scripts/lean_guard.py`.

  `notation`, `infix`, `prefix`, `postfix` stay allowed (their macro only substitutes text checked
  by the same rules); `macro`/`syntax` are banned because a macro can build any syntax node without
  its keyword in the text. A custom tactic is written out inline; a reviewed tactic module would
  be a human decision.

  The check is textual: **comments and docstrings count**. Prose must avoid "axiom", "admit",
  "extern", "unsafe", "sorry", "syntax", "macro", "elab", "initialize", "IO", "simproc", "trace",
  "plausible"; write "assumption" or "trusted statement", "placeholder" or "unproved", "foreign",
  "unchecked", "grammar" or "notation", "set up" or "create", "input/output", "follow" or "record".
  One exception: a banned word in a generated file is excused only at a line pinned, with the word
  and the line's exact text, in the trusted file `trusted/translation-pins.txt`, and only while the
  file has the sha256 pinned there (three entries today, all for the MCP method name "initialize":
  the T06 comparison, the `VALUE` of `InitializeResultMethod` that MH32 reaches, and the message of
  the `initialize` branch of PH11 on repeated `Mcp-Method` values, PHD4). An edit together
  with an updated pin is caught only by the byte-for-byte regeneration in `aeneas-translation.yml`
  and by review, which reads each pinned line in context. Another exception: `sorry` as the end of a
  claim in `SPEC/Challenge/` ([`SPEC/README.md`](../SPEC/README.md)). It holds only while the claim file
  has its fixed form (imports of `Rmcp.Funs`, `Defs…` or `Proofs.Defs…`, `set_option autoImplicit
  false`, then only `open` lines and claims with their docstrings) and the text of the claim, up to
  the `:=` before its missing proof, is that of the one theorem with the same full name in the built
  files of `specs/Specs/` and `proofs/Proofs/Internal/`. Comments and line breaks do not count. This
  compares texts; `claims` compares what Lean makes of them;
- a file under `trusted/` contains an `rmcp`-namespace identifier or `export` (see [`TRUSTED_BASE.md`, "Namespace rule for
  `trusted/`"](TRUSTED_BASE.md#namespace-rule-for-trusted));
- the `lake build` log has any line with `warning:` or `error:` (the allowlist is empty), or no
  "Build completed successfully" line;
- (`axioms`) `.lake/build/lib/lean` holds modules outside `Rmcp`, `Defs`, `Proofs`, `Specs`; a
  project `.olean` is stale; a project constant reached from the default targets depends on an
  axiom other than `propext`, `Classical.choice`, `Quot.sound`, the axioms declared in the roots of
  `RmcpExternal` and locked native-code axioms (one order-independent walk over all constants,
  through types, values and whole inductive blocks: a superset of `#print axioms`, which can miss
  axioms reached through inductive/constructor cycles); a root of `RmcpExternal` declares a name
  in the namespace `rmcp` or adds an alias; or the kernel rejects a project constant when all are
  replayed (`Lean.Kernel.Environment.replay`, as `leanchecker` does; lead decision **N11**) onto
  the modules they import, which catches declarations added without a kernel check and altered
  `.olean` files. The audit runs no code from the `.olean` files (`loadExts := false`) and uses the
  toolchain's own `lean`, not `lake env`;
- (`claims`) a file of `SPEC/Challenge/` does not compile, or gives another message than that a claim
  has no proof; a claim has another type than the proved theorem of its name (names and kinds of bound
  variables aside), or the kernel does not accept that theorem as its proof; the theorem rests on an
  axiom other than `propext`, `Classical.choice` and `Quot.sound`; or a claim file declares anything
  else that the project does not have in the same form;
- (`axioms`, `trusted/axioms.lock`) a *used* trusted axiom is not locked, an entry names no
  declared axiom (stale), or the sha256 of a declared axiom's canonical statement (a structural
  text of its `Expr`) differs from its entry. *Used* (human decision 2026-11-23): reachable from a
  constant of a `Defs`, `Proofs` or `Specs` module. An unused, unlocked trusted axiom can therefore
  change or vanish without CI noticing; review of `trusted/` is the barrier there. The
  allowed-axiom check, replay and namespace check cover every project constant;
- (`axioms`, `trusted/native-axioms.lock`, human decision 2026-11-22) a native-code axiom (a
  `_native` name or `Lean.trustCompiler`) is reached that is not exactly the Aeneas `toStr` side
  condition `decide ("…".toByteArray.size ≤ Aeneas.Std.U32.max) = true` for one literal declared in
  `Rmcp.Types` or `Rmcp.Funs`, or a used one is not listed as `<name> <module> sha256:<hash>`, or an
  entry is stale or names another module. The lock is **empty** (lead decision **N5**: the `toStr`
  of `nightly-2026.11.24-fb44cb4`, of `nightly-2026.11.28-b434e6e`, of `nightly-2026.12.08-0a8562f`
  and of the pinned `nightly-2026.12.24-e70d34e` proves the side condition in the kernel); the rule
  applies to any native-code axiom that appears again;
- the Aeneas Lean-library archive does not match its committed sha256, the installed Aeneas build
  and the archive differ in any regular file (except `*.hash`, `*.trace`), or the library is built
  without an archive (unless `LEAN_GUARD_AENEAS_FROM_SOURCE=1` marks a build from source).

## What CI checks

Three workflows: `lean-build.yml` (build and audit, below); `aeneas-translation.yml`
(regenerates the translation with the pinned bundle and fails if the tree then differs from the
commit, which catches a Rust change, a patch, a Charon setting or an Aeneas bump committed
without regenerating `formal/translation/`, and any hand edit to it; then runs the linkage
check); `patched-tests.yml` (applies the patches with `aeneas-translate.sh --check-deps` and runs
the crate's library tests on the patched copy, then the translated-configuration probe
`formal/trusted/evidence/meta-probe/` of the patch-09 models, decision YD6). The patched copy
builds only on nightly since patch 18 (hunk R1, `#![feature(register_tool)]`, human decision
OD1): the workflow sets `RUSTUP_TOOLCHAIN=nightly-2026-11-25`, and a local run needs the same
(`formal/CONTRIBUTING.md`, "Building and checking").

`lean-build.yml` has two jobs, because `lake build` elaborates the project, and elaboration can
run code that rewrites files of the runner (a `#eval` writing `scripts/lean-guard.sh`, say)
before a later step of the same job.

- `build`: checkout; `lean-guard.sh fresh` and `lean-guard.sh sources`, both plain Python before
  elan is installed and before any `lean` or `lake` command; pinned elan, and the Lean toolchain
  installed by its name (`leanprover/lean4:v4.36.0`, not read from the file);
  the selective Mathlib cache fetch (below), `lake build --wfail` into `.lake/build.log`, a step
  that fails if any module of a cache-served package was compiled, `lean-guard.sh claims` (here and
  not in `check`, because compiling the claim files runs project code; so, unlike the checks there, it
  does not hold against code that rewrites files during the build, for which review is the barrier), then `.lake/build` and the log
  are uploaded as one tar file. Only this job restores the `.lake/packages` cache (key prefix
  `lean-packages-imported-`; saved only by runs on `main`, so pull requests cannot evict it;
  GitHub drops a cache unused for 7 days, and a manual run (`workflow_dispatch`) on `main` refills
  it); `.lake/build` is never cached.
- `check` (`needs: build`): a fresh runner and checkout, so the scripts come from git; `fresh` and
  `sources` again before elan; pinned elan and the named toolchain installed afresh; Mathlib cache
  and the Aeneas release archive fetched afresh (the same selective fetch, `lake build
  aeneas:release`; no cache) and `aeneas-archive`; then the artifact is unpacked (`unpack-build`:
  only `build/` and `build.log`, no links, no `..`) and `build-log` and `axioms` run. No Lake
  command runs after the unpack, and the audit runs no code from the `.olean` files, so no project
  code runs in this job.

The selective Mathlib cache fetch (both jobs): `lake env true` clones the pinned dependencies and
elaborates their lakefiles (as `lake exe cache get` did before), without building; a text scan of
the `import` lines of `proofs/`, `specs/`, `trusted/`, `translation/` and the Aeneas package
(each must exist) then lists the modules of the packages the Mathlib cache serves (`CACHED_PKGS`:
Mathlib, Batteries, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli) that
they import directly (35 on 2026-12-01, the same set Lean reports), and `lake exe cache get`
fetches those and their imports only (about 1,500 of 9,100 cache files). The scan expects one
module per `import` line. A module it misses is compiled from source in `build`, which fails that
job's guard step, unless the restored package cache already holds it; it is missing in `check`
either way, which fails the audit. The cache key covers only the toolchain and the manifest, so
modules newly imported are fetched on every run until the key changes. Measured on 2026-12-01 on
a fork (one warm baseline run, one warm run of this workflow): the fetch in `check` 77 s → 35 s,
the package-cache restore in `build` 64 s → 17 s, the sum of the two jobs' durations 367 s → 254
s. The first run after a key change is cold (Aeneas built from source in `build`).
Local work keeps the full `lake exe cache get`.

What job `check` detects in the artifact: a constant that depends on a disallowed axiom
(`sorryAx`, `Lean.ofReduceBool`, an axiom outside the `RmcpExternal` roots), a constant the kernel
rejects on replay, a lock violation, a module outside the project names, unexpected warnings or
errors in the build log, and an `.olean` older than its source by the trace hash (which a forger
can fake). It does not detect that the artifact was compiled from other sources: statements are
not re-elaborated in `check`, so a forged artifact can contain a different, kernel-correct project
(for example a theorem with the reviewed name and a weaker statement), as long as its
`Defs`/`Proofs`/`Specs` constants use no trusted axiom outside the lock.

Accepted residual limits (human decision, 2026-11-22):

- **Build-time code execution cannot be fully excluded by text bans.** The barriers are the ban
  list of `sources` and human review of every Lean file of every PR. Code run by `lake build` can
  forge the uploaded artifact, which `check` then accepts within the limits above. Known ways
  around the list: a command assembled from string pieces, parsed with
  `Parser.runParserCategory` and run with `elabCommand`; configuration terms and rule clauses of
  tactics that compile and run them (`linarith`, `nlinarith`, `aesop`, `saturate`/`forward`,
  Aeneas `step`/`progress`; a `linarith` discharger given as a `do` block ran during the build);
  gluing a banned token to a preceding literal or `)`; constructs in packages not yet seen.
- The locks cover axioms only. The external models are definitions, structures and `opaque`
  constants, invisible to `#print axioms` and the locks: a changed model is caught only by review
  of `trusted/` (a hash lock over `RmcpExternal` was offered and deferred). `axioms.lock` locks
  referenced constants by name only (moot while empty).
- `Specs` imports `Proofs`, so a global instance, notation, coercion or attribute in `proofs/` can
  change what a reviewed spec statement means (e.g.
  `instance (priority := high) : OfNat Nat 2 := ⟨1⟩` makes `theorem spec : (1 : Nat) = 2`
  provable, and every gate passes). An auditor must read `proofs/` for such declarations; no
  structural fix is decided.
- The Mathlib oleans come from Mathlib's cache server and are not digest-checked.
- A fake `rustc` that prints exactly the pinned `rustc -vV` lines is not caught by asking it.
- The `.olean` files are memory images that Lean maps without validating them; a crafted file
  could crash the audit or worse. The job has read-only permissions and no secrets, so the worst
  outcome is a wrong check result.

## Pinned toolchain

The only pin is the Aeneas release tag in `formal/lakefile.toml`:

```toml
[[require]]
name = "aeneas"
git = "https://github.com/AeneasVerif/aeneas.git"
subDir = "backends/lean"
rev = "nightly-YYYY.MM.DD-<hash>"   # must be a GitHub release tag
```

This one `rev` (at the time of writing `nightly-2026.12.24-e70d34e`) is the single source of truth
for the Aeneas version. Both scripts read it, so the binaries that translate the code always match
the Lean library the proofs build against. `scripts/aeneas-install.sh` installs the matching
Charon, Aeneas, Rust nightly and Lean toolchain; do not install them any other way.

Changing the `rev` is its own PR. That PR changes the `rev`, re-runs both scripts, re-translates all
targets, rebuilds all proofs, fixes whatever breaks, adds the new tag's entries to
`trusted/aeneas-bundle.sha256`, updates the manifest package list (below), and records the result in
its PR body and in "The contract" of [`README.md`](../README.md) (the step-by-step checklist is
[`../trusted/patches/README.md`, "On an Aeneas/Charon
upgrade"](../trusted/patches/README.md#on-an-aeneascharon-upgrade)). If the commit carries
several release tags, pin the one whose Lean-library archive Lake downloads (the tag that
`git describe --tags --exact-match` gives for the commit; human decision AU1), otherwise
`lean-guard.sh aeneas-archive` fails on the archive digest.

- **Release digests.** `formal/trusted/aeneas-bundle.sha256` holds the sha256 of every Aeneas
  release asset used (release bundles and `lean-build-aeneas` archives, keyed by `<tag>/<asset>`);
  the install script and `lean-guard.sh aeneas-archive` fail on a mismatch or a missing entry
  ([`TRUSTED_BASE.md`, "Tools"](TRUSTED_BASE.md#tools)).
- **Lean dependencies, Lean toolchain and Rust toolchain** are pinned and checked as described in
  ["Toolchain"](#toolchain) and
  ["Translated configuration"](#translated-configuration) (`MANIFEST_PACKAGES` and
  `LEAN_TOOLCHAIN` in `scripts/lean_guard.py`; the pinned `rustc -vV` lines). A `rev` bump PR
  updates those lists. A fake `rustc` that prints exactly the pinned lines is not caught.
- **Dependency versions the external models rely on** are pinned in `PINNED_DEPS` of
  `scripts/aeneas-translate.sh`; the list, the crates.io-only rule and the rule for which version
  counts (the one `rmcp` itself uses, human decision) are in
  ["Toolchain"](#toolchain). Pin any new dependency a model relies on there.
- **Build script.** The translate script pins `crates/rmcp/build.rs` by sha256 (`BUILD_RS_SHA256`).
  A PR that changes `build.rs` must update that digest in the same PR, after checking that the
  build script still emits nothing (no `cargo:` directive).

## Install

`scripts/aeneas-install.sh`:

1. Reads the Aeneas `rev` from `formal/lakefile.toml`.
2. If `.aeneas/aeneas -version` doesn't already report that tag, downloads the matching release
   bundle (charon, charon-driver, aeneas, the Lean backend) for the current platform from GitHub
   into `.aeneas/`, and verifies it against `trusted/aeneas-bundle.sha256`.
3. Installs the Rust nightly toolchain that `charon-driver` was built against, from the bundle's
   `rust-toolchain` file.
4. Copies the bundle's `backends/lean/lean-toolchain` to `formal/lean-toolchain`, so Lean matches
   too, and seeds `formal/.lake/packages/aeneas` with the bundle's prebuilt Aeneas Lean library.

Running it again does nothing if the right version is already installed.

## Charon settings

What gets translated is set in `crates/rmcp/Cargo.toml`, not in the script:

```toml
[package.metadata.charon]
start_from = ["my_crate"]
# Items we will never verify: not translated at all.
exclude = [
  "my_crate::some_module::{impl core::fmt::Debug for _}",
]
# Items verification relies on but which we deliberately do not translate.
opaque = []
```

- **`exclude`** is for things we have no interest in verifying, such as `Debug` and `Hash` impls,
  marker-trait impls, and other code outside the scope of the specs. Excluded items are not
  translated, and nothing we verify may depend on them.
- **`opaque`** is almost never used. An item is made opaque only when it **cannot be translated and
  there is no useful Rust model** we could patch in. Its Lean signature is then generated without a
  body, and we state its behaviour in `formal/trusted/Rmcp/FunsExternal.lean`, as a definition (an
  exact model, or `ok` of an `opaque` value). Every opaque item adds to the trusted base, so it
  needs a strong justification and the same review as an external model. The default answer to a
  translation problem is a patch, not `opaque`.

Each entry has a comment saying why it is there. Entries are Charon name patterns, such as
`my_crate::module::Type::method` or `my_crate::module::{impl core::fmt::Debug for _}` (every `Debug`
impl in a module). For the full pattern syntax and the other options, see the
[Charon documentation](https://github.com/AeneasVerif/charon) and `charon cargo --help` for the
pinned version.

## Translating

From the repository root:

```bash
scripts/aeneas-install.sh      # once, and after bumping the Aeneas rev
scripts/aeneas-translate.sh    # after any change to src/, patches, or Charon settings
```

`scripts/aeneas-translate.sh`:

1. Checks that `.aeneas/` matches the `rev` in `formal/lakefile.toml` (otherwise asks you to run the
   install script).
2. Runs `scripts/apply-patches.sh`, which `rsync`s the crate into `.llbc/work/` (leaving out
   `target/`, `formal/`, `.aeneas/`, `.llbc/`, `.git`, `.claude/`) and applies every
   `formal/trusted/patches/*.patch` **one after the other**, in the order of its number prefix,
   without fuzz (`patch -p1 -F 0`), stopping if any patch fails. It is a separate script so CI can
   build the same copy to run the crate's tests without charon or aeneas.
3. Runs `charon cargo --preset=aeneas` on the patched copy for the single target and features we
   verify, writing `.llbc/<crate>.llbc`. Charon reads its settings from `Cargo.toml`.
4. Runs `aeneas -backend lean -split-files -emit-json` on the LLBC, writing the generated Lean
   (`Rmcp/Types.lean`, `Rmcp/Funs.lean`) and `translation.json` (needed if another crate later
   reuses this translation with `-extern-crate`).

**Configuration.** The target triple, the cargo features and the `--config` options (overflow
checks and debug assertions on) are fixed in the script; **the proofs hold only for that
configuration**. They are listed in
["Translated configuration"](#translated-configuration) and stated in the module
docstring of every spec file. So that nothing else changes the build, the script refuses build-
changing environment variables, an unpinned `rustc`, `.cargo/config` files and `[profile]`/
`[patch]`/`[replace]`/`cargo-features` in the manifests, and it fails on any deviation in the
output (non-crates.io dependency, unpinned `build.rs`, Charon or Aeneas errors, an item that
breaks the `exclude`/`opaque`/`start_from` lists, a `_` glob of `start_from` not matching exactly
one item except the `MULTI` entries, an impl pattern `{impl Trait for Type}::method` not naming
exactly one local function (an `IMPL_MULTI` entry: exactly its listed ones), a missing target,
`sorry`, a version mismatch). The exact lists are in ["Translated
configuration"](#translated-configuration) and the header of `scripts/aeneas-translate.sh`. Do not
work around a refusal; fix its cause.

**Scratch runs.** Aeneas writes into `$RMCP_LLBC_DIR/out` and the script copies the output to
`formal/translation/` (or `$RMCP_TRANSLATION_DEST`) only after the checks pass. For a scratch run,
set `RMCP_SOURCE_ROOT`, `RMCP_LLBC_DIR` and `RMCP_TRANSLATION_DEST` together and use a new or empty
work directory; the directory rules of `scripts/llbc-dir-guard.sh` are in
["Scratch runs and the Lean build"](#scratch-runs-and-the-lean-build).

**Translate carefully.** The goal is to translate everything possible. Work through the Charon and
Aeneas output item by item, and don't accept silent losses: after every run, check that every
target (every public item we care about) appears in `Funs.lean` with a real body. Rerun the
translation after each change and commit the regenerated output together with the patches and
settings that produced it. To learn how Aeneas translates Rust into Lean, see the
[Aeneas documentation](https://github.com/AeneasVerif/aeneas/tree/main/documentation).

## When translation fails

Do not work around a translation problem in generated Lean. For each error or skipped item:

1. **Out of scope:** add it to `exclude` in `[package.metadata.charon]`, with a comment giving the
   reason. Nothing verified may depend on an excluded item.
2. **In scope:** write a translation patch
   ([`../trusted/patches/README.md`](../trusted/patches/README.md)), or fix the problem upstream in
   Charon or Aeneas.
3. **Last resort:** `opaque`, only when the item cannot be translated and there is no useful Rust
   model to patch in. Its behaviour then becomes an external model in `FunsExternal.lean`, so it
   needs a strong justification and the same review as an external model.

If no change within the project's scope resolves the blocker, record it with a minimal reproducer
in "Open items" of [`README.md`](../README.md#open-items) (or an issue). Excluding a
target from the project needs the user's decision (plan Section 2.3); re-adding an excluded
function needs a recorded requirement change and a translation run showing the blocker resolved.

## Calls into other crates

Aeneas only translates the crate itself. Anything it calls from outside (the opaque
`request_state_wire::prim` functions, `now_ms`, standard-library operations without an Aeneas
model, functions from other crates, opaque items) has no Lean body and needs an external model
([External models](../CONTRIBUTING.md#external-models)). Calls into other crates can be handled in
two ways:

- Leave them as externals with models. This is cheap, but every function adds to what must be
  trusted.
- Translate the dependency too, and reuse its translation with `-extern-crate NAME=PATH` (see the
  Aeneas README section
  [Translating crates which depend on each other](https://github.com/AeneasVerif/aeneas#translating-crates-which-depend-on-each-other)).
  This is more work, but the calls are then verified rather than assumed.

Decide this per dependency, based on how much of the crate's behaviour flows through it. Where a
model is generally useful (most std functions), prefer adding it to the Aeneas standard library
upstream, so it stops being an external model here.

## CI

Three workflows run on every relevant PR, and a PR is ready only when all three pass:
`aeneas-translation.yml` (the committed translation equals a fresh one, so stale translations and
hand edits fail; then the ORIGINAL linkage check), `lean-build.yml` (build and `claims` in one job, `sources`
before any project Lean code runs; `build-log`, `axioms` and `aeneas-archive` on the uploaded
output in a second, fresh job), and `patched-tests.yml` (the crate's library tests on the patched
copy, with `register_tool` for the patches' `#[verify::…]` attributes: evidence that the patches
preserve behaviour). Together they guarantee that what is proved is the translation of the Rust
code in the repo, and that the patches don't change its behaviour.

`scripts/check-original-linkage.sh` decides whether a record may say `linkage: ORIGINAL`: it
translates the unpatched source and requires the result to elaborate identically to the committed
translation for those targets (plan Section 19). Its steps and stated limits are in
["The linkage check"](#the-linkage-check).

Trigger paths, the two-job design of `lean-build.yml`, and the residual limits CI accepts (build-time
code can forge the artifact; models are invisible to the locks; `Specs` imports `Proofs`; Mathlib
oleans are not digest-checked; a fake `rustc`; crafted `.olean` files) are in
["What CI checks"](#what-ci-checks). Review is the barrier for what CI cannot see.
