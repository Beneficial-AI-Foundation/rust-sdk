# Formal verification of selected rmcp SDK functions

## What this is

This directory is a Lean 4 project that proves functional correctness of selected functions of
the Rust MCP SDK `rmcp` (`crates/rmcp/`). The Rust code is translated to Lean with
[Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas);
each guarantee is a Lean theorem about the translated function: the call does not panic (no
failure, overflow or out-of-bounds access) and its result satisfies the stated postcondition. The
proofs hold for one pinned upstream commit, one translated configuration and the trusted base
listed in [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md).
Every SDK `*.rs` file stays byte-identical to upstream `7caec76`; Rust changes needed for the
translation live only in translation patches applied to a copy.

Start with [`specs/README.md`](specs/README.md), the plain-English index of every guarantee. To
contribute (workflow, style, PR format, review checklist), read [`CONTRIBUTING.md`](CONTRIBUTING.md).

## Headline guarantees

Lean proves, for ten areas of `rmcp` (the request-state codec, the JSON-RPC model, transports
and SSRF address checks, the `request_state.rs` and `skill.rs` APIs, the OAuth metadata
resolver and issuer checks, the SEP-2243 header encoding, the elicitation schema builders, the
`_meta` helpers and the task model), that each translated call does not panic and returns what
its statement says: 622 restated theorems. The project declares no trusted axiom and no
native-code axiom; what it trusts is listed in [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md).
Eighteen upstream bugs were found on the way (below).

## The contract

All results are about upstream `rmcp` commit `7caec762799bece6fba38e4298b8ca7db8bac12c`
(`origin/main`; every SDK `*.rs` file in this repository is byte-identical to it), translated in
the configuration of [`docs/TOOLCHAIN.md`, "Translated
configuration"](docs/TOOLCHAIN.md#translated-configuration). *Linkage* says what was translated:
`ORIGINAL` means the unmodified upstream source (checked by `scripts/check-original-linkage.sh`, see
[`docs/TOOLCHAIN.md`, "The linkage check"](docs/TOOLCHAIN.md#the-linkage-check)); `patch-0N` means
the copy with translation patches 01 to 0N applied (see the [patch
registry](trusted/patches/README.md#registry)). Every listed function has a signed-off specification
and a checked proof, restated as `theorem Theorems.…` in a spec file with a `#guard_msgs` axiom
check. Each statement is indexed in plain English in [`specs/README.md`](specs/README.md).

| Area | IDs | Statements | Linkage | Index |
|---|---|---|---|---|
| Request-state wire format and codec (Phase 1) | W01–W15, E01–E04, E07–E11, E09a | 89 for Phase 1, Phase 2 and `request_state.rs` together | `patch-01` | [internal](specs/README.md#internal-guarantees) |
| JSON-RPC model, transports, metadata-address checks, compositions (Phase 2) | M01–M14, T01–T08, A01–A03, C01–C05 | (with Phase 1) | `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Public `request_state.rs` API | R01–R15 (internal R10a, R10b) | (with Phase 1) | R01–R08 `patch-01`; R09–R15 `patch-03` | [public](specs/README.md#public-guarantees) |
| Public `skill.rs` API | K01–K20 | 51 | 13 `ORIGINAL`; K05–K07, K13–K16 `patch-04` | [public](specs/README.md#public-guarantees) |
| Metadata address resolver | N01, N03–N11 | 64 | N01, N08 `ORIGINAL`; others `patch-05` | [internal](specs/README.md#internal-guarantees) |
| OAuth metadata-URL and issuer checks | A04–A10 | 81 | `patch-06` | [internal](specs/README.md#internal-guarantees) |
| SEP-2243 header-value encoding (`mcp_headers.rs`) | G01–G04 | 39 | `patch-07` | [internal](specs/README.md#internal-guarantees) |
| Elicitation schema builders | X01–X75 | 109 | 65 `ORIGINAL`; 10 `patch-08` | [public](specs/README.md#public-guarantees) |
| `_meta` helpers (`meta.rs`) | Y01–Y27 | 44 | Y01, Y09, Y24 `ORIGINAL`; 24 `patch-09` | [public](specs/README.md#public-guarantees) |
| Task model (`task.rs`) | Q01–Q16 | 28 | Q09 `patch-10`; 15 `ORIGINAL` | [public](specs/README.md#public-guarantees) |
| Laws of the trusted models | `Theorems.External.*` | 117 | — | [internal](specs/README.md#internal-guarantees) |

The statement counts are restated theorems (622 in all: 185 about the top-level public API, 77
about intermediate public functions and the skills and elicitation models, 243 about private,
crate-internal or patch-only functions, 117 laws of the trusted models; `specs/README.md`, "At a
glance"). The Rust functions of each group:

| Group | IDs | Rust functions | Linkage |
|---|---|---|---|
| Request-state wire format and codec (Phase 1) | W01–W15, E01–E04, E07–E11, E09a | `model::request_state_wire::{b64_len, key_length_ok, check_kid_len, bytes_eq, next_dot, component_count, version_of, parse_rs1, parse_rs2, transcript_v1, transcript_v2, decode_expiry, is_expired, open_frame, frame}`; `RequestStateCodec::{open_authenticated_body, b64_len, validate_key_length, validate_config_kid, seal_rs1, seal_rs2, open_rs1_at, rs1_fallbacks_verify, open_rs2_at, open_at}`; round trips `frame_roundtrip`, `rs1_roundtrip`, `rs2_roundtrip`, `open_at_roundtrip_rs1`, `open_at_roundtrip_rs2` | `patch-01` |
| JSON-RPC model (Phase 2) | M01–M14 | `JsonRpcMessage::{into_request, into_response, into_notification, into_error, into_result}`, `NumberOrString::{numeric_string_value, matches_response_id}`, `TaskStatus::is_terminal`, `SamplingContent::{into_vec, is_empty, len, first}`, `Reference::{as_prompt_name, as_resource_uri}` | `ORIGINAL` |
| Transports (Phase 2) | T01–T08 | `SseEventSizeLimiter::{check_limit, finish_line, observe}`, `async_rw::{without_carriage_return, is_standard_notification, is_standard_method}`, `tower::{default_port, AllowedPort::matches}` | `ORIGINAL` |
| Metadata-address checks (Phase 2) | A01–A03 | `AuthorizationManager::{embedded_ipv4, is_disallowed_metadata_ipv4, is_disallowed_metadata_ipv6}` | `ORIGINAL` |
| Compositions (Phase 2) | C01–C05 | SSE chunk append (C01), SSE bound at chunk boundaries (C02), `into_result` from `into_response`/`into_error` (C03), no SSRF bypass through embedded IPv4 (C04), every standard notification is a standard method (C05), plus the joint lemmas | `ORIGINAL` |
| Public `request_state.rs` API | R01–R08 | `SealOptions::{new, associated_data, ttl}`, `RequestStateCodec::{new, new_unchecked, try_new, open, open_with}` | `patch-01` |
| | R09–R15 (and internal R10a, R10b) | `seal`, `seal_with`, `with_rs1_signing`, `with_rs1_fallback`, `open_json`, `open_json_with`, `new_with_keyring`; R10a the private `seal_at` at an explicit time, R10b `seal_at` then `open_at` | `patch-03` |
| Public `skill.rs` API | K01–K20 (51 statements) | all twenty public functions of `model/skill.rs` | K01–K04, K08–K12, K17–K20 `ORIGINAL`; K05–K07, K13–K16 `patch-04` |
| Metadata address resolver | N01, N03–N11 (64 statements) | `AddressClass::of` (N01), `MetadataAddressResolver::{new, with_lookup, with_proxy_hosts, allowing_private_addresses, allows_url, is_allowed}`, its `Resolve::resolve` (address filtering part), `literal_ip`, `normalize_host` (N11), and `AuthorizationManager::is_loopback_metadata_host` | N01, N08 `ORIGINAL`; the others `patch-05` |
| OAuth metadata-URL and issuer checks | A04–A10 (79 statements) | `AuthorizationManager::{is_http_url, is_disallowed_metadata_host, is_allowed_metadata_url, resolve_resource_metadata_url}`, the checks of `validate_authorization_response_issuer`, `validate_authorization_metadata_issuer`, `validate_resource_metadata_resource` (as the patch-06 helpers `check_*`; the one-line `validate_*` wrappers are not verified), with their callees | `patch-06` |
| SEP-2243 header-value encoding | G01–G04 (39 statements) | `transport::common::mcp_headers::{requires_base64, is_tchar, encode_header_value, decode_header_value}`, with the round trip (decode after encode gives the value back) and header safety of every encoded value | `patch-07` |
| Elicitation schema builders | X01–X75 (109 statements) | the builders of `model/elicitation_schema.rs`: `StringSchema::{new, email, uri, date, date_time, title, description, with_length, length, min_length, max_length, format, with_default}`, `IntegerSchema::{new, with_range, range, minimum, maximum, title, description, with_default}`, `BooleanSchema::{new, title, description, with_default}`, `EnumSchemaBuilder::{title, description, untitled, enum_titles}` and the single/multi-select `new`, `multiselect`, `single_select`, `with_default`, `min_items`, `max_items`, `build`, `EnumSchema::builder`, `ElicitationSchema::{new, with_required, with_title, with_description, with_schema, builder}`, and `ElicitationSchemaBuilder::{new, property, required_property, mark_required, title, description, build, build_unchecked}` with the 22 typed property helpers X49–X70 (all but the float ones); with the builder invariants and the consistency of every built schema | X29, X32, X33, X35–X38, X40, X74, X75 `patch-08`; others `ORIGINAL` |
| `_meta` helpers | Y01–Y27 (44 statements) | `MetaObject::{new, get_traceparent, set_traceparent, get_tracestate, set_tracestate, get_baggage, set_baggage, extend}`, `RequestMetaObject::{new, with_progress_token, with_client_context, get_progress_token, set_progress_token, protocol_version, set_protocol_version, client_info, set_client_info, client_capabilities, set_client_capabilities, log_level, set_log_level, missing_required_keys, extend}`, `NotificationMetaObject::{new, subscription_id, set_subscription_id, extend}` of `model/meta.rs`, with the get-after-set round trips (the `Implementation`/`ClientCapabilities` serde outcomes opaque, unopened) | Y01, Y09, Y24 `ORIGINAL`; others `patch-09` |
| Task model | Q01–Q16 (28 statements) | `Task::{new, with_status_message, with_ttl_ms, with_poll_interval_ms}`, `TaskPayload::status`, `DetailedTask::{new, status}`, the wire conversions `From<DetailedTask> for DetailedTaskWire` and `TryFrom<DetailedTaskWire> for DetailedTask` (private wire type), `CreateTaskResult::{new, with_meta}`, `GetTaskResult::new`, `TaskAckResult` (`Default`, `new`), `ResultType::{is_complete, is_task}`, with the wire round trip and the `Task::new` conversion order | Q09 `patch-10`; others `ORIGINAL` |

Statements about top-level public functions (`pub` and called by no other verified function; human
decision 2026-11-28) are in `specs/Specs/`; the statements about intermediate public functions (R05,
R08, R10, R14, K04, K07, K12–K15 and the 11 intermediate elicitation builders X01, X02, X14, X16,
X22, X25, X30, X46, X47, X48, X74, and the 8 intermediate `_meta` helpers Y08, Y09, Y13–Y15,
Y17–Y19, and Q05, Q13 of `task.rs`, called by a top-level one), private, crate-internal and
patch-only functions (including M06, M07, T01–T08, A01–A10, G01–G04 and the N group) and the laws of
the external models are in `proofs/Proofs/Internal/` (see "Layout"). E05 and E06 are unassigned IDs
(they belonged to `mac_v1`/`mac_v2`, which patch 01 deletes).

## Bugs found

Eighteen bugs (H7–H20, H22–H25), all in upstream `7caec76`, none **reported upstream yet**
(reporting needs the project owner's go-ahead; H9 is to be reported privately first). The
statements describe the code as it is. Each bug, its source lines, the statements that show it
and the cycle that found it: [`docs/FINDINGS.md`](docs/FINDINGS.md).

- **H7:** the `async_rw` method lists miss six core MCP names.
- **H8:** `is_disallowed_metadata_ipv4` does not block `240.0.0.0/4`.
- **H9:** a recorded issue in the authorization-server metadata issuer check (A09), under private
  disclosure; details withheld until it is reported.
- **H10:** with private addresses allowed, cloud metadata endpoints in private ranges pass.
- **H11:** some special-purpose IPv6 and IPv4 forms are `Public`.
- **H12:** the URL check (A06) falsely refuses targets the resolver policy accepts.
- **H13:** the resource-identifier check is looser than RFC 9728 §3.3.
- **H14:** the resolver allows a blocked base literal's own address.
- **H15:** the issuer comparison tolerates a root trailing `/`.
- **H16:** the cloud-metadata host-name list has three names.
- **H17:** `decode_header_value` is not the exact inverse of `encode_header_value`.
- **H18:** list characters travel bare.
- **H19:** `ElicitationSchemaBuilder::build` accepts a schema with no property.
- **H20:** the required list keeps duplicates and names that are not properties.
- **H22:** a multi-select enum accepts `min_items` above the number of values and duplicate
  defaults.
- **H23:** `string_property` is documented as required but is not.
- **H24:** a `DetailedTask`'s status can disagree with its payload.
- **H25:** the result types can serialize a `resultType` their own decoders reject.

Recorded behaviours, not bugs (details in
[`docs/FINDINGS.md`](docs/FINDINGS.md#recorded-behaviours-not-bugs)):

- request-state codec: `new_unchecked` and the deprecated `new` accept a key of any length;
  `rs1_fallbacks_verify` panics if an rs1 fallback id is not a key (the keyring constructors
  prevent it);
- elicitation builders (decision XS4): `ElicitationSchema::with_required` stores any names and
  turns an empty list into `Some([])`; `required_enum_schema`/`optional_enum_schema` store an
  unchecked `EnumSchema`;
- elicitation builders (H21, decision XS7): the single setters `min_length`, `max_length`,
  `minimum`, `maximum` and the defaults accept `min > max` and a default outside the range;
- `meta.rs` S1–S5 (decision YS2): byte-order version comparison, a stored `""` version counts as
  present, the capabilities check is the serde decoder, `{"debug": null}` decodes to `Debug`,
  floats go through the `f64`-to-`i64` conversion;
- `task.rs` (decision QS2): `TryFrom<DetailedTaskWire>` drops wire fields that do not match the
  status; `DetailedTask::new` replaces the task's status; `Task::with_ttl_ms` always sets `Some`
  although its doc says `None` means unlimited retention.

## Quick start

From the repository root (details and the guard checks in
[`docs/TOOLCHAIN.md`, "Commands"](docs/TOOLCHAIN.md#commands)):

```bash
scripts/aeneas-install.sh                          # pinned Charon, Aeneas, Rust nightly, Lean
scripts/aeneas-translate.sh                        # patch a copy, translate into formal/translation/
(cd formal && lake exe cache get && ../scripts/lean-guard.sh sources)
(cd formal && lake build --wfail Defs Proofs Specs Rmcp RmcpExternal)
(cd formal && ../scripts/lean-guard.sh axioms)    # only after a successful build
scripts/check-original-linkage.sh <scratch-dir>    # ORIGINAL linkage check
```

## What is proved and how it is built

Each guarantee is a Lean theorem about the Aeneas translation of a Rust function: the call does
not panic (no failure, overflow or out-of-bounds access) and its result satisfies the
postcondition, under the stated premises. The Rust code is translated by Charon and Aeneas from
a patched copy of the crate (`scripts/aeneas-translate.sh`); the translation is committed and
regenerated byte for byte by CI; proofs are checked by Lean's kernel, and `scripts/lean-guard.sh`
audits the sources, the build log and every constant's axioms.

**What `patch-0N` means for the claim.** The `patch-01` results are about upstream plus the
`request_state_wire` refactor of translation patch 01 (rule **D2**, the "D2 fallback": the refactor
did not land in the SDK source, so it is a translation patch applied only to the translated copy).
The link between the patched and the unpatched code is tested, not proved: the patch's byte-identity
regression tests run on the patched copy (`patched-tests.yml`), and a differential run of upstream
against the patched copy found no difference. If the refactor lands upstream, patch 01 can be
deleted and these targets can become `ORIGINAL`. Patches 03, 04, 05, 06, 07, 08 and 09 are small
behaviour-preserving rewrites (each hunk is explained in the patch header).

**Toolchain.** Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust `nightly-2026-11-25`,
Lean `v4.36.0` (human decisions AU1–AU3); the history of the toolchain and what the upgrade of
2026-11-29 changed are in [`docs/TOOLCHAIN.md`, "Toolchain"](docs/TOOLCHAIN.md#toolchain).

**Axioms.** Every `#print axioms` list is within `[propext, Classical.choice, Quot.sound]` (Lean's
standard axioms; some lists are shorter). `trusted/axioms.lock` and `trusted/native-axioms.lock`
are empty: the project declares no trusted axiom, and no constant depends on a native-code axiom.
`scripts/lean-guard.sh axioms` checks this over every project constant (see
[`docs/TOOLCHAIN.md`, "Commands"](docs/TOOLCHAIN.md#commands)).

## Layout

| Path | Library | Contents |
|---|---|---|
| `README.md` | — | this file: the contract, bugs found, quick start, what is proved, open items |
| `CONTRIBUTING.md` | — | how to contribute: workflow, style, PR format |
| `docs/` | — | `TRUSTED_BASE.md`, `FINDINGS.md`, `TOOLCHAIN.md`, `REVIEW_CHECKLIST.md`, `DECISIONS.md` |
| `translation/` | `Rmcp` | generated by Aeneas, never edited by hand |
| `trusted/` | `RmcpExternal` | `patches/` (translation patches 01, 03–10 and the test-only patch 02; `README.md`: rules, registry, lifecycle); `Rmcp/` (hand-written external models: definitions, structures and `opaque` constants, no axiom); `evidence/README.md` (justification of each external model, its Rust sources and tests, and the map of upstream tests); `aeneas-bundle.sha256` (expected digests of the Aeneas release assets); `axioms.lock`, `native-axioms.lock` (both empty); `translation-pins.txt` |
| `specs/` | `Defs`, `Specs` | the top-level public API only (public functions called by no other verified function): `README.md` (index of every guarantee), the definitions used by public statements (`Defs/`), the public spec files (`Specs/`); `Drafts/` is in no library |
| `proofs/` | `Proofs` | proofs; laws of the external models (`Proofs/External/`); internal spec files for intermediate public functions (called by a top-level one), private, crate-internal and patch-only functions and the model laws (`Proofs/Internal/`, same format as `specs/Specs/`); definitions used only by them (`Proofs/Defs/`) |

`formal/specs/` holds only specifications of top-level public functions: `pub` in upstream rmcp
(human decision 2026-11-24) and called by no other verified function (human decision 2026-11-28).
Everything else, including the public functions that a top-level one calls, is specified in
`proofs/Proofs/Internal/`.

`Rmcp` and `RmcpExternal` are declared in `lakefile.toml` but are not default targets
(`lake build Rmcp RmcpExternal` builds them); `lake build` builds `Defs`, `Proofs` and `Specs`.
The proof modules import `Rmcp.Funs` (and so `Rmcp.FunsExternal`), so `lake build` builds both
and the `axioms` check audits both through that import. Making them default targets is a change
of `lakefile.toml` by the lead; nothing blocks it.

## Not covered

- `JsonRpcMessage::insert_extension` (`meta.rs` lines 700–719): generic over `T: Clone + Send + Sync
  + 'static`, it inserts into the `http::Extensions` type map of a request or notification, keyed by
  `TypeId` and holding boxed trait objects, which have no model here; and
  `RequestMetaObject::static_empty`, `NotificationMetaObject::static_empty` (`pub(crate)`, lines
  433–436 and 622–625: a `&'static` empty map through a `static OnceLock`, global synchronised
  state; called only by the `GetMeta::get_meta` impls, which are not targets). Human decision YD3.
- In `model/task.rs` (decision QD3): the hand-written `Serialize`, `Deserialize` and `JsonSchema`
  impls of `DetailedTask` (lines 247–270; `Deserialize` runs Q09 and maps its error with
  `serde::de::Error::custom`), the `resultType` checks inside the custom `Deserialize` impls of
  `CreateTaskResult` and `TaskAckResult` (generic serde code; their logic is Q16 `is_task` and Q15
  `is_complete`), `Default for ResultType`, `ResultType::{as_str, is_input_required}`, the other
  `ResultType` trait impls (`Serialize`, `Deserialize`, `Display`, `model.rs` lines 1064–1091), the
  derived `Default for Task`, and the contents of an `InputRequest` (opaque type, decision QD1); the
  full list is in the module docstring of the `task.rs` spec file.
- `seal_json`, `seal_json_with` (R16–R17): excluded, blocked upstream (Aeneas does not support the
  mutually recursive `serde_core::ser` traits; they would also need the variant-constructor
  workaround of patch 03 hunk 2). Also excluded: `Error` for `RequestStateError`, the
  `Debug`/`Display` impls of `RequestStateError` and `RequestStateCodec`, and the derived `Debug`
  impls (the Charon `exclude` list of `crates/rmcp/Cargo.toml`, each with its reason).
- N02 `SystemResolver::resolve` (dropped, not a target); the async shells of `resolve` and
  `with_lookup`; the bodies of `prim::system_lookup` and `prim::proxy_env_values`; the derived
  `Clone` impls; URL parsing.
- The callers of the verified functions, URL and HTTP parsing, `async` code, DNS resolution; the
  full MCP protocol (the method lists are core protocol only, extensions are out of scope).
- Cryptographic security (HMAC unforgeability), constant-time behaviour, the correctness of the
  `hmac`, `sha2`, `base64`, `zeroize`, `unicode-normalization`, `unicode-general-category`,
  `percent-encoding` and `url` crates; negative round trips (a tampered token is rejected: needs a
  no-collision premise on the opaque HMAC model, deferred).
- Statements relating two clock or environment readings (the clock rule,
  [`docs/TRUSTED_BASE.md`, "Review rules"](docs/TRUSTED_BASE.md#review-rules)).
- The codec-state invariant (`CodecValid`, `CodecFallbacksKnown`, `FallbacksKnown` in
  `specs/Defs/CodecState.lean`) is a premise of the internal statements; it is derived for the
  codecs the verified constructors build (R04–R06, R15; R11/R12 preserve it).
- Allocation failure and the inputs of [`docs/TRUSTED_BASE.md`, "Stated exceptions of the external
  models"](docs/TRUSTED_BASE.md#stated-exceptions-of-the-external-models).
- Any configuration other than the one in
  [`docs/TOOLCHAIN.md`, "Translated configuration"](docs/TOOLCHAIN.md#translated-configuration).

## Open items

- **`_meta` helpers of `meta.rs` (Y01–Y27)**: translated (patch 09; Y01, Y09, Y24 `ORIGINAL`, the
  other 24 `patch-09`), specified (44 statements, signed off 2026-11-29, decision YS1) and proved;
  S1–S5 are recorded behaviours (YS2). Still open: the draft upstream Aeneas issues in
  `trusted/issues/aeneas-meta.md`, not filed.
- **Task model of `task.rs` (Q01–Q16)**: translated (patch 10; Q09 `patch-10`, the other 15
  `ORIGINAL`), specified (28 statements, signed off 2026-11-29, decision QS1) and proved; bugs H24,
  H25 and recorded behaviours (QS2). Still open: the draft upstream Aeneas issues in
  `trusted/issues/aeneas-task.md`, not filed.
- **Elicitation schema builders (X01–X75)**: translated (patch 08, 65 `ORIGINAL`, 10
  `patch-08`), specified (109 statements, signed off 2026-11-28) and proved. Still open: the draft
  upstream Aeneas issues (undefined float types, `keys().cloned().collect()`, `Cow<'static>` in a
  loop, generated `Map`/`Zip` iterator fields) in `trusted/issues/aeneas-elicitation-schema.md`,
  not filed; its issue 6 (an internal error on the original `with_default` loop) is not reduced to
  a small reproducer.
- **CI has not run on GitHub** (nothing pushed yet). The three workflows (`lean-build.yml`,
  `aeneas-translation.yml`, `patched-tests.yml`) were checked locally only. Every `ORIGINAL`
  linkage (Phase 2, the 13 ORIGINAL `skill.rs` targets, N01, N08, the 65 ORIGINAL elicitation
  targets, Y01, Y09, Y24, the 15 ORIGINAL `task.rs` targets) rests on local runs of
  `scripts/check-original-linkage.sh` until its first CI run. Still to do after the push: show
  each CI check failing once on a throwaway branch, and reproduce the results from a fresh clone.
- **Project owner and budget (H5)**: not named. The spec owner is Hoang Le Truong.
- **Upstream reports of H7–H20, H22–H25**: need the owner's go-ahead (H9 privately first).
- **No shared verification lockfile**: `Cargo.lock` is not committed, so `aeneas-translation.yml`
  and `patched-tests.yml` each resolve their own. Pinned crates and sources are identical by
  check; unpinned transitive crates could differ. Committing a shared lockfile is a human
  decision.
- **Mathlib oleans** are not digest-checked (open scope question, see
  [`docs/TOOLCHAIN.md`, "Toolchain"](docs/TOOLCHAIN.md#toolchain)).
- **`external_code` in `scripts/lean_guard.py`** does not treat `«…»` identifiers as one unit, so a
  `«"»` can shift its view of literals in `trusted/` (layer (1) of the `rmcp`-namespace rule;
  layer (2) is authoritative). Fixing it is a follow-up.
- **Clippy with the widened features** fails on unused upstream helpers (`dead_code`); run clippy
  with `--features request-state`.
- **Candidate lemma** (not a signed-off statement): `∀ cap ≥ 1, Defs.Sse.observe cap (init m) h =
  historyOutcome cap m h`, checked only on finite cases in `Defs/Sse.lean`.
- **Linkage pre-check**: an expected outcome per text negative-control case (review finding a5-5)
  is deferred.
- **Accepted limits** listed under [`docs/TOOLCHAIN.md`, "What CI
  checks"](docs/TOOLCHAIN.md#what-ci-checks) (build-time code, `Specs` importing `Proofs`,
  no lock over the external models, unenforced `RmcpExternal` imports).
- `Rmcp` and `RmcpExternal` are not default targets (see "Layout").

## Further reading

- [`specs/README.md`](specs/README.md): the plain-English index of every guarantee.
- [`CONTRIBUTING.md`](CONTRIBUTING.md): process, layout and library rules, spec and proof style,
  building and checking, PR workflow, AI contributions.
- [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md): patches, Charon settings, external models and
  their stated exceptions, review rules, the `trusted/` namespace rule, tools.
- [`docs/FINDINGS.md`](docs/FINDINGS.md): the bugs found and the recorded behaviours in full.
- [`docs/TOOLCHAIN.md`](docs/TOOLCHAIN.md): toolchain, translated configuration, commands, the
  linkage check, what CI checks.
- [`docs/REVIEW_CHECKLIST.md`](docs/REVIEW_CHECKLIST.md): the checklist of every review.
- [`docs/DECISIONS.md`](docs/DECISIONS.md): the human and lead decisions cited by ID, and the
  archive.
- [`trusted/patches/README.md`](trusted/patches/README.md): the patch rules, the registry, adding
  a patch, upgrading Aeneas.
- [`trusted/evidence/README.md`](trusted/evidence/README.md): the evidence behind each external
  model; [`trusted/issues/`](trusted/issues/): the drafted Aeneas/Charon issues.
