# What is verified: index of the guarantees

> **At a glance.** Lean proves, for 25 Phase 1 and 25 Phase 2 Rust functions of `rmcp`, 15 public
> functions of `request_state.rs` (R01–R15), the 20 public functions of `skill.rs` (K01–K20), the
> OAuth metadata-address resolver (N01, N03–N11), the OAuth metadata-URL and issuer checks
> (A04–A10), the SEP-2243 header-value encoding (G01–G04), the 75 public elicitation schema builders
> of `elicitation_schema.rs` (X01–X75), the 27 `_meta` helpers of `meta.rs` (Y01–Y27), the task
> model of `task.rs` (Q01–Q16), the tool model of `tool.rs` (L01–L18), the resource model of
> `resource.rs` (U01–U19), the content model of `content.rs` (B01–B30), the prompt model of
> `prompt.rs` (P01–P14), the MRTR model of `mrtr.rs` (V01–V14), the capability builders of
> `capabilities.rs` (J01–J47), the completion API of `model.rs` (F01–F21), the subscription filter
> API of `model.rs` (Z01–Z13), the initialization and discovery API of `model.rs` (I01–I35), the
> sampling API of `model.rs` (O01–O45), the tool-call API of `model.rs` (D01–D11), the
> request/notification parameter builders of `model.rs` (RP01–RP43), the second half of `model.rs`
> (MH01–MH39), the `Annotations` builders of `model/annotated.rs` (AN01–AN05), the synchronous
> `handler/server` code with the version negotiation of `service/server.rs` (HS01–HS15,
> HS04a–HS04d), the three private `Router` helpers that patch 24 extracts from
> `handler/server/router.rs` (RT01–RT03), the registration and visibility API of `ToolRouter` in
> `handler/server/router/tool.rs` (TRR01–TRR17, TRR07a), the registration API of `PromptRouter` in
> `handler/server/router/prompt.rs` (PRR01–PRR12), the targeted `transport/` helpers (TR01–TR14,
> TR19–TR26, TR30–TR38, TR43, TR44, TR12a, TR12b, TR13a–TR13c), the `Host` and `Origin` checks of
> `streamable_http_server/tower.rs` with the default configuration and its setters (HV01–HV11),
> the protocol-header checks of the same file (PH01–PH11, PHC1–PHC6), four synchronous helper checks
> of `transport/auth/enterprise.rs` (EM01–EM04, EMC1–EMC6; not their callers, among them the
> validation of the token responses), eight synchronous helpers of `handler/server/skill_catalog.rs`
> (SC01–SC08, SCC1–SCC5; not their callers, among them the walk of the skill directory and the file
> reads) and the x-mcp-header annotation checks and request helpers of
> `transport/common/mcp_headers.rs` (PA01–PA10, PAC1–PAC5; not their callers, among them
> `standard_request_headers` and `validate_request_headers`), that under the premises a statement
> states the translated call does not panic and returns what the statement says; for many functions
> a companion statement (`f x = fail …`) also states inputs on which the code fails or panics (e.g.
> `build_unchecked`, bug H20), and the other failing inputs are excluded by premises or are stated
> exceptions ("Not covered"; `../docs/TRUSTED_BASE.md`). Phase 2, 13 of the `skill.rs` functions,
> N01, N08, 65 of the elicitation builders, Y01, Y09, Y24, 15 task-model targets, 17 tool-model
> targets, 19 resource-model targets, 29 content-model targets, 12 prompt-model targets, the 14
> MRTR-model targets, 45 capability-builder targets, 17 completion targets, 10 subscription targets,
> 29 initialization targets, 39 sampling targets, 8 tool-call targets, 37 request/notification
> parameter targets, 37 targets of the second half of `model.rs`, the 5 `Annotations` targets, the
> 10 `handler/server` targets HS03, HS06–HS14, the 5 `PromptRouter` targets PRR01, PRR02, PRR05,
> PRR06, PRR12, the 18 `transport/` targets TR04–TR07, TR09, TR10, TR19, TR30–TR38, TR43, TR44 and
> the 2 enterprise-managed targets EM02, EM04 are upstream `7caec76` unmodified; the others are
> about a copy with translation patches (01 for Phase 1 and R01–R08, 03 for R09–R15, 04 for K05–K07
> and K13–K16, 05 for the resolver, 06 for A04–A10, 07 for G01–G04, 08 for X29, X32, X33, X35–X38,
> X40, X74, X75, 09 for the other 24 `_meta` helpers, 10 for Q09, 11 for L18, 12 for B21, 13 for
> P01, P02, 14 for J30, J44, 15 for F07–F09, F12, 16 for Z03, Z04, Z09 and the patch-only Z03a, 17
> for I04, I16–I19, I22, I16a, I17a and the patch-only I04a, I04b, and RP26, RP27, 18 for O05, O34,
> O42–O45, O34a and the patch-only O34b–O34f, and MH33, 19 for D04, D05, D07, 20 for RP23–RP25,
> RP29, 21 for MH36, 22 for HS01, HS02, HS04, HS04a–HS04d, HS05, HS15, 23 for TR01–TR03, TR08,
> TR11–TR14, TR20–TR26 and the patch-only TR12a, TR12b, TR13a–TR13c, 24 for the patch-only
> RT01–RT03, 25 for TRR01–TRR17, TRR07a, 26 for PRR03, PRR04, PRR07–PRR11, 27 for HV01–HV11 and
> PH01–PH11, 28 for EM01, EM03, 29 for SC01–SC08, 30 for PA01–PA10). 785 guarantees are about the
> top-level public API (`Specs/`: 31 before the skills API, 21 for it, 86 for the elicitation
> builders, 27 for the `_meta` helpers, 15 for the task model, 34 for the tool model, 36 for the
> resource model, 30 for the content model, 27 for the prompt model, 13 for the MRTR model, 45 for
> the capability builders, 43 for the completion API, 26 for the subscription filter API, 47 for the
> initialization and discovery API, 71 for the sampling API, 24 for the tool-call API, 59 for the
> request/notification parameter builders, 70 for the second half of `model.rs`, 9 for the
> `Annotations` builders, 12 for the `handler/server` code, 19 for the targeted `transport/`
> helpers, 16 for the `ToolRouter` registration API, 12 for the `PromptRouter` registration API, 12
> for the configuration of the `Host` and `Origin` checks; public functions that no other verified
> function calls), 195 about the intermediate public functions that another verified function calls
> (with their corollaries and compositions) and the skills and elicitation models, 390 about
> private, crate-internal or patch-only functions and 121 are laws of the trusted models (these
> three in `../proofs/Proofs/Internal/`): 1491 restated theorems (the lemmas about the external
> models in `../proofs/Proofs/External/` are proved but not all restated). The public
> `request_state.rs` API is covered except 2 of its 17 public functions (R16–R17 `seal_json*`,
> excluded, blocked upstream); R09–R15 were signed off by the spec owner on 2026-11-25; the
> `skill.rs` API is covered completely, signed off on 2026-11-25; the 75 elicitation targets X01–X75
> completely, signed off and proved on 2026-11-28 (not translated: the float `NumberSchema` methods,
> the small enum constructors and setters, `from_json_schema`, `from_type`; see "Not covered"); the
> `_meta` helpers Y01–Y27 completely, signed off and proved on 2026-11-29 (not translated:
> `insert_extension`, the `pub(crate)` `static_empty`); the task model Q01–Q16, signed off and
> proved on 2026-11-29 (not covered: the serde and derived impls); the tool model L01–L18, signed
> off and proved on 2026-11-30 (not covered: `Tool::{with_output_schema, with_input_schema}` and the
> derived impls); the resource model U01–U19, signed off and proved on 2026-11-30 (not covered: the
> derived impls and upstream's serde tests); the content model B01–B30, signed off and proved on
> 2026-11-30 (not covered: `ContentBlock::json`, `JsonContent`, the serde and derived impls, and
> that the `as_*` accessors return references); the prompt model P01–P14, signed off and proved on
> 2026-11-30 (not covered: `PromptMessage::{new_image, new_audio}`, the serde and derived impls);
> the MRTR model V01–V14, signed off and proved on 2026-12-01 (not covered:
> `PartialEq for InputRequest`, `Deserialize for InputRequiredResult`, the derived impls and the 20
> `ts_union!` `From` impls of `ServerResult`); the capability builders J01–J47, signed off and
> proved on 2026-12-01 (not covered: the skills functions, `enable_elicitation_schema_validation`,
> the serde and derived impls); the completion API F01–F21, signed off and proved on 2026-12-01 (not
> covered: `CompletionContext::argument_names`, the `RequestParamsMeta` impl of
> `CompleteRequestParams`, the derived impls); the subscription filter API Z01–Z13, signed off and
> proved on 2026-12-02 (not covered: the `RequestParamsMeta` impl of
> `SubscriptionsListenRequestParams`, the derived impls, and Z09 for caller iterators outside the
> Rust-level condition of decisions ZD5–ZD5c); the initialization and discovery API I01–I35, signed
> off and proved on 2026-12-02 (not covered: the `RequestParamsMeta` impl of
> `InitializeRequestParams`, `Display for ProtocolVersion`, the derived, serde and `schemars`
> impls); the sampling API O01–O45, signed off and proved on 2026-12-03 (not covered: the
> `RequestParamsMeta` impl of `CreateMessageRequestParams`, the derived, serde and `schemars` impls,
> the `STOP_REASON_*` constants and the float values of the `f32` setters); the tool-call API
> D01–D11, signed off and proved on 2026-12-04 (not covered: the custom `Deserialize` of
> `CallToolResult`, the `RequestParamsMeta` impl and the derived `Default` of
> `CallToolRequestParams`, the derived, serde and `schemars` impls, what the opaque `serde_json`
> decoders return and the text of a float); the request/notification parameter builders RP01–RP43,
> signed off and proved on 2026-12-04 (not covered: the six `RequestParamsMeta` impls, the custom
> `Deserialize`, `Deref`, `DerefMut` and `JsonSchema` of `SubscriptionsListenResultMeta`, the
> derived, serde and `schemars` impls and the `F64` values; `ListToolsResult` and `ListSkillsResult`
> are MH10–MH13 and MH23–MH26 of the second half of `model.rs`); the second half of `model.rs`
> MH01–MH39, signed off and proved on 2026-12-05 (not covered: the `Deref`/`DerefMut` of
> `TaskStatusNotificationParams`, the six `RequestParamsMeta` impls, the `ts_union!` `From` impls,
> the `const_string!` marker types, the `ConstString::as_str` default and the `VALUE` constants
> (MHD6), the serde, `schemars` and derived impls); the `Annotations` builders AN01–AN05, signed off
> and proved on 2026-12-06 (not covered: `Annotations::for_resource`, `model/extension.rs`, the
> serde, `schemars` and derived impls other than `Default`, the `lastModified` text and any relation
> between two clock readings); the synchronous `handler/server` code HS01–HS15 with HS04a–HS04d,
> signed off and proved on 2026-12-08 (not covered: `Router`, `ToolRouter`, `PromptRouter`, the
> request contexts, the schema caches, the generic `IntoCallToolResult` for `T: IntoContents`, the
> logging side effects and the texts of the opaque warning and error data); the values of the
> `Router` list answers and tools capability, as three private helpers that patch 24 extracts from
> `handler/server/router.rs` (RT01–RT03; proved about the patched copy; not the `Router` methods
> that call them: that they return these values is the patch's argument and the patch-02 RT tests,
> not a Lean theorem), signed off and proved on 2026-12-13 (not covered: the async
> `Router::handle_request` and the synchronous `Router::get_info` that call them, `PromptRouter`
> (its registration API since 2026-12-16, below), `ToolRouter` (its registration API since
> 2026-12-14, below) and the `Router` builders); the registration and visibility API of `ToolRouter`
> with `ToolRoute::name` (TRR01–TRR17, TRR07a; all eighteen functions about the copy with
> translation patch 25, with the notifier modelled as a ghost call counter; HS01 moved to the
> internal statements, decision TRRD11), signed off and proved on 2026-12-14 (not covered: `call`,
> `bind_peer_notifier`, `deferred_peer_notifier`, the `WithToolAttr` builders, `with_route`,
> `with_sync_tool`, `with_async_tool`, `IntoIterator`, `Clone` and `Debug`, `ToolRoute::new`,
> `ToolRoute::new_dyn`, `IntoToolRoute`, `CallToolHandlerExt`, a notifier callback that panics or
> does not return, and the order of a `HashMap`, so results are stated up to order); the
> registration API of `PromptRouter` with `PromptRoute::name` and the identity `IntoPromptRoute` of
> `PromptRoute` (PRR01–PRR12; PRR03, PRR04, PRR07–PRR11 about the copy with translation patch 26,
> the other five about the unmodified source), signed off and proved on 2026-12-16 (not covered:
> `PromptRoute::new`, `PromptRoute::new_dyn`, the `IntoPromptRoute` impls of `(P, H)` and of the
> `#[prompt]` adapter, `IntoIterator`, `Clone` and `Debug`, the async `get_prompt`, and the order of
> a `HashMap`, so results are stated up to order); the targeted `transport/` helpers TR01–TR44 with
> TR12a, TR12b, TR13a–TR13c, signed off and proved on 2026-12-10, the `Host` and `Origin` checks
> HV01–HV11, about the copy with translation patch 27, signed off and proved on 2026-12-18, the
> protocol-header checks PH01–PH11 with the companions PHC1–PHC6, about the copy with translation
> patch 27, signed off and proved on 2026-12-20 (PH11 exact for its version gate and its
> `initialize` branch, its tail relative to an opaque tool-name reader and outcome) and the
> synchronous checks EM01–EM04 of `transport/auth/enterprise.rs` with the companions EMC1–EMC6, EM01
> and EM03 about the copy with translation patch 28, signed off and proved on 2026-12-23 (EM01
> relative to the opaque `url` parser, EM03 up to the order of the set) (not covered: the other
> `transport/` functions, among them the rest of `transport/auth/enterprise.rs` (EMD1), the client
> worker and the async `handle*` methods of the `tower` service,
> `mcp_headers::validate_request_headers`, request `_meta` through `Extensions` (opaque; the
> protocol-header statements hold for every stored `_meta`), the bytes of response bodies, the URI
> parser, HV07 and HV09 for caller iterators outside the Rust-level condition of decisions ZD5–ZD5c,
> and the freshness and unpredictability of session ids); the synchronous helpers SC01–SC08 of
> `handler/server/skill_catalog.rs` with the companions SCC1–SCC5, all about the copy with
> translation patch 29, signed off and proved on 2026-12-25 (not covered: their callers, among them
> the walk of the skill directory and the file reads, the other functions of the file and the file
> system itself, SCD1); and the x-mcp-header annotation checks and request helpers PA01–PA10 of
> `transport/common/mcp_headers.rs` with the companions PAC1–PAC5, all but PAC5 (about the
> definitions alone) about the copy with translation patch 30, signed off and proved on 2026-12-28
> (not covered: their callers, among them `standard_request_headers` and `validate_request_headers`,
> and `header_str`, PAD1). Main trust items: Charon/Aeneas/Lean, the translated configuration,
> patches 01 and 03–30 (27 signed off by HVD6, its PH hunks by PHD15, 28 by EMD12, 29 by SCD9, 30 by
> PAD12), the hand-written models (including the one clock reading of `open`, `open_json`, `seal`
> and `with_timestamp_now`, and the opaque SHA-256, NFKC and General_Category functions); no
> native-code assumption remains (35 were locked until the Aeneas upgrade of 2026-11-24, which is
> reviewed and re-signed by the spec owner 2026-11-24). Ninety-two bugs found (H7–H20, H22–H99;
> `../docs/FINDINGS.md`, "Bugs found"), four of them (H19, H20, H22, H23) in the elicitation
> builders, two (H24, H25) in the task model, one (H26) in the tool model, five (H27–H31) in the
> resource model, six (H32–H37) in the content model, two (H38, H39) in the prompt model, three
> (H40–H42) in the MRTR model, three (H43–H45) in the capability builders, two (H46, H47) in the
> completion API, three (H48–H50) found with the initialization and discovery API (H50 in
> `negotiate_protocol_version` of `service/server.rs`, a target since the `handler/server` cycle,
> HS04), three (H51–H53) found with the sampling API (H53 in the SDK callers of the two `validate`
> functions, not targets), four (H54–H57) in the tool-call API, four (H58–H61) in the
> request/notification parameter builders (H61 in the `DerefMut` of `SubscriptionsListenResultMeta`,
> not a target; H58 extended to `ListToolsResult` and `ListSkillsResult` of the second half of
> `model.rs`), three (H62–H64) in the second half of `model.rs`, two (H65, H66) in the `Annotations`
> builders, ten (H67–H76) in the `handler/server` code and the version negotiation, six (H77–H82) in
> the targeted `transport/` helpers; three (H83–H85) found with the `Router` helpers (H83 in the
> `Router` code of `handler/server/router.rs`, H84 in the handling of a repeated `initialize` in a
> server session, none of them a target, and H85 in `ToolRouter`, stated since the `ToolRouter`
> cycle by TRR03–TRR05, TRR15, TRR16); one (H86), a reviewer finding of the records of RTD11 (in
> `ServerHandler`'s `handle_request`, not a target); two (H87, H88) in the `ToolRouter` registration
> code; two (H89, H90) in the `PromptRouter` registration code; six (H91–H96) in the `Host` and
> `Origin` checks of the HTTP server; three (H97–H99) in its protocol-header checks; none in the
> request-state codec, `skill.rs`, `meta.rs`, the subscription filter API, the enterprise-managed
> checks, the skill-catalog helpers or the x-mcp-header annotation checks. H21 is a recorded
> behaviour, not a bug (decision XS7).

**What, against what.** Each guarantee below is a Lean theorem about the
[Aeneas](https://github.com/AeneasVerif/aeneas) translation of the Rust code of `rmcp` (Charon
`0.1.343`, Aeneas `nightly-2026.12.24-e70d34e`, Lean `v4.36.0`, since 2026-12-29 (human decision
AU11; on GitHub CI on BAIF `main` since the merge of BAIF PR #65 (`e1a7207`, 2026-12-30)); until
2026-12-29 Charon `0.1.338`, Aeneas `nightly-2026.12.08-0a8562f`, since 2026-12-11 (human decision
AU5; on GitHub CI on BAIF `main` since the merge of BAIF PR #50 (`6135bab`, 2026-12-12)); until
2026-12-11 Charon `0.1.329`, Aeneas `nightly-2026.11.28-b434e6e`; until 2026-11-29 Charon `0.1.324`,
Aeneas `nightly-2026.11.24-fb44cb4`; until 2026-11-24 Charon `0.1.235`, Aeneas
`nightly-2026.08.20-5d08da4`, Lean `v4.31.0`). Phase 2 (IDs M, T, A, C) and the skills functions
K01–K04, K08–K12, K17–K20 are about upstream rmcp commit `7caec76`, **unmodified**. This rests on
`scripts/check-original-linkage.sh`, which checks that the committed translation, generated from the
patched copy, equals block for block the translation of unmodified `7caec76` for these targets (and
that K05–K07, K13–K16, which need translation patch 04, do not translate from the unmodified
source); it passes locally and in CI (the translation workflow, step S22; passed on `main` at the
merge of BAIF PR #41, 2026-12-05, with Aeneas `nightly-2026.11.28-b434e6e`; with the toolchain of
2026-12-11, human decision AU5, on GitHub CI on BAIF `main` since the merge of BAIF PR #50
(`6135bab`, 2026-12-12)). Phase 1 (IDs W, E, S15) and the public `request_state.rs` statements (IDs
R; R01–R15 except `seal_at` and `open_json_with` have the same text upstream, ten lines lower) are
about a **patched copy**: `7caec76` plus translation patch 01
([`../trusted/patches/01-request-state-wire.patch`](../trusted/patches/01-request-state-wire.patch)),
which refactors `RequestStateCodec` onto a new module `request_state_wire`, and for R09–R15
translation patch 03
([`../trusted/patches/03-request-state-public.patch`](../trusted/patches/03-request-state-public.patch),
+6/−2 lines in `seal_at` and `open_json_with` so that they translate); their link to the unpatched
code is tested, not proved. **How to read a statement.** `f x ⦃ r => P r ⦄` means "the call `f x`
does not panic (no failure, overflow or out-of-bounds access) and its result `r` satisfies `P`"; the
premises (`h_…`) are the assumptions; a statement `f x = (do …)` says that two computations of the
translated code are equal, failure included. Theorems about one function are named
`Theorems.<module>.<Type>.<function>` and most are proved by its `…_spec` theorem in
[`../proofs/`](../proofs/); the failing-case companions (`…_fail`), the joint lemmas and the
compositions are named after their statement (e.g. `Theorems.model.into_result_eq`) and proved by
the lemma of the same name. Under each theorem, `#guard_msgs in #print axioms` pins the logical
assumptions it uses: Lean's standard `propext`, `Classical.choice`, `Quot.sound` and nothing else
(until the Aeneas upgrade of 2026-11-24 some statements also listed native-code assumptions, see
"What you must trust"). Status and results: [`../README.md`](../README.md), "The contract".

This directory holds only the **top-level public API** (functions `pub` in upstream rmcp that no
other verified function calls; human decisions 2026-11-24, 2026-11-28); guarantees about the
intermediate public functions that another verified function calls, and about private,
crate-internal and patch-only functions, are in
[`../proofs/Proofs/Internal/`](../proofs/Proofs/Internal/). Every guarantee assumes the translated
configuration and the trusted models listed at the end.

## Functions by group

Moved here from [`../README.md`](../README.md), "The contract", which keeps the summary table per
area (IDs, statement counts, linkage). The Rust functions of each group:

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
| Tool model | L01–L18 (34 statements) | `ToolAnnotations::{new, from_raw, with_title, read_only, destructive, idempotent, open_world, is_destructive, is_idempotent}`, `Tool::{new, new_with_raw, with_title, with_raw_output_schema, with_annotations, with_icons, with_meta, annotate, schema_as_json_value}` of `model/tool.rs`, with the getters after their builders, the boundary cases of `is_destructive`/`is_idempotent` on concrete inputs and `annotate` = `with_annotations` | L18 `patch-11`; others `ORIGINAL` |
| Resource model | U01–U19 (36 statements) | `Resource::{new, with_title, with_description, with_mime_type, with_size, with_icons, with_meta, with_annotations}`, `ResourceTemplate::{new, with_title, with_description, with_mime_type, with_icons, with_meta, with_annotations}`, `ResourceContents::{text, blob, with_mime_type, with_meta}` of `model/resource.rs`, with `with_mime_type` after `text` and after `blob` | `ORIGINAL` |
| Content model | B01–B30 (49 statements) | `TextContent::{new, with_meta, with_annotations}`, `ImageContent::{new, with_meta, with_annotations}`, `AudioContent::{new, with_meta, with_annotations}`, `EmbeddedResource::{new, get_text, with_meta, with_annotations}`, `ToolUseContent::new`, `ToolResultContent::{new, error}`, `ContentBlock::{text, image, audio, resource, embedded_text, resource_link, as_text, as_image, as_resource, as_resource_link, as_audio}` and `IntoContents::into_contents` for `ContentBlock`, `String` and `()` of `model/content.rs`, with `as_text` after `text` and after `image`, and `embedded_text` = `resource` of `ResourceContents::text` | B21 `patch-12`; others `ORIGINAL` |
| Prompt model | P01–P14 (28 statements) | `Prompt::{new, from_raw, with_title, with_icons, with_meta}`, `PromptArgument::{new, with_title, with_description, with_required}`, `PromptMessage::{new, new_text, new_resource, new_text_with_meta, new_resource_link}` of `model/prompt.rs`, with `from_raw` = `new`, `new_text` = `new` of `ContentBlock::text`, `new_text_with_meta` with `None` = `new_text` and `new_resource_link` = `new` of `ContentBlock::resource_link` | P01, P02 `patch-13`; others `ORIGINAL` |
| MRTR model | V01–V14 (24 statements) | the `From` impls `From<CallToolResult>`, `From<InputRequiredResult>`, `From<CreateTaskResult> for CallToolResponse`, `From<GetPromptResult>`, `From<InputRequiredResult> for GetPromptResponse`, `From<ReadResourceResult>`, `From<InputRequiredResult> for ReadResourceResponse` and `From<CallToolResponse>`, `From<GetPromptResponse>`, `From<ReadResourceResponse> for ServerResult`, and `InputRequiredResult::{new, from_input_requests, from_request_state, with_meta}` of `model/mrtr.rs`, with the seven wrap-then-convert compositions into `ServerResult`, `from_input_requests` = `new(Some(m), None)` and `from_request_state` = `new(None, Some(s.into()))` | `ORIGINAL` |
| Capability builders | J01–J47 (59 statements) | `FormElicitationCapability::{new, with_schema_validation}`, `UrlElicitationCapability::new`, `ElicitationCapability::{new, with_form, with_url}`, `ClientCapabilities::supports_tasks`, `ServerCapabilities::supports_tasks`, `ServerCapabilities::builder`, `ServerCapabilitiesBuilder::build`, `From<ServerCapabilitiesBuilder<S>> for ServerCapabilities`, `ServerCapabilitiesBuilder::{enable_experimental, enable_extensions, enable_logging, enable_completions, enable_prompts, enable_resources, enable_tools}` and their `_with` forms, `enable_tool_list_changed`, `enable_prompts_list_changed`, `enable_resources_list_changed`, `enable_resources_subscribe`, `enable_tasks`, `ClientCapabilities::builder`, `ClientCapabilitiesBuilder::build`, `From<ClientCapabilitiesBuilder<S>> for ClientCapabilities`, `ClientCapabilitiesBuilder::{enable_experimental, enable_extensions, enable_roots, enable_sampling, enable_elicitation}` and their `_with` forms, `enable_tasks`, `enable_roots_list_changed`, `enable_sampling_tools`, `enable_sampling_context` of `model/capabilities.rs`, with `From` = `build`, `builder().build()`, the two doc examples, `supports_tasks` after `enable_tasks` and after `enable_tasks` then `enable_extensions` | J30, J44 `patch-14`; others `ORIGINAL` |
| Completion API | F01–F21 (48 statements) | `CompletionContext::{new, with_arguments, get_argument, has_arguments}`, `CompleteRequestParams::{new, with_context}`, `CompletionInfo::{new, with_all_values, with_pagination, has_more_results, total_available, validate}`, `Default for CompleteResult`, `CompleteResult::new`, `Reference::{for_prompt, for_resource, reference_type}`, `ResourceTemplateReference::new`, `PromptReference::{new, with_title}` and `ArgumentInfo::new` of `model.rs` (section "COMPLETION AND AUTOCOMPLETE"), with the boundaries at 100 and 101 values, `validate`, `has_more_results` and `total_available` after the constructors, `for_prompt` = `Prompt` of `PromptReference::new` and `for_resource` = `Resource` of `ResourceTemplateReference::new` | F07–F09, F12 `patch-15`; others `ORIGINAL` |
| Subscription filter API | Z01–Z13, Z03a (27 statements) | `SubscriptionFilter::{new, builder, intersection, is_subset_of, supported_by}`, `SubscriptionFilterBuilder::{tools_list_changed, prompts_list_changed, resources_list_changed, resource_subscriptions, resource_subscription, build}` and `SubscriptionsListenRequestParams::{new, with_meta}` of `model.rs` (section "SUBSCRIPTIONS"), with the private patch-only helper `SubscriptionFilter::accepted_uris` (Z03a), `builder().build()` = `new()`, `is_subset_of` reflexive and transitive, `intersection` a subset of both arguments, `supported_by` a subset and idempotent, and the `subscriptions/listen` pipeline of `handler/server.rs` | Z03, Z03a, Z04, Z09 `patch-16`; others `ORIGINAL` |
| Initialization and discovery API | I01–I35, I04a, I04b, I16a, I17a (67 statements) | `Default for ProtocolVersion`, `ProtocolVersion::{as_str, has_initialize, known_up_to}`, `InitializeRequestParams::{new, with_protocol_version}`, `InitializeResult::{new, with_instructions, with_server_info, with_protocol_version}`, `ServerPeerInfo::{new, with_server_info, with_instructions, from_discover_result}`, `From<InitializeResult> for ServerPeerInfo`, `DiscoverResult::{new, server_info, set_server_info, with_server_info, from_server_info, with_ttl_ms, with_cache_scope}`, `Default for InitializeResult` and `for InitializeRequestParams`, `Icon::{new, with_mime_type, with_sizes, with_theme}`, `Default for Implementation` and `Implementation::{new, from_build_env, with_title, with_description, with_icons, with_website_url}` of `model.rs`, with the patch-only helpers `ProtocolVersion::{count_known_up_to, known_at_most}` (I04a, I04b) and the private `server_info_from_meta` (I16a) and `set_server_info_on_meta` (I17a), `has_initialize` and `known_up_to` monotone, `has_initialize` on the five known versions, `known_up_to` at a known version, `default()` = `new(..)` for `InitializeResult` and `InitializeRequestParams`, and the server-info round trips of the discovery path | I04, I16–I19, I22, I16a, I17a `patch-17` (I04a, I04b patch-only); others `ORIGINAL` |
| Sampling API | O01–O45, O34a–O34f (100 statements) | `ToolChoice::{auto, required, none}`, `Default for SamplingContent<T>`, `SamplingContent::iter`, `SamplingMessageContentBlock::{as_text, as_tool_use, as_tool_result}`, `From<T>` and `From<Vec<T>>` for `SamplingContent<T>`, `SamplingMessageContentBlock::{text, tool_use, tool_result}`, `SamplingMessage::{new, new_multiple, user_text, assistant_text, user_tool_result, assistant_tool_use}`, `From<TextContent>`, `From<String>`, `From<&str>` and `TryFrom<ContentBlock>` for `SamplingMessageContentBlock`, `TryFrom<ContentBlock> for SamplingContent<SamplingMessageContentBlock>`, `CreateMessageRequestParams::{new, with_model_preferences, with_system_prompt, with_include_context, with_temperature, with_stop_sequences, with_metadata, with_tools, with_tool_choice, validate}`, `ModelPreferences::{new, with_hints, with_cost_priority, with_speed_priority, with_intelligence_priority}`, `Default for ModelPreferences`, `ModelHint::new` and `CreateMessageResult::{new, with_stop_reason, with_model, validate}` of `model.rs`, with the private `validate_tool_use_result_balance` (O34a) and the patch-only helpers `validate_messages`, `validate_message`, `collect_pending`, `push_tool_use_ids`, `take_tool_result_ids` (O34b–O34f), `validate` without tool items, 12 concrete vectors of `validate`, `validate` after the builders, `CreateMessageResult::validate` after `new` and `ModelPreferences::default()` = `new()` | O05, O34, O34a, O42–O45 `patch-18` (O34b–O34f patch-only); others `ORIGINAL` |
| Tool-call API | D01–D11 (26 statements) | `Default for CallToolResult`, `CallToolResult::{success, error, structured, structured_error, with_meta, into_typed}` and `CallToolRequestParams::{new, with_arguments, with_input_responses, with_request_state}` of `model.rs`, with `into_typed` when structured content is present, two vectors of the JSON text of `structured`/`structured_error`, `into_typed` after each constructor and two vectors of `into_typed` after `success` | D04, D05, D07 `patch-19`; others `ORIGINAL` |
| Request/notification parameter builders | RP01–RP43 (71 statements) | `PaginatedRequestParams::with_cursor`, `ProgressNotificationParam::{new, with_total, with_message}`, for `ListResourcesResult`, `ListResourceTemplatesResult` and `ListPromptsResult` (the `paginated_result!` expansions) `Default`, `with_all_items`, `with_ttl_ms`, `with_cache_scope`, `ReadResourceRequestParams::{new, with_meta, with_input_responses, with_request_state}`, `ReadResourceResult::{new, with_ttl_ms, with_cache_scope}`, `SubscribeRequestParams::new`, `UnsubscribeRequestParams::new`, `ResourceUpdatedNotificationParam::new`, `SubscriptionsListenResultMeta::{new, subscription_id, set_subscription_id, server_info, set_server_info}`, `SubscriptionsListenResult::{new, complete}`, `SubscriptionsAcknowledgedNotificationParams::{new, with_meta}`, `GetPromptRequestParams::{new, with_arguments, with_meta, with_input_responses, with_request_state}`, `SetLevelRequestParams::new` and `LoggingMessageNotificationParam::{new, with_logger}` of `model.rs`, with the reads under "every key fits", `default()` = `with_all_items(Vec::new())`, `complete` = `new` of `SubscriptionsListenResultMeta::new`, and the subscription-id and server-info round trips and frame properties | RP23–RP25, RP29 `patch-20`; RP26, RP27 `patch-17`; others `ORIGINAL` |
| Second half of `model.rs` | MH01–MH39 (82 statements) | `Root::{new, with_name, with_meta}`, `ListRootsResult::{new, with_meta}`, `TryFrom<ElicitRequestParamsWire> for ElicitRequestParams` (private wire type), `ElicitResult::{new, with_content, with_meta}`, for `ListToolsResult` and `ListSkillsResult` (the `paginated_result!` expansions) `Default`, `with_all_items`, `with_ttl_ms`, `with_cache_scope`, `Default for GetPromptResult`, `GetPromptResult::{new, with_description}`, `GetTaskParams::new`, `UpdateTaskParams::new`, `CancelTaskParams::new`, `TaskStatusNotificationParams::{new, with_meta}`, `From<DetailedTask> for TaskStatusNotificationParams`, `GetSkillRequestParams::{new, with_meta}`, `ReadResourceDirectoryRequestParams::{new, with_cursor, with_meta}`, `ClientRequest::method`, `ClientResult::empty`, `ServerResult::{empty, task_ack, strip_result_type_for_legacy_peer, fill_missing_cache_hints}` and `TryInto<CancelledNotification>` for `ServerNotification` and `ClientNotification` of `model.rs`, with the custom-request method, the discriminator and cache-hint corollaries, `default()` = `with_all_items(Vec::new())` or `new(Vec::new())`, `from` = `new`, the fourteen setter replacements, strip and fill idempotent, and strip or fill after `task_ack`, `CallToolResult::success` and the `Default`s of `ListResourcesResult` and `ListToolsResult` | MH36 `patch-21`; MH33 `patch-18`; others `ORIGINAL` |
| `Annotations` builders | AN01–AN05 (12 statements) | `Default for Annotations` and `Annotations::{with_audience, with_priority, with_timestamp, with_timestamp_now}` of `model/annotated.rs`, with `with_audience(vec![])`, the three later-call replacements and the three setters on `Default` | `ORIGINAL` |
| Synchronous `handler/server` code and version negotiation | HS01–HS15, HS04a–HS04d (32 statements) | `tool_name_validation::{validate_and_warn_tool_name, validate_tool_name, ToolNameValidationResult::new}`; `service::server::{negotiate_protocol_version, fallback_version, newest_version_with_initialize, newest_index_with_initialize, is_newer_with_initialize}`; `ErrorData::unsupported_protocol_version`; `IntoCallToolResult for {CallToolResult, InputRequiredResult, CallToolResponse, ErrorData, Result<T, E>}`; `IntoGetPromptResult for {GetPromptResult, InputRequiredResult, Vec<PromptMessage>, Result<T, ErrorData>}`; `router::tool::into_tool_argument_error` | `patch-22` (HS01, HS02, HS04, HS04a–HS04d, HS05, HS15), `ORIGINAL` (HS03, HS06–HS14) |
| `Router` helpers | RT01–RT03 (3 statements) | the private patch-only helpers `handler::server::router::{list_tools_result, list_prompts_result, mark_tools_list_changed}` (the `tools/list` and `prompts/list` answers of `Router::handle_request` and the tools capability of `Router::get_info`, extracted by patch 24 (unchanged; G1 with a closure for `Default::default`); proved about the patched copy, not the `Router` methods that call them) | `patch-24` (patch-only) |
| `ToolRouter` registration and visibility | TRR01–TRR17, TRR07a (21 statements) | `ToolRoute::name` and `ToolRouter::{new, add_route, merge, remove_route, has_route, disable_route, enable_route, is_disabled, with_disabled, set_notifier, clear_notifier, list_all, get}`, `Default`, `Add` and `AddAssign` for `ToolRouter` of `handler/server/router/tool.rs`, with the private `notify_if_visible` (TRR07a) and the order-free companions of `merge`, `Add::add` and `AddAssign::add_assign` (`IsMergeOf`) (proved about the copy with translation patch 25, with the notifier modelled as a ghost call counter) | `patch-25` (all eighteen) |
| `PromptRouter` registration | PRR01–PRR12 (15 statements) | `PromptRoute::name` and `PromptRouter::{new, with_route, add_route, merge, remove_route, has_route, list_all}`, `Default`, `Add` and `AddAssign` for `PromptRouter` and the identity `IntoPromptRoute` for `PromptRoute` of `handler/server/router/prompt.rs`, with the order-free companions of `merge`, `Add::add` and `AddAssign::add_assign` (`IsMergeOf`) (the `patch-26` ones proved about the copy with translation patch 26) | `patch-26` (PRR03, PRR04, PRR07–PRR11), `ORIGINAL` (PRR01, PRR02, PRR05, PRR06, PRR12) |
| Targeted `transport/` helpers | TR01–TR14, TR19–TR26, TR30–TR38, TR43, TR44, TR12a, TR12b, TR13a–TR13c (48 statements) | `common::http_header::{validate_custom_header, extract_scope_from_header}`; `common::server_side_http::{session_id, ServerSseMessage::{new, from_message, priming, retry}}`; `session::local::{EventId::from_str, Default for SessionConfig}`; `session::store::SessionState::new`; `streamable_http_server::tower::{quality_is_acceptable, split_unquoted, accepted_media_types, validate_protocol_version_header, jsonrpc_http_status, normalize_host, normalize_authority, parse_allowed_authority, host_is_allowed, parse_origin_value, parse_allowed_origin, origin_is_allowed}` with the patch-only `split_unquoted_ranges`, `unquoted_step`, `push_accepted_essences`, `accepted_essence_range`, `parameter_is_acceptable`; `common::client_side_sse::{SseRetryPolicy::retry for FixedInterval, ExponentialBackoff, NeverRetry; Default for ExponentialBackoff, FixedInterval}`; `streamable_http_client::{HttpStatusError::new, InsufficientScopeError::{can_upgrade, get_required_scope}, json_rpc_body_preview, negotiate_version_headers, Default for StreamableHttpResponseLimits}`; with the `Into` equations of `ServerSseMessage::{new, priming}` and the `_fail` companions | `patch-23` (TR01–TR03, TR08, TR11–TR14, TR12a, TR12b, TR13a–TR13c, TR20–TR26), `ORIGINAL` (TR04–TR07, TR09, TR10, TR19, TR30–TR38, TR43, TR44) |
| `Host` and `Origin` checks of the Streamable HTTP server | HV01–HV11 (25 statements with the companions C1–C6) | `streamable_http_server::tower::{bad_request_response, forbidden_response, parse_host_header, validate_origin_header, validate_dns_rebinding_headers}`, `Default for StreamableHttpServerConfig` and `StreamableHttpServerConfig::{with_allowed_hosts, disable_allowed_hosts, with_allowed_origins, enforce_origin_validation, disable_allowed_origins}`, with the `_fail` companions (proved about the copy with translation patch 27) | `patch-27` (all eleven) |
| Protocol-header checks of the Streamable HTTP server | PH01–PH11 (22 statements with the companions PHC1–PHC6) | `streamable_http_server::tower::{message_has_per_request_protocol_version, is_legacy_request, method_not_allowed_response, invalid_request_jsonrpc_response, invalid_params_jsonrpc_response, validate_header_matches_init_body, validate_request_protocol_version_meta, validate_required_protocol_header, validate_required_protocol_meta, header_mismatch_jsonrpc_response, validate_standard_headers}` (all private), with the `_fail` companions (proved about the copy with translation patch 27; `validate_standard_headers` exact for its version gate and `initialize` branch, its tail relative to an opaque tool-name reader and outcome) | `patch-27` (all eleven) |
| Enterprise-managed authorization checks | EM01–EM04 (10 statements with the companions EMC1–EMC6) | `auth::enterprise::{validate_endpoint, Resource::is_exact, parse_scope, is_scope_token}` (all private), with the companions (EM01 and EM03 proved about the copy with translation patch 28; EM01 relative to the opaque `url` parser, EM03 up to the order of the set) | `patch-28` (EM01, EM03), `ORIGINAL` (EM02, EM04) |
| Skill-catalog helpers | SC01–SC08 (13 statements with the companions SCC1–SCC5) | `handler::server::skill_catalog::{parent, file_name, uri_of, is_textual, mime_type_of, is_manifest, check_walked, directory_child}` (all private), with the companions (proved about the copy with translation patch 29; SC08 over the model of `HashMap::get`, the first entry with an equal key) | `patch-29` (all eight) |
| x-mcp-header annotation checks and request helpers | PA01–PA10 (15 statements with the companions PAC1–PAC5) | `transport::common::mcp_headers::{validate_param_header_annotations, property_annotations, collect_property_annotations, param_header_annotations, has_off_chain_annotation, schema_map_has_off_chain_annotation, subschema_has_off_chain_annotation, extract_name, primitive_to_string, value_at}` (all private but PA01, `pub(crate)`), with the companions (all but PAC5, about the definitions alone, proved about the copy with translation patch 30; PA09 relative to the opaque text of a float, PA01 to the opaque `Debug` escapes of a non-ASCII `type` text) | `patch-30` (all ten) |

Statements about top-level public functions (`pub` and called by no other verified function; human
decision 2026-11-28) are in `specs/Specs/`; the statements about intermediate public functions (R05,
R08, R10, R14, K04, K07, K12–K15 and the 11 intermediate elicitation builders X01, X02, X14, X16,
X22, X25, X30, X46, X47, X48, X74, and the 9 intermediate `_meta` helpers Y01, Y08, Y09, Y13–Y15,
Y17–Y19, and Q05, Q13, Q14, Q15 of `task.rs`, B01, B04, B07, B10, B14, B15, B17, B23 of
`content.rs`, V01, V02, V05, V06, V11 of `mrtr.rs`, J10, J32 of `capabilities.rs`, F07, F14 of the
completion API of `model.rs`, I01, I02, I03, I16, I17, I31 of the initialization and discovery API
of `model.rs`, O05, O11–O14, O23, O35 of the sampling API of `model.rs`, D03 of the tool-call API of
`model.rs`, RP06, RP10, RP23, RP28, RP32, RP33 of the request/notification parameter builders of
`model.rs`, MH10, MH11, MH15, MH20, MH24 of the second half of `model.rs`, AN03 of `annotated.rs`,
HS05 `ErrorData::unsupported_protocol_version`, HS01 `validate_and_warn_tool_name` (since decision
TRRD11) and TRR02 `Default for ToolRouter`, TRR03 `ToolRouter::add_route`, TRR04 `ToolRouter::merge`
of `router/tool.rs`, and PRR03 `PromptRouter::add_route`, PRR04 `PromptRouter::merge` of
`router/prompt.rs`, called by another verified function, with the compositions that mention them),
private, crate-internal and patch-only functions (including M06, M07, T01–T08, A01–A10, G01–G04, the
N group, Z03a, I04a, I04b, I16a, I17a, O34a–O34f, MH06, HS02–HS04, HS04a–HS04d, HS15, RT01–RT03,
TRR07a and the `transport/` targets TR01, TR02, TR11–TR14, TR12a, TR12b, TR13a–TR13c, TR19–TR26,
TR38, TR43, HV01–HV05, PH01–PH11 and EM01–EM04, SC01–SC08 of `handler/server/skill_catalog.rs`, and
PA01–PA10 of `transport/common/mcp_headers.rs`) and the laws of the external models are in
`proofs/Proofs/Internal/` (see [`../README.md`, "Layout"](../README.md#layout)). E05 and E06 are
unassigned IDs (they belonged to `mac_v1`/`mac_v2`, which patch 01 deletes).

## Public guarantees

These are the **top-level** public functions (human decision 2026-11-28): `pub` in upstream rmcp
and called by no other verified function. The public functions that another verified function calls
are verified too; their statements are under "Internal guarantees", "Intermediate public functions".

File [`Specs/Model.lean`](Specs/Model.lean) (`crates/rmcp/src/model.rs`) unless noted. The only
premises in this first table are the size premises of M13/M14 (met by every Rust `String`) and
of their failing-case companions; the request-state, skills and elicitation tables below have
their own.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| M01 | `JsonRpcMessage::into_request` | Returns `Some((req, id))` exactly when the message is the request `req` with id `id`, `None` for every other kind. | none | [`Theorems.model.JsonRpcMessage.into_request`](Specs/Model.lean) |
| M02 | `JsonRpcMessage::into_response` | Returns `Some((resp, id))` exactly when the message is the response `resp` with id `id`, `None` otherwise. | none | [`Theorems.model.JsonRpcMessage.into_response`](Specs/Model.lean) |
| M03 | `JsonRpcMessage::into_notification` | Returns `Some(n)` exactly when the message is the notification `n`, `None` otherwise. | none | [`Theorems.model.JsonRpcMessage.into_notification`](Specs/Model.lean) |
| M04 | `JsonRpcMessage::into_error` | Returns `Some((err, id))` exactly when the message is the error `err` with optional id `id`, `None` otherwise. | none | [`Theorems.model.JsonRpcMessage.into_error`](Specs/Model.lean) |
| M05 | `JsonRpcMessage::into_result` | Returns `Some((Ok(resp), Some(id)))` for a response, `Some((Err(err), id))` for an error, `None` for a request or a notification; never `Some((Ok(_), None))`. | none | [`Theorems.model.JsonRpcMessage.into_result`](Specs/Model.lean) |
| M09 | `SamplingContent::into_vec` | `Single(x)` gives `vec![x]`; `Multiple(v)` gives `v`. | none | [`Theorems.model.SamplingContent.into_vec`](Specs/Model.lean) |
| M10 | `SamplingContent::is_empty` | `false` for `Single`; for `Multiple(v)`, `true` exactly when `v` is empty. | none | [`Theorems.model.SamplingContent.is_empty`](Specs/Model.lean) |
| M11 | `SamplingContent::len` | 1 for `Single`; `v.len()` for `Multiple(v)`. | none | [`Theorems.model.SamplingContent.len`](Specs/Model.lean) |
| M12 | `SamplingContent::first` | `Some(x)` for `Single(x)`; the first element of `v` (`None` if `v` is empty) for `Multiple(v)`. | none | [`Theorems.model.SamplingContent.first`](Specs/Model.lean) |
| M13 | `Reference::as_prompt_name` | For a prompt reference, `Some(s)` where `s` has the UTF-8 bytes of the prompt's name; `None` for a resource reference. | name of at most `usize::MAX` bytes | [`Theorems.model.Reference.as_prompt_name`](Specs/Model.lean) |
| M13 | (failing case) | A Lean string over `usize::MAX` bytes makes the translated call fail; this describes the Lean model only (no Rust `String` is that long). | name over `usize::MAX` bytes | [`Theorems.model.Reference.as_prompt_name_fail`](Specs/Model.lean) |
| M14 | `Reference::as_resource_uri` | For a resource reference, `Some(s)` where `s` has the UTF-8 bytes of its URI; `None` for a prompt reference. | URI of at most `usize::MAX` bytes | [`Theorems.model.Reference.as_resource_uri`](Specs/Model.lean) |
| M14 | (failing case) | As for M13, for a URI over `usize::MAX` bytes (Lean model only). | URI over `usize::MAX` bytes | [`Theorems.model.Reference.as_resource_uri_fail`](Specs/Model.lean) |
| joint lemma | `is_empty`, `len` | `is_empty()` is the same computation as `len() == 0`. | none | [`Theorems.model.SamplingContent.is_empty_eq_len_eq_zero`](Specs/Model.lean) |
| joint lemma | `first`, `into_vec` | `first()` is the same computation as the head of `into_vec()`. | none | [`Theorems.model.SamplingContent.first_eq_head?_into_vec`](Specs/Model.lean) |
| joint lemma | `len`, `into_vec` | `len()` is the same computation as `into_vec().len()`. | none | [`Theorems.model.SamplingContent.len_eq_len_into_vec`](Specs/Model.lean) |
| joint lemma | `into_request` … `into_error` | On every message the four calls succeed and exactly one of them returns `Some`. | none | [`Theorems.model.JsonRpcMessage.exactly_one_some`](Specs/Model.lean) |
| C03 | `into_result`, `into_response`, `into_error` | `into_result` is the same computation as `into_response` mapped to `(Ok(r), Some(id))`, or else `into_error` mapped to `(Err(e), id)`. | none | [`Theorems.model.into_result_eq`](Specs/Model.lean) |
| M08 | `rmcp::model::TaskStatus::is_terminal` (in `model/task.rs`, re-exported by `pub use task::*`) | `true` exactly for `Completed`, `Failed` and `Cancelled`. | none | [`Theorems.task.TaskStatus.is_terminal`](Specs/Model/Task.lean) |

"Same computation" rows are equations of the translated code: equal results and equal failure.
"Joint lemma" rows are the joint lemmas of plan Section 16.1.

**Request-state codec, top-level public API** —
[`Specs/Model/RequestState.lean`](Specs/Model/RequestState.lean)
(`crates/rmcp/src/model/request_state.rs`, patched copy; R01–R04, R06, R07, R09, R11–R13, R15 and
the corollary of R09; the intermediate R05, R08, R10, R14 are under "Internal guarantees"). Rust
functions are `rmcp::model::request_state::…`. Premise keys (the same in the file's docstring):
**`h_into`** the caller's `Into<Vec<u8>>` conversion of `key` returns the vector `v` (user code,
which may panic); **(F)** for a token whose first `.`-component is `rs1`, every rs1 fallback id of
the codec is a key id (`CodecFallbacksKnown`; sufficient, not necessary, for the code's `expect` not
to panic); **(S)** the seal-mode key id is a key id (`CodecSealKeyKnown`; else the code's `expect`
panics); **(D)** the Lean-model domain of sealing (`SealFits`: transcript within `usize::MAX`,
`with_capacity` sum within `isize::MAX`); **(Ls)** `ad.len() + 2 * payload.len() + 512 ≤
isize::MAX`; **(R)** the Lean-model domain of the keyring builders (`KeyringFits`: key ids within
`usize::MAX` bytes, fewer than `usize::MAX` fallbacks; met by every Rust value); **(U)** the
converted key ids of `new_with_keyring` have at most `usize::MAX` bytes (met by every Rust
`String`); **caller code** (`as_ref`, `into`, the caller's iterator) returns the named values. `ad`
is the associated data; "exactly `openAt`" means the result is `Ok` of the bytes, or the error, that
`Defs.CodecState.openAt` gives (the expected result of E11 `open_at`, internal table below);
"`sealAt`" means the token's UTF-8 bytes are those `Defs.CodecState.sealAt` gives (the expected
result of the private `seal_at`, R10a below). R07, R09, R13 and the corollary are specified at the
clock reading `ExtModel.nowMs`, one opaque `i64`: each statement holds for that one reading and says
nothing about two calls (in Rust two calls read different times). Inherited exceptions, **not
premises** (inputs where Rust panics but the statement promises a result; "What you must trust"):
**(K)** the system clock is before 1970 or outside chrono's range (`Utc::now` panics, even for a
malformed token, as the clock is read first); **(H)** HMAC's bit counter overflows for a transcript
of at least `2^61 − 64` bytes or a key of at least `2^61` bytes; **(J)** `open_json*`: the
`serde_json::from_slice` model (a `Deserialize` impl that panics, does not terminate, is
non-deterministic or has side effects); **(I)** R04–R06 (R05 internal), R11, R12, R15: a caller
conversion or iterator (`Into`, `AsRef`, `IntoIterator`) with side effects outside its argument or
state (global or thread-local state, input/output), which the premises do not describe; **(P)** a
caller `Drop` impl that panics (R11, R12, R15); **(N)** `HashMap::new` panics if the operating
system's random source fails (R15; likewise the `HashSet`s of `validate_tool_name`,
`invalid_chars_message`, HS01, HS02, and the set that EM03 `parse_scope` builds with
`prim::split_space_set`, accepted on 2026-12-23, EMD14, and the set `seen` of PA01
`validate_param_header_annotations` and its companion PAC4, accepted on 2026-12-28, PAD14). Which of
(I), (P) and (N) the `ToolRouter`, `PromptRouter`, `StreamableHttpServerConfig`, protocol-header,
enterprise-managed and x-mcp-header statements inherit is said in their sections.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| R01 | `SealOptions::new` | Returns options with no associated data (empty) and no time-to-live (`None`). | none | [`Theorems.request_state.SealOptions.new`](Specs/Model/RequestState.lean) |
| R02 | `SealOptions::associated_data` | Returns the options with the associated data set to the argument and the time-to-live unchanged. | none | [`Theorems.request_state.SealOptions.associated_data`](Specs/Model/RequestState.lean) |
| R03 | `SealOptions::ttl` | Returns the options with the time-to-live set to `Some(ttl)` and the associated data unchanged. | none | [`Theorems.request_state.SealOptions.ttl`](Specs/Model/RequestState.lean) |
| R04 | `RequestStateCodec::new` (deprecated) | Returns the single-key codec of `v`, for a key of any length; it satisfies `CodecValid`. | `h_into`; inherited exception (I) | [`Theorems.request_state.RequestStateCodec.new`](Specs/Model/RequestState.lean) |
| R06 | `RequestStateCodec::try_new` | `Ok` of the single-key codec of `v` (satisfying `CodecValid`) exactly when `v` has at least 32 bytes, otherwise `KeyTooShort { minimum: 32, actual: v.len() }`. | `h_into`; inherited exception (I) | [`…RequestStateCodec.try_new`](Specs/Model/RequestState.lean) |
| R07 | `RequestStateCodec::open` | Returns exactly `openAt` of the token with no associated data at the clock reading (one reading; says nothing about two calls). | (F); inherited exceptions (K) clock range, (H) HMAC `2^61` | [`…RequestStateCodec.open`](Specs/Model/RequestState.lean) |
| R09 | `RequestStateCodec::seal` | Returns the token `sealAt` gives with no associated data and no time-to-live at the clock reading (the token does not depend on the reading, but the clock is read). | (S), (D); inherited exceptions (K), (H) | [`…RequestStateCodec.seal`](Specs/Model/RequestState.lean) |
| R09 | `seal` (corollary) | As R09, with `CodecValid` and `2 * payload.len() + 512 ≤ isize::MAX` in place of (S), (D). | `CodecValid`, (Ls); inherited exceptions (K), (H) | [`…RequestStateCodec.seal_of_length_le`](Specs/Model/RequestState.lean) |
| R11 | `RequestStateCodec::with_rs1_signing` | On a keyring, for a configured key id: `Ok` of the codec with the same keys, seal mode `Rs1 { key_id }` and the id appended to the rs1 fallbacks unless already there; preserves `CodecValid`. Otherwise `InvalidKeyring` with the exact message (single-key codec; unknown id). | caller code, (R); inherited exceptions (I), (P) | [`…RequestStateCodec.with_rs1_signing`](Specs/Model/RequestState.lean) |
| R12 | `RequestStateCodec::with_rs1_fallback` | On a keyring, for a configured key id: `Ok` of the codec with the same keys and seal mode and the id appended to the rs1 fallbacks unless already there; preserves `CodecValid`. Otherwise `InvalidKeyring` with the exact message (single-key codec; unknown id). | caller code, (R); inherited exceptions (I), (P) | [`…RequestStateCodec.with_rs1_fallback`](Specs/Model/RequestState.lean) |
| R13 | `RequestStateCodec::open_json` | If `openAt` of the token with no associated data at the clock reading is an error, that error; otherwise the `serde_json::from_slice` outcome of the payload, an error mapped to `Deserialization`. | (F); inherited exceptions (K), (H), (J) | [`…RequestStateCodec.open_json`](Specs/Model/RequestState.lean) |
| R15 | `RequestStateCodec::new_with_keyring` | `Err` exactly when the Rust checks reject the entries or the active id (`keyringCheck`), with the exact error of the first failure in the Rust order (per entry: empty id, id over 255 bytes, key under 32 bytes, duplicate id; then no entry, active id invalid, active id absent). Otherwise `Ok` of a keyring with exactly the configured keys (ids up to order), seal mode `Rs2 { key_id: active }`, no rs1 fallback, satisfying `CodecValid`. | caller code (iterator, conversions), (U); inherited exceptions (I), (P), (N) | [`…RequestStateCodec.new_with_keyring`](Specs/Model/RequestState.lean) |

**Skills, top-level public API** — [`Specs/Model/Skill.lean`](Specs/Model/Skill.lean)
(`crates/rmcp/src/model/skill.rs`, upstream `7caec76`; the 14 top-level functions K01–K03, K05,
K06, K08–K11, K16–K20 with 3 corollaries and 4 compositions: 21 theorems; the intermediate K04,
K07, K12–K15, their corollary and compositions, and the 18 consequences of the model are under
"Internal guarantees"). K01–K04, K08–K12 and K17–K20 are about the **unmodified** source (linkage
`ORIGINAL`, as Phase 2); K05–K07 and K13–K16 about the copy with translation patch 04
([`../trusted/patches/04-skill-public.patch`](../trusted/patches/04-skill-public.patch), hunks
H1–H9: the `str` pattern APIs, SHA-256, NFKC and percent-encoding behind a private module `prim`
of one-line wrappers, and loops without early return), signed off by the spec owner on
2026-11-25. Rust functions are `rmcp::model::skill::…` (K01 is an inherent method of
`rmcp::model::Resource` written in `skill.rs`). Expected results are definitions of
[`Defs/Skill.lean`](Defs/Skill.lean): `sha256Digest bytes` is `sha256:` followed by the
lowercase hex of the SHA-256 digest; `skillNameOfUri uri` the name segment of a URI
`…/<segment>/SKILL.md` without `?` or `#`; `isSha256Digest` the digest format; `validateResult s`
`Ok(())` or the first failing check of `Skill::validate` in the Rust order (URI names no skill,
invalid name, name does not match the segment, manifest without `SKILL.md`, then the first per-file
fault), with its payload; `validateSkillsResult` the same for a listing, plus `DuplicateSkill`
for the first repeated percent-normalised URI; `ValidSkill`, `ValidSkills` the `Ok` cases.

The assumptions of this table are written in words, because the letters of the spec file's own
glossary are local to it and differ from the request-state keys above. **Premises** (the caller
must ensure them; nothing is promised otherwise): **caller code** — the caller's `Into<String>` or
`Into<serde_json::Value>` conversion returns the value the statement names (the standard `From`
impls for `&str` and `String` do); **string fits** (`UsizeFits`) — the string has at most
`usize::MAX` UTF-8 bytes (every Rust `String` does); **skill fits** (`SkillFits`) — the skill's URI
and name fit, every manifest file's digest fits and its URI meets `24 * (n + 1) ≤ isize::MAX` for
its `n` bytes (every skill held in memory does); **URI fits** (`UriFits`) — the same bound for each
skill's URI in `validate_skills`; **NFKC fits** (`NfkcFits`), a **domain restriction induced by
patch 04** — the NFKC forms of the name and of the decoded URI segment have at most `isize::MAX / 4`
characters (the patched copy collects them into a `Vec<char>` and would panic above that; the
original streams them). It holds whenever the name and the URI have at most `isize::MAX / 72`
bytes (more than `2^56`), given that NFKC expands a character sequence at most 18-fold (the last row
of the internal skills table; Rust evidence in
[`../trusted/evidence/README.md`](../trusted/evidence/README.md), "NFKC expansion bound"). **Not
covered** (inherited exceptions, not premises: Rust may panic or behave otherwise while the
statement promises a result): **caller side effects** — a caller conversion with side
effects or reading global state, or a caller `Drop` that panics; **SHA-256 at `2^61` bytes** —
the bit counter of `sha2` overflows for an input of at least `2^61` bytes (K05, K07, K06 when the
length matches, and the statements built on them); **`HashSet` random source** — the random hash
keys of `HashSet::with_capacity` and a failing operating-system random source are not modelled;
the statements depend only on set membership (K13, K16); **`preserve_order`** — if a downstream
build enables the `serde_json` feature `preserve_order`, `serde_json::Map` keeps insertion order,
and the order clauses of K09 (not its lookups) no longer hold. The three opaque SHA-256, NFKC and
General_Category functions appear only unopened, as the values the Rust code computes.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| K01 | `Resource::is_directory` | `true` exactly when the MIME type is `Some("inode/directory")`. | MIME type: string fits | [`Theorems.skill.Resource.is_directory`](Specs/Model/Skill.lean) |
| K02 | `SkillsCapability::new` | The capability with `directory_read = false`. | none | [`Theorems.skill.SkillsCapability.new`](Specs/Model/Skill.lean) |
| K03 | `SkillsCapability::with_directory_read` | `directory_read = true` (its only field). | none | [`…SkillsCapability.with_directory_read`](Specs/Model/Skill.lean) |
| K05 | `SkillResource::from_bytes` | The entry with the converted URI, digest `sha256Digest bytes` and size `bytes.len()`. | caller code; not covered: caller side effects, SHA-256 at `2^61` bytes | [`…SkillResource.from_bytes`](Specs/Model/Skill.lean) |
| K06 | `SkillResource::verify` | `Ok(())` exactly when the length is `size` and the digest matches; otherwise `Size` (the length is checked first), else `Digest`, with the expected and actual values. | none; not covered: SHA-256 at `2^61` bytes | [`…SkillResource.verify`](Specs/Model/Skill.lean) |
| K08 | `SkillFrontmatter::new` | The converted name and description, no extra field. | caller code; not covered: caller side effects | [`…SkillFrontmatter.new`](Specs/Model/Skill.lean) |
| K09 | `SkillFrontmatter::with_field` | `extra` with `key ↦ value` set, other keys and fields unchanged; still sorted by key if it was. | caller code; not covered: caller side effects, `preserve_order` | [`…SkillFrontmatter.with_field`](Specs/Model/Skill.lean) |
| K09 | `with_field` (corollary) | The entries of `extra` are those of the `BTreeMap` insertion of `key ↦ value`. | as K09 | [`…SkillFrontmatter.with_field_extra_entries_eq_mapInsert`](Specs/Model/Skill.lean) |
| K10 | `Skill::new` | The converted URI, the frontmatter and resources given, no `_meta`. | caller code; not covered: caller side effects | [`…Skill.new`](Specs/Model/Skill.lean) |
| K11 | `Skill::with_meta` | `_meta = Some(meta)`, other fields unchanged. | none | [`…Skill.with_meta`](Specs/Model/Skill.lean) |
| K16 | `validate_skills` | `validateSkillsResult skills`: the first skill's error, or `DuplicateSkill` for the first repeated normalised URI, else `Ok(())`. | for each skill: skill fits, URI fits, NFKC fits (patch-induced); not covered: `HashSet` random source | [`Theorems.skill.validate_skills`](Specs/Model/Skill.lean) |
| K16 | `validate_skills` (corollary) | `Ok(())` exactly when every skill is valid and the normalised URIs are distinct (`ValidSkills`). | as K16 | [`…validate_skills_eq_ok_iff`](Specs/Model/Skill.lean) |
| K17 | `GetSkillResult::new` | `result_type = Some(COMPLETE)`, the skill, no TTL, cache scope or `_meta`. | none | [`…GetSkillResult.new`](Specs/Model/Skill.lean) |
| K18 | `GetSkillResult::with_ttl_ms` | `ttl_ms = Some(ttl_ms)`, other fields unchanged. | none | [`…GetSkillResult.with_ttl_ms`](Specs/Model/Skill.lean) |
| K19 | `GetSkillResult::with_cache_scope` | `cache_scope = Some(cache_scope)`, other fields unchanged. | none | [`…GetSkillResult.with_cache_scope`](Specs/Model/Skill.lean) |
| K20 | `GetSkillResult::with_meta` | `_meta = Some(meta)`, other fields unchanged. | none | [`…GetSkillResult.with_meta`](Specs/Model/Skill.lean) |
| K05+K06 | `from_bytes`, then `verify` | An entry made from bytes verifies them: `Ok(())`. | caller code; not covered: caller side effects, SHA-256 at `2^61` bytes | [`…SkillResource.verify_from_bytes_self`](Specs/Model/Skill.lean) |
| K05+K06 | `from_bytes`, then `verify` | Against other bytes: `Ok(())` exactly when they have the same length and SHA-256 digest; else `Size` or `Digest`, with the values. | as above | [`…SkillResource.verify_from_bytes`](Specs/Model/Skill.lean) |
| K05 | `from_bytes` (same computation) | The same computation as `uri.into()` followed by the entry with digest `sha256Digest bytes` and size `bytes.len()`. | none; not covered: SHA-256 at `2^61` bytes | [`…SkillResource.from_bytes_eq`](Specs/Model/Skill.lean) |
| K05 | `from_bytes` (with the model) | The entry's digest is well-formed (`isSha256Digest`), so `validate` never reports it as `MalformedDigest`. | caller code; not covered: caller side effects, SHA-256 at `2^61` bytes | [`…SkillResource.isSha256Digest_from_bytes`](Specs/Model/Skill.lean) |
| K06 | `verify` (corollary) | `Ok(())` exactly when the length is `size` and `sha256Digest bytes` is the digest. | none; not covered: SHA-256 at `2^61` bytes | [`…SkillResource.verify_eq_ok_iff`](Specs/Model/Skill.lean) |

**Elicitation schema builders, top-level public API** —
[`Specs/Model/ElicitationSchema.lean`](Specs/Model/ElicitationSchema.lean)
(`crates/rmcp/src/model/elicitation_schema.rs`; of the 75 public targets X01–X75, the 64
top-level ones with their failing cases and the compositions of top-level functions: 86 theorems;
the 11 intermediate targets X01, X02, X14, X16, X22, X25, X30, X46, X47, X48, X74, their failing
cases and corollaries, the compositions that involve them, the `Default` impl of
`EnumSchemaBuilder<SingleSelect>` and 3 model laws are under "Internal guarantees"). 65 targets
are about the **unmodified** source (linkage `ORIGINAL`, checked by
`scripts/check-original-linkage.sh`); X29, X32, X33, X35–X38, X40, X74 and X75 about the copy
with translation patch 08
([`../trusted/patches/08-elicitation-schema.patch`](../trusted/patches/08-elicitation-schema.patch):
a private opaque module `prim` with the original `format!` and `keys().cloned().collect()`,
error literals built with `to_owned`, loops with early return written with `iter().all`, and a
translated helper `const_titles` for the `zip`/`map`/`collect` chain), signed off by the spec
owner on 2026-11-28 (decisions XS1–XS6). Rust functions are `rmcp::model::elicitation_schema::…`.
Expected results are definitions of [`Defs/ElicitationSchema.lean`](Defs/ElicitationSchema.lean):
the default schemas and builders (`defaultStringSchema`, `newEnumSchemaBuilder`,
`emptyElicitationSchemaBuilder`, …); `constTitles` the titled options (the `i`-th title with the
`i`-th value, as many as the shorter list); `multiSelectDefaultError?`, `minItemsError?`,
`maxItemsError?` the first failing check of the multi-select setters in the Rust order;
`PropertyInserted` "property `n` set to `v`, every other lookup unchanged, sorted if the map was";
`ValidEnumSchemaBuilder` (titled builders have as many titles as values, defaults are enum values)
and `ValidMultiSelectBuilder` (also min ≤ max and a non-empty default within the bounds), true
invariants of the enum builders, whose fields are private; `ConsistentEnumSchema` and
`ConsistentElicitationSchema` what a built schema satisfies. Floats (`NumberSchema`) are only
moved, never inspected (the float rule, decision XS2).

As for the skills table, the assumptions are written in words. **Premises** (the caller must ensure
them): **caller code** — the caller's `Into` conversion or `FnOnce` closure (applied to the default
schema) returns the value the statement names; **required list fits** — the required list has fewer
than `usize::MAX` names (the Aeneas `Vec::push` model; every Rust `Vec<String>` does); **properties
fit** — `24 * n ≤ isize::MAX` for `n` properties (the `collect` of the key list; every Rust map
does; on the error path of `build` induced by patch 08); **`min ≤ max`** — for `length`, `range` and
the integer helpers, which `assert!` it (their failing cases cover `min > max`); **required names
exist** (`RequiredPropertiesExist`) — every required name is a property: **not** an invariant (the
builder's fields are `pub`, and `mark_required` appends any name, H20), so `build_unchecked` states
it as a premise and its failing case covers the rest; the empty builder meets it and the property
helpers keep it (internal model laws); **valid enum builder**, **valid multi-select builder** — the
invariants above, in the compositions only. No statement assumes the property map sorted; sortedness
is carried as "sorted before, sorted after" (decision XS1). **Not covered** (inherited exceptions,
not premises): **caller side effects** — a caller conversion or closure with side effects or reading
global state; **allocation** — allocation failure, in any model; **unsorted map** — an entry list
that is not sorted by key (no Rust map) is handled by the model's linear insertion; **capacity** —
the `one_of`/`any_of` vectors may get another capacity than upstream (patch 08); **panic message** —
the message of `build_unchecked`'s `expect` is not modelled. Bugs H19, H20, H22, H23 are marked in
the rows (formal/docs/FINDINGS.md "Bugs found"); H21 in the rows (the single setters accept
inconsistent bounds and defaults) is a recorded behaviour, not a bug (decision XS7); `with_required`
and the enum-schema helpers storing unchecked values are recorded behaviours, not bugs (decision
XS4).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| X03 | `StringSchema::uri` | The default string schema with format `Uri`. | none | [`Theorems.elicitation_schema.StringSchema.uri`](Specs/Model/ElicitationSchema.lean) |
| X04 | `StringSchema::date` | The default string schema with format `Date`. | none | [`…StringSchema.date`](Specs/Model/ElicitationSchema.lean) |
| X05 | `StringSchema::date_time` | The default string schema with format `DateTime`. | none | [`…StringSchema.date_time`](Specs/Model/ElicitationSchema.lean) |
| X06 | `StringSchema::title` | Title set to `title.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…StringSchema.title`](Specs/Model/ElicitationSchema.lean) |
| X07 | `StringSchema::description` | Description set to `description.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…StringSchema.description`](Specs/Model/ElicitationSchema.lean) |
| X08 | `StringSchema::with_length` | `Ok` with both length bounds exactly when `min ≤ max`; else `Err("min_length must be <= max_length")`. | none | [`…StringSchema.with_length`](Specs/Model/ElicitationSchema.lean) |
| X09 | `StringSchema::length` | Both length bounds set. | `min ≤ max` | [`…StringSchema.length`](Specs/Model/ElicitationSchema.lean) |
| X09 | `StringSchema::length` (failing case) | Panics (`assert!`). | `min > max` | [`…StringSchema.length_fail`](Specs/Model/ElicitationSchema.lean) |
| X10 | `StringSchema::min_length` | Minimum length set, other fields unchanged (unchecked, H21). | none | [`…StringSchema.min_length`](Specs/Model/ElicitationSchema.lean) |
| X11 | `StringSchema::max_length` | Maximum length set, other fields unchanged (unchecked, H21). | none | [`…StringSchema.max_length`](Specs/Model/ElicitationSchema.lean) |
| X12 | `StringSchema::format` | Format set, other fields unchanged. | none | [`…StringSchema.format`](Specs/Model/ElicitationSchema.lean) |
| X13 | `StringSchema::with_default` | Default set to `default.into()`, other fields unchanged (unchecked, H21). | caller code; not covered: caller side effects | [`…StringSchema.with_default`](Specs/Model/ElicitationSchema.lean) |
| X15 | `IntegerSchema::with_range` | `Ok` with both bounds exactly when `min ≤ max`; else `Err("minimum must be <= maximum")`. | none | [`…IntegerSchema.with_range`](Specs/Model/ElicitationSchema.lean) |
| X17 | `IntegerSchema::minimum` | Minimum set, other fields unchanged (unchecked, H21). | none | [`…IntegerSchema.minimum`](Specs/Model/ElicitationSchema.lean) |
| X18 | `IntegerSchema::maximum` | Maximum set, other fields unchanged (unchecked, H21). | none | [`…IntegerSchema.maximum`](Specs/Model/ElicitationSchema.lean) |
| X19 | `IntegerSchema::title` | Title set to `title.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…IntegerSchema.title`](Specs/Model/ElicitationSchema.lean) |
| X20 | `IntegerSchema::description` | Description set to `description.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…IntegerSchema.description`](Specs/Model/ElicitationSchema.lean) |
| X21 | `IntegerSchema::with_default` | Default set, other fields unchanged (unchecked, H21). | none | [`…IntegerSchema.with_default`](Specs/Model/ElicitationSchema.lean) |
| X23 | `BooleanSchema::title` | Title set to `title.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…BooleanSchema.title`](Specs/Model/ElicitationSchema.lean) |
| X24 | `BooleanSchema::description` | Description set to `description.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…BooleanSchema.description`](Specs/Model/ElicitationSchema.lean) |
| X26 | `EnumSchemaBuilder<T>::title` | Title set to `value.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…EnumSchemaBuilder.title`](Specs/Model/ElicitationSchema.lean) |
| X27 | `EnumSchemaBuilder<T>::description` | Description set to `value.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…EnumSchemaBuilder.description`](Specs/Model/ElicitationSchema.lean) |
| X28 | `EnumSchemaBuilder<T>::untitled` | Untitled with no titles, other fields unchanged. | none | [`…EnumSchemaBuilder.untitled`](Specs/Model/ElicitationSchema.lean) |
| X29 | `EnumSchemaBuilder<T>::enum_titles` | `Ok`, titled with `titles`, exactly when as many titles as values; else `Err(titlesMismatchMsg …)`. | none; not covered: allocation | [`…EnumSchemaBuilder.enum_titles`](Specs/Model/ElicitationSchema.lean) |
| X31 | `EnumSchemaBuilder<SingleSelect>::multiselect` | The multi-select builder with the same values, titles, title, description; no bounds or default. | none | [`…EnumSchemaBuilderSingleSelect.multiselect`](Specs/Model/ElicitationSchema.lean) |
| X32 | `EnumSchemaBuilder<SingleSelect>::with_default` | `Ok` with default `[v]` exactly when `v = default_value.into()` is an enum value; else `Err` with its message. | caller code; not covered: caller side effects, allocation | [`…EnumSchemaBuilderSingleSelect.with_default`](Specs/Model/ElicitationSchema.lean) |
| X33 | `EnumSchemaBuilder<SingleSelect>::build` | The single-select schema: title, description, last default; titled options `constTitles` or the values. | none; not covered: allocation, capacity | [`…EnumSchemaBuilderSingleSelect.build`](Specs/Model/ElicitationSchema.lean) |
| X34 | `EnumSchemaBuilder<MultiSelect>::single_select` | The single-select builder with the same values, titles, title, description; no bounds or default. | none | [`…EnumSchemaBuilderMultiSelect.single_select`](Specs/Model/ElicitationSchema.lean) |
| X35 | `EnumSchemaBuilder<MultiSelect>::with_default` | `Ok` with the defaults exactly when `multiSelectDefaultError?` is `none`; else `Err` with the first failing check (duplicates accepted, H22). | none; not covered: allocation | [`…EnumSchemaBuilderMultiSelect.with_default`](Specs/Model/ElicitationSchema.lean) |
| X36 | `EnumSchemaBuilder<MultiSelect>::min_items` | `Ok` with the minimum exactly when `minItemsError?` is `none`; else `Err` with the first failing check (H22). | none; not covered: allocation | [`…EnumSchemaBuilderMultiSelect.min_items`](Specs/Model/ElicitationSchema.lean) |
| X37 | `EnumSchemaBuilder<MultiSelect>::max_items` | `Ok` with the maximum exactly when `maxItemsError?` is `none`; else `Err` with the first failing check (a maximum above the number of values is not checked). | none; not covered: allocation | [`…EnumSchemaBuilderMultiSelect.max_items`](Specs/Model/ElicitationSchema.lean) |
| X38 | `EnumSchemaBuilder<MultiSelect>::build` | The multi-select schema: title, description, item bounds, non-empty default; titled options `constTitles` or the values. | none; not covered: allocation, capacity | [`…EnumSchemaBuilderMultiSelect.build`](Specs/Model/ElicitationSchema.lean) |
| X39 | `EnumSchema::builder` | The builder for `values` with nothing else set (`newEnumSchemaBuilder values`). | none | [`…EnumSchema.builder`](Specs/Model/ElicitationSchema.lean) |
| X40 | `ElicitationSchema::new` | The schema with these properties, property order their names, nothing else set. | properties fit; not covered: allocation | [`…ElicitationSchema.new`](Specs/Model/ElicitationSchema.lean) |
| X40 | `ElicitationSchema::new` (failing case) | Panics in the model (`prim::sorted_keys`; no Rust map is that large). | properties do not fit (model only) | [`…ElicitationSchema.new_fail`](Specs/Model/ElicitationSchema.lean) |
| X41 | `ElicitationSchema::with_required` | Required list set (`Some`, even if empty; names unchecked), other fields unchanged. | none | [`…ElicitationSchema.with_required`](Specs/Model/ElicitationSchema.lean) |
| X42 | `ElicitationSchema::with_title` | Title set to `title.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…ElicitationSchema.with_title`](Specs/Model/ElicitationSchema.lean) |
| X43 | `ElicitationSchema::with_description` | Description set to `description.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…ElicitationSchema.with_description`](Specs/Model/ElicitationSchema.lean) |
| X44 | `ElicitationSchema::with_schema` | Dialect (`$schema`) set to `schema.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…ElicitationSchema.with_schema`](Specs/Model/ElicitationSchema.lean) |
| X45 | `ElicitationSchema::builder` | The empty builder (`emptyElicitationSchemaBuilder`). | none | [`…ElicitationSchema.builder`](Specs/Model/ElicitationSchema.lean) |
| X49 | `ElicitationSchemaBuilder::string_property` | Property `n` set to `String(s)`, `s` the closure on the default; not required (H23). | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.string_property`](Specs/Model/ElicitationSchema.lean) |
| X50 | `ElicitationSchemaBuilder::required_string_property` | `n` appended to the required list (H20), property `n` set to `String(s)`. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_string_property`](Specs/Model/ElicitationSchema.lean) |
| X51 | `ElicitationSchemaBuilder::integer_property` | Property `n` set to `Integer(i)`, `i` the closure on the default; not required. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.integer_property`](Specs/Model/ElicitationSchema.lean) |
| X52 | `ElicitationSchemaBuilder::required_integer_property` | `n` appended to the required list (H20), property `n` set to `Integer(i)`. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_integer_property`](Specs/Model/ElicitationSchema.lean) |
| X53 | `ElicitationSchemaBuilder::bool_property` | Property `n` set to `Boolean(b)`, `b` the closure on the default; not required. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.bool_property`](Specs/Model/ElicitationSchema.lean) |
| X54 | `ElicitationSchemaBuilder::required_bool_property` | `n` appended to the required list (H20), property `n` set to `Boolean(b)`. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_bool_property`](Specs/Model/ElicitationSchema.lean) |
| X55 | `ElicitationSchemaBuilder::required_string` | `n` required (H20), the default string schema. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_string`](Specs/Model/ElicitationSchema.lean) |
| X56 | `ElicitationSchemaBuilder::optional_string` | Property `n`, the default string schema, not required. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.optional_string`](Specs/Model/ElicitationSchema.lean) |
| X57 | `ElicitationSchemaBuilder::required_email` | `n` required (H20), a string with format `Email`. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_email`](Specs/Model/ElicitationSchema.lean) |
| X58 | `ElicitationSchemaBuilder::optional_email` | Property `n`, a string with format `Email`, not required. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.optional_email`](Specs/Model/ElicitationSchema.lean) |
| X59 | `ElicitationSchemaBuilder::required_string_with` | `n` required (H20), `String(s)` with `s` the closure on the default. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_string_with`](Specs/Model/ElicitationSchema.lean) |
| X60 | `ElicitationSchemaBuilder::optional_string_with` | Property `n` set to `String(s)`, not required. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.optional_string_with`](Specs/Model/ElicitationSchema.lean) |
| X61 | `ElicitationSchemaBuilder::required_integer` | `n` required (H20), an integer with both bounds. | caller code, required list fits, `min ≤ max`; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_integer`](Specs/Model/ElicitationSchema.lean) |
| X61 | `ElicitationSchemaBuilder::required_integer` (failing case) | Panics (`assert!` of `range`). | `min > max` | [`…ElicitationSchemaBuilder.required_integer_fail`](Specs/Model/ElicitationSchema.lean) |
| X62 | `ElicitationSchemaBuilder::optional_integer` | Property `n`, an integer with both bounds, not required. | caller code, `min ≤ max`; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.optional_integer`](Specs/Model/ElicitationSchema.lean) |
| X62 | `ElicitationSchemaBuilder::optional_integer` (failing case) | Panics (`assert!` of `range`). | `min > max` | [`…ElicitationSchemaBuilder.optional_integer_fail`](Specs/Model/ElicitationSchema.lean) |
| X63 | `ElicitationSchemaBuilder::required_integer_with` | `n` required (H20), `Integer(i)` with `i` the closure on the default (H21). | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_integer_with`](Specs/Model/ElicitationSchema.lean) |
| X64 | `ElicitationSchemaBuilder::optional_integer_with` | Property `n` set to `Integer(i)`, not required. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.optional_integer_with`](Specs/Model/ElicitationSchema.lean) |
| X65 | `ElicitationSchemaBuilder::required_bool` | `n` required (H20), the default boolean schema. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_bool`](Specs/Model/ElicitationSchema.lean) |
| X66 | `ElicitationSchemaBuilder::optional_bool` | Property `n`, a boolean with default `default`, not required. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.optional_bool`](Specs/Model/ElicitationSchema.lean) |
| X67 | `ElicitationSchemaBuilder::required_bool_with` | `n` required (H20), `Boolean(b)` with `b` the closure on the default. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_bool_with`](Specs/Model/ElicitationSchema.lean) |
| X68 | `ElicitationSchemaBuilder::optional_bool_with` | Property `n` set to `Boolean(b)`, not required. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.optional_bool_with`](Specs/Model/ElicitationSchema.lean) |
| X69 | `ElicitationSchemaBuilder::required_enum_schema` | `n` required (H20), `Enum(enum_schema)` stored unchecked. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_enum_schema`](Specs/Model/ElicitationSchema.lean) |
| X70 | `ElicitationSchemaBuilder::optional_enum_schema` | Property `n` set to `Enum(enum_schema)` (unchecked), not required. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.optional_enum_schema`](Specs/Model/ElicitationSchema.lean) |
| X71 | `ElicitationSchemaBuilder::mark_required` | `name.into()` appended to the required list, unchecked (H20), other fields unchanged. | caller code, required list fits; not covered: caller side effects, allocation | [`…ElicitationSchemaBuilder.mark_required`](Specs/Model/ElicitationSchema.lean) |
| X71 | `ElicitationSchemaBuilder::mark_required` (failing case) | Fails in the model (`Vec::push`; no Rust `Vec` is that long). | caller code; required list of `Usize.max` names | [`…ElicitationSchemaBuilder.mark_required_fail`](Specs/Model/ElicitationSchema.lean) |
| X72 | `ElicitationSchemaBuilder::title` | Title set to `title.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…ElicitationSchemaBuilder.title`](Specs/Model/ElicitationSchema.lean) |
| X73 | `ElicitationSchemaBuilder::description` | Description set to `description.into()`, other fields unchanged. | caller code; not covered: caller side effects | [`…ElicitationSchemaBuilder.description`](Specs/Model/ElicitationSchema.lean) |
| X75 | `ElicitationSchemaBuilder::build_unchecked` | The schema of X74 `build` (H19, H20). | properties fit, required names exist; not covered: allocation | [`…ElicitationSchemaBuilder.build_unchecked`](Specs/Model/ElicitationSchema.lean) |
| X75 | `ElicitationSchemaBuilder::build_unchecked` (failing case) | Panics exactly when the properties do not fit (model only) or a required name is not a property (message not modelled). | properties do not fit or a required name is not a property; not covered: panic message | [`…ElicitationSchemaBuilder.build_unchecked_fail`](Specs/Model/ElicitationSchema.lean) |
| X39 | `EnumSchema::builder` (composition) | The builder meets `ValidEnumSchemaBuilder`. | none | [`…EnumSchema.builder_valid`](Specs/Model/ElicitationSchema.lean) |
| X26 | `EnumSchemaBuilder<T>::title` (composition) | Keeps both enum builder invariants. | caller code; not covered: caller side effects | [`…EnumSchemaBuilder.title_valid`](Specs/Model/ElicitationSchema.lean) |
| X27 | `EnumSchemaBuilder<T>::description` (composition) | Keeps both enum builder invariants. | caller code; not covered: caller side effects | [`…EnumSchemaBuilder.description_valid`](Specs/Model/ElicitationSchema.lean) |
| X28 | `EnumSchemaBuilder<T>::untitled` (composition) | Keeps both enum builder invariants. | none | [`…EnumSchemaBuilder.untitled_valid`](Specs/Model/ElicitationSchema.lean) |
| X29 | `EnumSchemaBuilder<T>::enum_titles` (composition) | An `Ok` result keeps both enum builder invariants. | none | [`…EnumSchemaBuilder.enum_titles_valid`](Specs/Model/ElicitationSchema.lean) |
| X31 | `EnumSchemaBuilder<SingleSelect>::multiselect` (composition) | A valid builder gives a valid multi-select builder. | valid enum builder | [`…EnumSchemaBuilderSingleSelect.multiselect_valid`](Specs/Model/ElicitationSchema.lean) |
| X32 | `EnumSchemaBuilder<SingleSelect>::with_default` (composition) | An `Ok` result meets `ValidEnumSchemaBuilder`. | caller code, valid enum builder; not covered: caller side effects | [`…EnumSchemaBuilderSingleSelect.with_default_valid`](Specs/Model/ElicitationSchema.lean) |
| X33 | `EnumSchemaBuilder<SingleSelect>::build` (composition) | The schema is consistent (`ConsistentEnumSchema`: the default is an enum value); titled options carry the values and titles in order. | valid enum builder; not covered: allocation, capacity | [`…EnumSchemaBuilderSingleSelect.build_consistent`](Specs/Model/ElicitationSchema.lean) |
| X34 | `EnumSchemaBuilder<MultiSelect>::single_select` (composition) | The result meets `ValidEnumSchemaBuilder`. | valid enum builder | [`…EnumSchemaBuilderMultiSelect.single_select_valid`](Specs/Model/ElicitationSchema.lean) |
| X35 | `EnumSchemaBuilder<MultiSelect>::with_default` (composition) | An `Ok` result meets `ValidMultiSelectBuilder`. | valid multi-select builder | [`…EnumSchemaBuilderMultiSelect.with_default_valid`](Specs/Model/ElicitationSchema.lean) |
| X36 | `EnumSchemaBuilder<MultiSelect>::min_items` (composition) | An `Ok` result meets `ValidMultiSelectBuilder`. | valid multi-select builder | [`…EnumSchemaBuilderMultiSelect.min_items_valid`](Specs/Model/ElicitationSchema.lean) |
| X37 | `EnumSchemaBuilder<MultiSelect>::max_items` (composition) | An `Ok` result meets `ValidMultiSelectBuilder`. | valid multi-select builder | [`…EnumSchemaBuilderMultiSelect.max_items_valid`](Specs/Model/ElicitationSchema.lean) |
| X38 | `EnumSchemaBuilder<MultiSelect>::build` (composition) | The schema is consistent (`ConsistentEnumSchema`: min ≤ max, the default non-empty, made of enum values and within the bounds) (H22); titled options carry the values and titles in order. | valid multi-select builder; not covered: allocation, capacity | [`…EnumSchemaBuilderMultiSelect.build_consistent`](Specs/Model/ElicitationSchema.lean) |
| X40 | `ElicitationSchema::new` (composition) | The schema is consistent (`ConsistentElicitationSchema`: no required list, property order the property names). | properties fit; not covered: allocation | [`…ElicitationSchema.new_consistent`](Specs/Model/ElicitationSchema.lean) |
| X75 | `ElicitationSchemaBuilder::build_unchecked` (composition) | The schema is consistent (`ConsistentElicitationSchema`: required names, if any, are properties; property order the property names) (H19, H20). | properties fit, required names exist; not covered: allocation | [`…ElicitationSchemaBuilder.build_unchecked_consistent`](Specs/Model/ElicitationSchema.lean) |
| X45+X75 | `ElicitationSchema::builder`, then `build_unchecked` | No panic; no property and no required list (H19). | none | [`…ElicitationSchema.builder_build_unchecked_empty`](Specs/Model/ElicitationSchema.lean) |

**`_meta` helpers, top-level public API** — [`Specs/Model/Meta.lean`](Specs/Model/Meta.lean)
(`crates/rmcp/src/model/meta.rs`; of the 27 public targets Y01–Y27, the 18 top-level ones and the 9
compositions of top-level functions: 27 theorems; the 9 intermediate targets Y01, Y08, Y09, Y13–Y15,
Y17–Y19 and the 8 compositions that involve them are under "Internal guarantees"; Y01
`MetaObject::new` is intermediate since the request/notification parameter builders, as RP23 calls
it, decision RPD5). Y01, Y09 and Y24 are about the **unmodified** source (linkage `ORIGINAL`); the
other 24 about the copy with translation patch 09
([`../trusted/patches/09-meta.patch`](../trusted/patches/09-meta.patch): a private opaque module
`prim` with the original serde calls and `Value::String`, and rewrites that keep the evaluation
order and values), signed off by the spec owner on 2026-11-29 (decision YS1). Rust functions are
`rmcp::model::meta::…`. Expected results are definitions of [`Defs/Meta.lean`](Defs/Meta.lean),
written from the Rust and `serde_json` sources (the cited parts read the same in 1.0.158, the pin
since SJ2): `stringAt` the JSON string under a key; `Inserted` "key set to the value, every other
lookup unchanged, sorted if the map was"; `Extended` "every key of `other` takes its value, the
others keep theirs" (for `other` with distinct keys);
`NumberOrStringEncodes`/`NumberOrStringDecodes` the progress-token and request-id codec;
`logLevelName`/`logLevelOfValue` the log-level codec; `missingRequiredKeys` the required-key check.
The `Implementation` and `ClientCapabilities` serde outcomes are opaque and appear unopened (the
"Serde outcomes" rule, decision YD1); floats only through the opaque `f64IntegralToI64` (the float
rule).

**Premises**: **caller code** — the caller's `Into<String>` returns the string named; **(K)** every
key has at most `usize::MAX` bytes (sufficient, met by every Rust map); **(V)** the JSON string read
has at most `usize::MAX` bytes; **string fits** — the same for the string just stored; **(U)** the
`&str` of a string token, request id or borrowed protocol version is UTF-8; **(P)** an owned
protocol version has at most `usize::MAX` bytes. No sortedness premise (decision XS1 precedent).
**Not covered**: caller side effects; allocation failure; stack overflow on deeply nested values
(stated exception); the `preserve_order` and `arbitrary_precision` features. S1–S5 (the byte-order
version comparison, a stored `""` version counting as present, the opaque capabilities check, the
`{"debug": null}` log-level form, floats through `f64IntegralToI64`) are recorded behaviours, not
bugs (decision YS2).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| Y02 | `MetaObject::get_traceparent` | The string stored under `"traceparent"`, `None` if absent or not a JSON string. | (K), (V) | [`…MetaObject.get_traceparent`](Specs/Model/Meta.lean) |
| Y03 | `MetaObject::set_traceparent` | `"traceparent"` set to `String(value.into())`, every other key unchanged (`Inserted`). | caller code; not covered: caller side effects | [`…MetaObject.set_traceparent`](Specs/Model/Meta.lean) |
| Y04 | `MetaObject::get_tracestate` | As Y02 for `"tracestate"`. | (K), (V) | [`…MetaObject.get_tracestate`](Specs/Model/Meta.lean) |
| Y05 | `MetaObject::set_tracestate` | As Y03 for `"tracestate"`. | caller code; not covered: caller side effects | [`…MetaObject.set_tracestate`](Specs/Model/Meta.lean) |
| Y06 | `MetaObject::get_baggage` | As Y02 for `"baggage"`. | (K), (V) | [`…MetaObject.get_baggage`](Specs/Model/Meta.lean) |
| Y07 | `MetaObject::set_baggage` | As Y03 for `"baggage"`. | caller code; not covered: caller side effects | [`…MetaObject.set_baggage`](Specs/Model/Meta.lean) |
| Y10 | `RequestMetaObject::with_progress_token` | Exactly one entry: `"progressToken"` with the encoding of the token (`NumberOrStringEncodes`). | (U) | [`…RequestMetaObject.with_progress_token`](Specs/Model/Meta.lean) |
| Y11 | `RequestMetaObject::with_client_context` | Exactly the three entries, in key order: client capabilities and client info (opaque encodings, unopened) and the protocol version as a JSON string of its `as_str()`. | (U), (P) | [`…RequestMetaObject.with_client_context`](Specs/Model/Meta.lean) |
| Y12 | `RequestMetaObject::get_progress_token` | `None` if absent; else the decoding of the stored value (`NumberOrStringDecodes`: integers in `i64` range, strings; floats only through the opaque `f64IntegralToI64`, S5). | (K), (V) | [`…RequestMetaObject.get_progress_token`](Specs/Model/Meta.lean) |
| Y16 | `RequestMetaObject::client_info` | The opaque decoding (`decodeImplementation`) of the stored value, `None` if absent. | (K) | [`…RequestMetaObject.client_info`](Specs/Model/Meta.lean) |
| Y20 | `RequestMetaObject::log_level` | The decoding of the stored value (`logLevelOfValue`: a lowercase name, or a one-entry object whose payload is `null`, S4), `None` otherwise. | (K) | [`…RequestMetaObject.log_level`](Specs/Model/Meta.lean) |
| Y21 | `RequestMetaObject::set_log_level` | The log-level key set to the lowercase name, every other key unchanged. | none | [`…RequestMetaObject.set_log_level`](Specs/Model/Meta.lean) |
| Y22 | `RequestMetaObject::missing_required_keys` | `[]` if the version's bytes are `<` `"2026-07-28"` (byte order, S1); else the version key if no JSON string is stored under it (a stored `""` counts, never compared with the argument, S2), then the capabilities key if its opaque decoding is `None` (S3). | (K), (P) | [`…RequestMetaObject.missing_required_keys`](Specs/Model/Meta.lean) |
| Y23 | `RequestMetaObject::extend` | Every entry of `other` inserted, `other` winning on a conflict (`Extended`, for `other` with distinct keys). | none | [`…RequestMetaObject.extend`](Specs/Model/Meta.lean) |
| Y24 | `NotificationMetaObject::new` | The empty map. | none | [`…NotificationMetaObject.new`](Specs/Model/Meta.lean) |
| Y25 | `NotificationMetaObject::subscription_id` | As Y12 for the subscription-id key. | (K), (V) | [`…NotificationMetaObject.subscription_id`](Specs/Model/Meta.lean) |
| Y26 | `NotificationMetaObject::set_subscription_id` | The subscription-id key set to the encoding of the id, every other key unchanged. | (U) | [`…NotificationMetaObject.set_subscription_id`](Specs/Model/Meta.lean) |
| Y27 | `NotificationMetaObject::extend` | As Y23. | none | [`…NotificationMetaObject.extend`](Specs/Model/Meta.lean) |
| Y03+Y02 | `set_traceparent`, then `get_traceparent` | `Some` of the stored string. | caller code, (K), string fits; not covered: caller side effects | [`…MetaObject.get_traceparent_set_traceparent`](Specs/Model/Meta.lean) |
| Y05+Y04 | `set_tracestate`, then `get_tracestate` | `Some` of the stored string. | caller code, (K), string fits; not covered: caller side effects | [`…MetaObject.get_tracestate_set_tracestate`](Specs/Model/Meta.lean) |
| Y07+Y06 | `set_baggage`, then `get_baggage` | `Some` of the stored string. | caller code, (K), string fits; not covered: caller side effects | [`…MetaObject.get_baggage_set_baggage`](Specs/Model/Meta.lean) |
| Y10+Y12 | `with_progress_token`, then `get_progress_token` | `Some(token)`. | (U) | [`…RequestMetaObject.get_progress_token_with_progress_token`](Specs/Model/Meta.lean) |
| Y11+Y16 | `with_client_context`, then `client_info` | `decodeImplementation (encodeImplementation client_info)`, unopened. | (U), (P) | [`…RequestMetaObject.client_info_with_client_context`](Specs/Model/Meta.lean) |
| Y11+Y22 | `with_client_context`, then `missing_required_keys` | Never the version key; the capabilities key exactly when the version is not below the bound and the opaque round trip of the capabilities is `None`. | (U), (P) | [`…RequestMetaObject.missing_required_keys_with_client_context`](Specs/Model/Meta.lean) |
| Y21+Y20 | `set_log_level`, then `log_level` | `Some(log_level)`. | (K) | [`…RequestMetaObject.log_level_set_log_level`](Specs/Model/Meta.lean) |
| Y26+Y25 | `set_subscription_id`, then `subscription_id` | `Some(id)` (doc test). | (K), (U) | [`…NotificationMetaObject.subscription_id_set_subscription_id`](Specs/Model/Meta.lean) |
| Y24+Y25 | `NotificationMetaObject::new`, then `subscription_id` | `None` (doc test). | none | [`…NotificationMetaObject.subscription_id_new`](Specs/Model/Meta.lean) |

**Task model, top-level public API** — [`Specs/Model/Task.lean`](Specs/Model/Task.lean)
(`crates/rmcp/src/model/task.rs` and `ResultType` of `model.rs`; next to M08: of the 16 targets
Q01–Q16, the 10 top-level ones, the 3 failing cases of Q01 and the 2 compositions of top-level
functions: 15 theorems; Q05 and Q13, called by Q06 and Q14, Q14 `TaskAckResult::new` and Q15
`ResultType::is_complete`, called by MH35 and by MH36, MH37 of the second half of `model.rs`
(decision MHD8, 2026-12-05; with the compositions Q12+Q15 and Q14+Q15), and the wire conversions
Q08/Q09 on the private `DetailedTaskWire` with their compositions are under "Internal guarantees").
Q09 is about the copy with translation patch 10
([`../trusted/patches/10-task.patch`](../trusted/patches/10-task.patch): its three error messages
from a private opaque module `prim`), the other 15 targets about the **unmodified** source; signed
off by the spec owner on 2026-11-29 (decision QS1). Expected results are definitions of
[`Defs/Task.lean`](Defs/Task.lean) (`payloadStatus`, `resultTypeBytes`, `resultTypeComplete`,
`resultTypeTask`) and of [`../proofs/Proofs/Defs/Task.lean`](../proofs/Proofs/Defs/Task.lean) for
the internal rows (decision XS3). **Premises**: **caller code** — the caller's `Into<String>`
conversions return the strings named (decision QR4; for the failing cases of Q01, the earlier
conversions succeed). An `InputRequest` and the `JsonObject` payloads are only moved unchanged
(opaque, decision QD1; the float rule). Not covered: the serde impls, the derived impls, drops
(stated exceptions). Bugs H24, H25 are marked in the rows; S2, S3, S6 are recorded behaviours
(decision QS2).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| Q01 | `Task::new` | Exactly the task with the three `into` results, the given status and no message, TTL or poll interval. | caller code | [`Theorems.task.Task.new`](Specs/Model/Task.lean) |
| Q01 | `Task::new` (failing cases) | The first failing `into` conversion, in the order task id, created, last updated, is the result. | caller code (the earlier conversions succeed) | [`…Task.new_fail_task_id`](Specs/Model/Task.lean) |
| Q01 |  | (the second conversion) |  | [`…Task.new_fail_created_at`](Specs/Model/Task.lean) |
| Q01 |  | (the third conversion) |  | [`…Task.new_fail_last_updated_at`](Specs/Model/Task.lean) |
| Q02 | `Task::with_status_message` | Status message set to `Some(into)`, every other field unchanged. | caller code | [`…Task.with_status_message`](Specs/Model/Task.lean) |
| Q03 | `Task::with_ttl_ms` | TTL set to `Some(ttl_ms)`, every other field unchanged (its doc mentions `None`). | none | [`…Task.with_ttl_ms`](Specs/Model/Task.lean) |
| Q04 | `Task::with_poll_interval_ms` | Poll interval set to `Some(..)`, every other field unchanged. | none | [`…Task.with_poll_interval_ms`](Specs/Model/Task.lean) |
| Q06 | `DetailedTask::new` | The task with its status replaced by the payload's status, payload unchanged. | none | [`…DetailedTask.new`](Specs/Model/Task.lean) |
| Q07 | `DetailedTask::status` | The task's status field (may disagree with the payload, H24). | none | [`…DetailedTask.status`](Specs/Model/Task.lean) |
| Q10 | `CreateTaskResult::new` | `resultType` `TASK` (text `"task"`), the task, no `_meta`. | none | [`…CreateTaskResult.new`](Specs/Model/Task.lean) |
| Q11 | `CreateTaskResult::with_meta` | `_meta` set, other fields unchanged (H25). | none | [`…CreateTaskResult.with_meta`](Specs/Model/Task.lean) |
| Q12 | `GetTaskResult::new` | `resultType` `COMPLETE` (text `"complete"`), no `_meta`, the task. | none | [`…GetTaskResult.new`](Specs/Model/Task.lean) |
| Q16 | `ResultType::is_task` | `true` exactly when the text is `"task"` (borrowed or owned). | none | [`…ResultType.is_task`](Specs/Model/Task.lean) |
| Q06+Q07 | `new`, then `status` | The payload's status. | none | [`…DetailedTask.status_new`](Specs/Model/Task.lean) |
| Q10+Q16 | `CreateTaskResult::new`, then `is_task` | `true`. | none | [`…CreateTaskResult.is_task_result_type_new`](Specs/Model/Task.lean) |

**Tool model, top-level public API** — [`Specs/Model/Tool.lean`](Specs/Model/Tool.lean)
(`crates/rmcp/src/model/tool.rs`; all 18 targets L01–L18 are top-level, as no target calls
another, so the 7 failing cases (L03, L10 ×3, L11 ×2, L12), the 2 builder-then-getter
compositions, the 6 compositions on concrete inputs and `annotate_eq_with_annotations` are here
too: 34 theorems, none under "Internal guarantees"). L18 is about the copy with translation patch
11 ([`../trusted/patches/11-tool.patch`](../trusted/patches/11-tool.patch): its `Value::Object`
constructor from a private opaque module `prim`), the other 17 targets about the **unmodified**
source; signed off by the spec owner on 2026-11-30 (decision LS1). No new definition: the
expected results are plain Lean (`Option.getD`). **Premises**: **caller code** — the caller's
`Into` conversions (`Into<String>` for L03, L12; `Into<Cow<'static, str>>` and
`Into<Arc<JsonObject>>` for L10, L11) return the values named (decision QR4; for the failing
cases, the earlier conversions succeed). The compositions on concrete inputs are stated as
compositions, not as `rfl`/`decide +kernel` vectors (the module docstring gives the reason). Not
covered: `Tool::{with_output_schema, with_input_schema}`, the derived impls, the deep clone in L18
and the drops in L13, L16 (stated exceptions). Bug H26 is marked in its rows; R2, R3, R4 are
recorded behaviours (decision LS2).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| L01 | `ToolAnnotations::new` | Every field `None`. | none | [`Theorems.tool.ToolAnnotations.new`](Specs/Model/Tool.lean) |
| L02 | `ToolAnnotations::from_raw` | The five arguments, each in its field. | none | [`…ToolAnnotations.from_raw`](Specs/Model/Tool.lean) |
| L03 | `ToolAnnotations::with_title` | Title set to `Some(into)`, every hint `None`: a constructor, it takes no `self` (R3). | caller code | [`…ToolAnnotations.with_title`](Specs/Model/Tool.lean) |
| L03 | `ToolAnnotations::with_title` (failing case) | A failing `into` conversion is the result. | caller code | [`…ToolAnnotations.with_title_fail`](Specs/Model/Tool.lean) |
| L04 | `ToolAnnotations::read_only` | Read-only hint set to `Some(b)`, every other field unchanged. | none | [`…ToolAnnotations.read_only`](Specs/Model/Tool.lean) |
| L05 | `ToolAnnotations::destructive` | Destructive hint set to `Some(b)`, every other field unchanged. | none | [`…ToolAnnotations.destructive`](Specs/Model/Tool.lean) |
| L06 | `ToolAnnotations::idempotent` | Idempotent hint set to `Some(b)`, every other field unchanged. | none | [`…ToolAnnotations.idempotent`](Specs/Model/Tool.lean) |
| L07 | `ToolAnnotations::open_world` | Open-world hint set to `Some(b)`, every other field unchanged. | none | [`…ToolAnnotations.open_world`](Specs/Model/Tool.lean) |
| L08 | `ToolAnnotations::is_destructive` | The destructive hint, `true` if unset; the read-only hint plays no role (H26). | none | [`…ToolAnnotations.is_destructive`](Specs/Model/Tool.lean) |
| L09 | `ToolAnnotations::is_idempotent` | The idempotent hint, `false` if unset; the read-only hint plays no role (R2). | none | [`…ToolAnnotations.is_idempotent`](Specs/Model/Tool.lean) |
| L10 | `Tool::new` | Exactly the tool with the three `into` results (description in `Some`) and every other field `None`. | caller code | [`…Tool.new`](Specs/Model/Tool.lean) |
| L10 | `Tool::new` (failing cases) | The first failing `into` conversion, in the order name, description, input schema, is the result. | caller code (the earlier conversions succeed) | [`…Tool.new_fail_name`](Specs/Model/Tool.lean) |
| L10 |  | (the second conversion) |  | [`…Tool.new_fail_description`](Specs/Model/Tool.lean) |
| L10 |  | (the third conversion) |  | [`…Tool.new_fail_input_schema`](Specs/Model/Tool.lean) |
| L11 | `Tool::new_with_raw` | Exactly the tool with the two `into` results, the description as given (its doc says "(no description)", R4) and every other field `None`. | caller code | [`…Tool.new_with_raw`](Specs/Model/Tool.lean) |
| L11 | `Tool::new_with_raw` (failing cases) | The first failing `into` conversion, in the order name, input schema, is the result. | caller code (the earlier conversion succeeds) | [`…Tool.new_with_raw_fail_name`](Specs/Model/Tool.lean) |
| L11 |  | (the second conversion) |  | [`…Tool.new_with_raw_fail_input_schema`](Specs/Model/Tool.lean) |
| L12 | `Tool::with_title` | Title set to `Some(into)`, every other field unchanged. | caller code | [`…Tool.with_title`](Specs/Model/Tool.lean) |
| L12 | `Tool::with_title` (failing case) | A failing `into` conversion is the result. | caller code | [`…Tool.with_title_fail`](Specs/Model/Tool.lean) |
| L13 | `Tool::with_raw_output_schema` | Output schema set to `Some(s)`, every other field unchanged. | none | [`…Tool.with_raw_output_schema`](Specs/Model/Tool.lean) |
| L14 | `Tool::with_annotations` | Annotations set to `Some(a)`, every other field unchanged. | none | [`…Tool.with_annotations`](Specs/Model/Tool.lean) |
| L15 | `Tool::with_icons` | Icons set to `Some(v)`, every other field unchanged. | none | [`…Tool.with_icons`](Specs/Model/Tool.lean) |
| L16 | `Tool::with_meta` | `_meta` set to `Some(m)`, every other field unchanged. | none | [`…Tool.with_meta`](Specs/Model/Tool.lean) |
| L17 | `Tool::annotate` | As L14. | none | [`…Tool.annotate`](Specs/Model/Tool.lean) |
| L18 | `Tool::schema_as_json_value` | `Value::Object` of the input schema's map. | none | [`…Tool.schema_as_json_value`](Specs/Model/Tool.lean) |
| L05+L08 | `destructive(b)`, then `is_destructive` | `b`. | none | [`…ToolAnnotations.is_destructive_destructive`](Specs/Model/Tool.lean) |
| L06+L09 | `idempotent(b)`, then `is_idempotent` | `b`. | none | [`…ToolAnnotations.is_idempotent_idempotent`](Specs/Model/Tool.lean) |
| L01+L08 | `new().is_destructive()` | `true`. | none | [`…ToolAnnotations.is_destructive_new`](Specs/Model/Tool.lean) |
| L01+L09 | `new().is_idempotent()` | `false`. | none | [`…ToolAnnotations.is_idempotent_new`](Specs/Model/Tool.lean) |
| L01+L04+L08 | `new().read_only(true).is_destructive()` | `true` (H26). | none | [`…ToolAnnotations.is_destructive_read_only_new`](Specs/Model/Tool.lean) |
| L01+L04+L09 | `new().read_only(true).is_idempotent()` | `false` (R2). | none | [`…ToolAnnotations.is_idempotent_read_only_new`](Specs/Model/Tool.lean) |
| L01+L04+L05+L08 | `new().read_only(true).destructive(false).is_destructive()` | `false`. | none | [`…ToolAnnotations.is_destructive_destructive_read_only_new`](Specs/Model/Tool.lean) |
| L01+L06+L09 | `new().idempotent(true).is_idempotent()` | `true`. | none | [`…ToolAnnotations.is_idempotent_idempotent_new`](Specs/Model/Tool.lean) |
| L17 = L14 | `annotate`, `with_annotations` | The same computation for every `self` and annotations. | none | [`…Tool.annotate_eq_with_annotations`](Specs/Model/Tool.lean) |

**Resource model, top-level public API** — [`Specs/Model/Resource.lean`](Specs/Model/Resource.lean)
(`crates/rmcp/src/model/resource.rs`; all 19 targets U01–U19 are top-level, as no target calls
another, so the 15 failing cases (U01, U09, U16, U17 two each; U02–U04, U10–U12, U18 one each) and
the 2 compositions are here too: 36 theorems, none under "Internal guarantees"). All 19 targets are
about the **unmodified** source (no translation patch; decision UD1); signed off by the spec owner
on 2026-11-30 (decision US1). No new definition: the expected results are plain Lean. **Premises**:
**caller code** — the caller's `Into<String>` conversions return the values named (decision QR4, as
for the tool model; for the failing cases, the earlier conversions succeed). The literal
`"text/plain".into()` of U16 goes through the exact model of `From<&str> for String` (UD1) and
cannot fail, so it has no failing case. Not covered: the derived impls (serde, `Clone`, `PartialEq`,
`Debug`), upstream's serde tests, `Resource::is_directory` (in `skill.rs`, K01) and the drop of a
deeply nested replaced `_meta` in U07, U14, U19 (stated exception). Bugs H27–H31 (low severity,
decision US2) are marked in their rows; H30 (nothing is validated: URI, URI template, MIME type,
size, Base64 `blob`; empty strings accepted) concerns every `_spec` row, and is marked only in a
few.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| U01 | `Resource::new` | Exactly the resource with the two `into` results as URI and name, every other field `None`; nothing is validated (H30). | caller code | [`Theorems.resource.Resource.new`](Specs/Model/Resource.lean) |
| U01 | `Resource::new` (failing cases) | The first failing `into` conversion, in the order URI, name, is the result. | caller code (the earlier conversion succeeds) | [`…Resource.new_fail_uri`](Specs/Model/Resource.lean) |
| U01 |  | (the second conversion) |  | [`…Resource.new_fail_name`](Specs/Model/Resource.lean) |
| U02 | `Resource::with_title` | Title set to `Some(into)`, every other field unchanged. | caller code | [`…Resource.with_title`](Specs/Model/Resource.lean) |
| U02 | `Resource::with_title` (failing case) | A failing `into` conversion is the result. | caller code | [`…Resource.with_title_fail`](Specs/Model/Resource.lean) |
| U03 | `Resource::with_description` | Description set to `Some(into)`, every other field unchanged. | caller code | [`…Resource.with_description`](Specs/Model/Resource.lean) |
| U03 | `Resource::with_description` (failing case) | A failing `into` conversion is the result. | caller code | [`…Resource.with_description_fail`](Specs/Model/Resource.lean) |
| U04 | `Resource::with_mime_type` | MIME type set to `Some(into)`, every other field unchanged (H30). | caller code | [`…Resource.with_mime_type`](Specs/Model/Resource.lean) |
| U04 | `Resource::with_mime_type` (failing case) | A failing `into` conversion is the result. | caller code | [`…Resource.with_mime_type_fail`](Specs/Model/Resource.lean) |
| U05 | `Resource::with_size` | Size set to `Some(n)`, every other field unchanged; no `ResourceTemplate` counterpart (H28, H30). | none | [`…Resource.with_size`](Specs/Model/Resource.lean) |
| U06 | `Resource::with_icons` | Icons set to `Some(v)`, replacing any previous list; every other field unchanged (H31). | none | [`…Resource.with_icons`](Specs/Model/Resource.lean) |
| U07 | `Resource::with_meta` | `_meta` set to `Some(m)`, replacing any previous map, not merging; every other field unchanged (H31). | none | [`…Resource.with_meta`](Specs/Model/Resource.lean) |
| U08 | `Resource::with_annotations` | Annotations set to `Some(a)`, every other field unchanged. | none | [`…Resource.with_annotations`](Specs/Model/Resource.lean) |
| U09 | `ResourceTemplate::new` | Exactly the template with the two `into` results as URI template and name, every other field `None`; it has no size field (H28). | caller code | [`…ResourceTemplate.new`](Specs/Model/Resource.lean) |
| U09 | `ResourceTemplate::new` (failing cases) | The first failing `into` conversion, in the order URI template, name, is the result. | caller code (the earlier conversion succeeds) | [`…ResourceTemplate.new_fail_uri_template`](Specs/Model/Resource.lean) |
| U09 |  | (the second conversion) |  | [`…ResourceTemplate.new_fail_name`](Specs/Model/Resource.lean) |
| U10 | `ResourceTemplate::with_title` | Title set to `Some(into)`, every other field unchanged. | caller code | [`…ResourceTemplate.with_title`](Specs/Model/Resource.lean) |
| U10 | `ResourceTemplate::with_title` (failing case) | A failing `into` conversion is the result. | caller code | [`…ResourceTemplate.with_title_fail`](Specs/Model/Resource.lean) |
| U11 | `ResourceTemplate::with_description` | Description set to `Some(into)`, every other field unchanged. | caller code | [`…ResourceTemplate.with_description`](Specs/Model/Resource.lean) |
| U11 | `ResourceTemplate::with_description` (failing case) | A failing `into` conversion is the result. | caller code | [`…ResourceTemplate.with_description_fail`](Specs/Model/Resource.lean) |
| U12 | `ResourceTemplate::with_mime_type` | MIME type set to `Some(into)`, every other field unchanged. | caller code | [`…ResourceTemplate.with_mime_type`](Specs/Model/Resource.lean) |
| U12 | `ResourceTemplate::with_mime_type` (failing case) | A failing `into` conversion is the result. | caller code | [`…ResourceTemplate.with_mime_type_fail`](Specs/Model/Resource.lean) |
| U13 | `ResourceTemplate::with_icons` | Icons set to `Some(v)`, replacing any previous list; every other field unchanged (H31). | none | [`…ResourceTemplate.with_icons`](Specs/Model/Resource.lean) |
| U14 | `ResourceTemplate::with_meta` | `_meta` set to `Some(m)`, replacing any previous map; every other field unchanged (H31). | none | [`…ResourceTemplate.with_meta`](Specs/Model/Resource.lean) |
| U15 | `ResourceTemplate::with_annotations` | Annotations set to `Some(a)`, every other field unchanged. | none | [`…ResourceTemplate.with_annotations`](Specs/Model/Resource.lean) |
| U16 | `ResourceContents::text` | `TextResourceContents` with the converted URI and text, MIME type `Some("text/plain")` whatever the text (H27), `_meta` `None`; the text is the first argument (H29). | caller code | [`…ResourceContents.text`](Specs/Model/Resource.lean) |
| U16 | `ResourceContents::text` (failing cases) | The first failing `into` conversion, in the order URI, text, is the result: the URI, the second argument, is converted first (H29); the literal `"text/plain"` between them cannot fail. | caller code (the earlier conversion succeeds) | [`…ResourceContents.text_fail_uri`](Specs/Model/Resource.lean) |
| U16 |  | (the second conversion) |  | [`…ResourceContents.text_fail_text`](Specs/Model/Resource.lean) |
| U17 | `ResourceContents::blob` | `BlobResourceContents` with the converted URI and blob, MIME type and `_meta` `None` (H27); the blob is the first argument (H29) and is not checked to be Base64 (H30). | caller code | [`…ResourceContents.blob`](Specs/Model/Resource.lean) |
| U17 | `ResourceContents::blob` (failing cases) | The first failing `into` conversion, in the order URI, blob, is the result (H29). | caller code (the earlier conversion succeeds) | [`…ResourceContents.blob_fail_uri`](Specs/Model/Resource.lean) |
| U17 |  | (the second conversion) |  | [`…ResourceContents.blob_fail_blob`](Specs/Model/Resource.lean) |
| U18 | `ResourceContents::with_mime_type` | The same variant, only the MIME type set to `Some(into)`. | caller code | [`…ResourceContents.with_mime_type`](Specs/Model/Resource.lean) |
| U18 | `ResourceContents::with_mime_type` (failing case) | A failing `into` conversion is the result, for both variants. | caller code | [`…ResourceContents.with_mime_type_fail`](Specs/Model/Resource.lean) |
| U19 | `ResourceContents::with_meta` | The same variant, only `_meta` set to `Some(m)`, replacing any previous map (H31). | none | [`…ResourceContents.with_meta`](Specs/Model/Resource.lean) |
| U16+U18 | `text(t, u)`, then `with_mime_type(m)` | `TextResourceContents` with MIME type `Some(m)`, replacing the preset, and `_meta` `None`. | caller code | [`…ResourceContents.with_mime_type_text`](Specs/Model/Resource.lean) |
| U17+U18 | `blob(b, u)`, then `with_mime_type(m)` | `BlobResourceContents` with MIME type `Some(m)` and `_meta` `None`. | caller code | [`…ResourceContents.with_mime_type_blob`](Specs/Model/Resource.lean) |

**Content model, top-level public API** — [`Specs/Model/Content.lean`](Specs/Model/Content.lean)
(`crates/rmcp/src/model/content.rs`; of the 30 targets B01–B30, the 22 top-level ones, their 7
failing cases (B18, B19, B21 two each; B16 one) and the composition of top-level functions: 30
theorems; B01 `TextContent::new`, B04 `ImageContent::new`, B07 `AudioContent::new`, B10
`EmbeddedResource::new` and B17 `ContentBlock::text`, called by B17, B18, B19, B20/B21 and B29, and,
since the sampling API (decision OD8, 2026-12-03), B14 `ToolUseContent::new` and B15
`ToolResultContent::new`, called by O12 and O13 of `model.rs`, and, since the tool-call API
(decision DD6, 2026-12-04), B23 `ContentBlock::as_text`, called by D07 of `model.rs`, with their 9
failing cases and the compositions `as_text_text` and `as_text_image` are under "Internal
guarantees"). B21 is about the copy with translation patch 12
([`../trusted/patches/12-content.patch`](../trusted/patches/12-content.patch), hunk C1:
`"text/plain".to_owned()` in place of `.to_string()`; decision BD1), the other 29 targets about the
**unmodified** source; B30, the impl for `()`, is reached through the `IMPL_MULTI` start point
(decision BD2). Signed off by the spec owner on 2026-11-30 (decision BS1). No new definition: the
expected results are plain Lean. **Premises**: **caller code** — the caller's `Into<String>`
conversions return the values named (decision QR4, as for the resource model; for the failing
cases, the earlier conversions succeed). The literal `"text/plain"` of B21 cannot fail, and B29
converts its `String` with the identity `Into`, so neither has a failing case. The three
`IntoContents` impls are named by their generated paths (`ContentBlock`, `alloc.string.String`,
`Tuple` for `()`). Not covered: `ContentBlock::json`, `JsonContent`, the derived impls (serde,
`Clone`, `PartialEq`, `Debug`, `JsonSchema`), upstream's serde tests, that the accessors B23–B27
return a reference into `self` (pointer identity), and the drop of a deeply nested replaced `_meta`
in B02, B05, B08, B12 (stated exception, decision BD2). Bugs H32–H37 (low severity, decision BS2)
are marked in their rows; H35 (nothing is validated: Base64 data, MIME type, URI, ids; empty strings
accepted) concerns every constructor row, and is marked only in a few.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| B02 | `TextContent::with_meta` | `_meta` set to `Some(m)`, replacing any previous map, not merging; every other field unchanged (H34). | none | [`Theorems.content.TextContent.with_meta`](Specs/Model/Content.lean) |
| B03 | `TextContent::with_annotations` | Annotations set to `Some(a)`, replacing any previous annotations whole; every other field unchanged (H34). | none | [`…TextContent.with_annotations`](Specs/Model/Content.lean) |
| B05 | `ImageContent::with_meta` | As B02 (H34). | none | [`…ImageContent.with_meta`](Specs/Model/Content.lean) |
| B06 | `ImageContent::with_annotations` | As B03 (H34). | none | [`…ImageContent.with_annotations`](Specs/Model/Content.lean) |
| B08 | `AudioContent::with_meta` | As B02 (H34). | none | [`…AudioContent.with_meta`](Specs/Model/Content.lean) |
| B09 | `AudioContent::with_annotations` | As B03 (H34). | none | [`…AudioContent.with_annotations`](Specs/Model/Content.lean) |
| B11 | `EmbeddedResource::get_text` | The text of a text resource; `""` for a blob resource, the same as an empty text; there is no blob getter (H32). | none | [`…EmbeddedResource.get_text`](Specs/Model/Content.lean) |
| B12 | `EmbeddedResource::with_meta` | As B02 (H34). | none | [`…EmbeddedResource.with_meta`](Specs/Model/Content.lean) |
| B13 | `EmbeddedResource::with_annotations` | As B03 (H34). | none | [`…EmbeddedResource.with_annotations`](Specs/Model/Content.lean) |
| B16 | `ToolResultContent::error` | As B15, but `is_error` `Some(true)`; an empty block list is accepted (H36). | caller code | [`…ToolResultContent.error`](Specs/Model/Content.lean) |
| B16 | `ToolResultContent::error` (failing case) | A failing `into` conversion is the result. | caller code | [`…ToolResultContent.error_fail`](Specs/Model/Content.lean) |
| B18 | `ContentBlock::image` | `Image` of the B04 struct: the two `into` results as data and MIME type, not checked to be Base64 or an image type (H35). | caller code | [`…ContentBlock.image`](Specs/Model/Content.lean) |
| B18 | `ContentBlock::image` (failing cases) | The first failing `into` conversion, in the order data, MIME type, is the result. | caller code (the earlier conversion succeeds) | [`…ContentBlock.image_fail_data`](Specs/Model/Content.lean) |
| B18 |  | (the second conversion) |  | [`…ContentBlock.image_fail_mime_type`](Specs/Model/Content.lean) |
| B19 | `ContentBlock::audio` | `Audio` of the B07 struct (H35). | caller code | [`…ContentBlock.audio`](Specs/Model/Content.lean) |
| B19 | `ContentBlock::audio` (failing cases) | The first failing `into` conversion, in the order data, MIME type, is the result. | caller code (the earlier conversion succeeds) | [`…ContentBlock.audio_fail_data`](Specs/Model/Content.lean) |
| B19 |  | (the second conversion) |  | [`…ContentBlock.audio_fail_mime_type`](Specs/Model/Content.lean) |
| B20 | `ContentBlock::resource` | `Resource` of the B10 struct: the resource unchanged, `_meta` and annotations `None`. | none | [`…ContentBlock.resource`](Specs/Model/Content.lean) |
| B21 | `ContentBlock::embedded_text` | `Resource` of a text resource with the converted URI and content, MIME type `Some("text/plain")` whatever the content, both `_meta`s and the annotations `None`; the URI is the first argument, unlike `ResourceContents::text` (H33). | caller code | [`…ContentBlock.embedded_text`](Specs/Model/Content.lean) |
| B21 | `ContentBlock::embedded_text` (failing cases) | The first failing `into` conversion, in the order URI, content, is the result; the literal `"text/plain"` between them cannot fail. | caller code (the earlier conversion succeeds) | [`…ContentBlock.embedded_text_fail_uri`](Specs/Model/Content.lean) |
| B21 |  | (the second conversion) |  | [`…ContentBlock.embedded_text_fail_content`](Specs/Model/Content.lean) |
| B22 | `ContentBlock::resource_link` | `ResourceLink` of the resource unchanged. | none | [`…ContentBlock.resource_link`](Specs/Model/Content.lean) |
| B24 | `ContentBlock::as_image` | As B23 (internal), for `Image`: `Some(i)` for `Image(i)`, `None` for the other four variants (the reference is not stated). | none | [`…ContentBlock.as_image`](Specs/Model/Content.lean) |
| B25 | `ContentBlock::as_resource` | Likewise for `Resource`. | none | [`…ContentBlock.as_resource`](Specs/Model/Content.lean) |
| B26 | `ContentBlock::as_resource_link` | Likewise for `ResourceLink`. | none | [`…ContentBlock.as_resource_link`](Specs/Model/Content.lean) |
| B27 | `ContentBlock::as_audio` | Likewise for `Audio`. | none | [`…ContentBlock.as_audio`](Specs/Model/Content.lean) |
| B28 | `IntoContents for ContentBlock` | The vector `[self]`. | none | [`…ContentBlock.Insts.RmcpModelContentIntoContents.into_contents`](Specs/Model/Content.lean) |
| B29 | `IntoContents for String` | The vector of the one `Text` block of `self`, `_meta` and annotations `None`; also one block for `""` (H37). | none | [`…alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents`](Specs/Model/Content.lean) |
| B30 | `IntoContents for ()` | The empty vector (H37). | none | [`…Tuple.Insts.RmcpModelContentIntoContents.into_contents`](Specs/Model/Content.lean) |
| B21 = B20 ∘ U16 | `embedded_text(u, c)` and `resource(ResourceContents::text(c, u))` | The same computation for every `Into` instance and argument, failures included; the two take URI and content in opposite order (H33). | none | [`…ContentBlock.embedded_text_eq_resource_text`](Specs/Model/Content.lean) |

**Prompt model, top-level public API** — [`Specs/Model/Prompt.lean`](Specs/Model/Prompt.lean)
(`crates/rmcp/src/model/prompt.rs`; the 14 targets P01–P14, all top-level, their 10 failing cases
(P01, P02 two each; P03, P06, P07, P08, P11, P13 one each) and 3 of the 4 compositions: 27
theorems; the composition `new_text_eq_new_contentBlock_text`, which mentions the intermediate B17
`ContentBlock::text`, is under "Internal guarantees"). P01 and P02 are about the copy with
translation patch 13 ([`../trusted/patches/13-prompt.patch`](../trusted/patches/13-prompt.patch),
hunk P1: `description.map(|d| d.into())` in place of `description.map(Into::into)`; decision PD1),
the other 12 targets about the **unmodified** source. Signed off by the spec owner on 2026-11-30
(decision PS1). No new definition: the expected results are plain Lean. **Premises**: **caller
code** — the caller's `Into<String>` conversions return the values named (decision QR4, as for the
content model; for the failing cases, the earlier conversions succeed); in P01 and P02 a `None`
description is not converted, so it needs no premise and cannot fail. P04, P05, P09, P10, P12 and
P14 convert nothing (P12 takes `String`), so they have no failing case. Not covered:
`PromptMessage::{new_image, new_audio}` (feature `base64`, not targets; decision PD2), the derived
impls (serde, `Default`, `Clone`, `PartialEq`, `Debug`, `JsonSchema`), upstream's serde tests, and
the drop of a deeply nested replaced `_meta` in P05 (stated exception, decision PD1). Bugs H38, H39
(low severity, decision PS2) are marked in their rows; R3–R8 are recorded behaviours, not bugs
([`../docs/FINDINGS.md`](../docs/FINDINGS.md#recorded-behaviours-not-bugs)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| P01 | `Prompt::new` | Exactly the struct with the `into` result as name, the description `None` for `None` and `Some` of the `into` result for `Some(d)`, the arguments unchanged, title, icons and `_meta` `None`. | caller code | [`Theorems.prompt.Prompt.new`](Specs/Model/Prompt.lean) |
| P01 | `Prompt::new` (failing cases) | The first failing `into` conversion, in the order name, description, is the result; a `None` description is not converted. | caller code (the earlier conversion succeeds) | [`…Prompt.new_fail_name`](Specs/Model/Prompt.lean) |
| P01 |  | (the description conversion) |  | [`…Prompt.new_fail_description`](Specs/Model/Prompt.lean) |
| P02 | `Prompt::from_raw` | As P01: the body is the same; `from_raw` accepts no turbofish, and a `None` description needs a type annotation (H38). | caller code | [`…Prompt.from_raw`](Specs/Model/Prompt.lean) |
| P02 | `Prompt::from_raw` (failing cases) | As for P01. | caller code (the earlier conversion succeeds) | [`…Prompt.from_raw_fail_name`](Specs/Model/Prompt.lean) |
| P02 |  | (the description conversion) |  | [`…Prompt.from_raw_fail_description`](Specs/Model/Prompt.lean) |
| P03 | `Prompt::with_title` | Title set to `Some` of the `into` result, replacing any previous title; every other field unchanged. | caller code | [`…Prompt.with_title`](Specs/Model/Prompt.lean) |
| P03 | `Prompt::with_title` (failing case) | A failing `into` conversion is the result. | caller code | [`…Prompt.with_title_fail`](Specs/Model/Prompt.lean) |
| P04 | `Prompt::with_icons` | Icons set to `Some(v)`, replacing any previous list, not extending it; every other field unchanged. | none | [`…Prompt.with_icons`](Specs/Model/Prompt.lean) |
| P05 | `Prompt::with_meta` | `_meta` set to `Some(m)`, replacing any previous map, not merging; every other field unchanged. | none | [`…Prompt.with_meta`](Specs/Model/Prompt.lean) |
| P06 | `PromptArgument::new` | Exactly the struct with the `into` result as name, title and description `None`, and `required` `None`, not `Some(false)` (H39). | caller code | [`…PromptArgument.new`](Specs/Model/Prompt.lean) |
| P06 | `PromptArgument::new` (failing case) | A failing `into` conversion is the result. | caller code | [`…PromptArgument.new_fail`](Specs/Model/Prompt.lean) |
| P07 | `PromptArgument::with_title` | As P03. | caller code | [`…PromptArgument.with_title`](Specs/Model/Prompt.lean) |
| P07 | `PromptArgument::with_title` (failing case) | A failing `into` conversion is the result. | caller code | [`…PromptArgument.with_title_fail`](Specs/Model/Prompt.lean) |
| P08 | `PromptArgument::with_description` | Description set to `Some` of the `into` result, replacing any previous description; every other field unchanged. | caller code | [`…PromptArgument.with_description`](Specs/Model/Prompt.lean) |
| P08 | `PromptArgument::with_description` (failing case) | A failing `into` conversion is the result. | caller code | [`…PromptArgument.with_description_fail`](Specs/Model/Prompt.lean) |
| P09 | `PromptArgument::with_required` | `required` set to `Some(b)`; every other field unchanged. | none | [`…PromptArgument.with_required`](Specs/Model/Prompt.lean) |
| P10 | `PromptMessage::new` | Exactly the message with the role and the content block unchanged. | none | [`…PromptMessage.new`](Specs/Model/Prompt.lean) |
| P11 | `PromptMessage::new_text` | The role and the `Text` block of the `into` result, `_meta` and annotations `None`. | caller code | [`…PromptMessage.new_text`](Specs/Model/Prompt.lean) |
| P11 | `PromptMessage::new_text` (failing case) | A failing `into` conversion is the result. | caller code | [`…PromptMessage.new_text_fail`](Specs/Model/Prompt.lean) |
| P12 | `PromptMessage::new_resource` | The role and the `Resource` block with the given `_meta` and annotations: for `Some(t)` a `TextResourceContents` with the URI, the MIME type, the text `t` and `resource_content_meta`; for `None` a `BlobResourceContents` with the blob `""` (no way to pass blob data); nothing is converted or checked. | none | [`…PromptMessage.new_resource`](Specs/Model/Prompt.lean) |
| P13 | `PromptMessage::new_text_with_meta` | The role and the `Text` block of the `into` result with the given `_meta`, annotations `None`. | caller code | [`…PromptMessage.new_text_with_meta`](Specs/Model/Prompt.lean) |
| P13 | `PromptMessage::new_text_with_meta` (failing case) | A failing `into` conversion is the result. | caller code | [`…PromptMessage.new_text_with_meta_fail`](Specs/Model/Prompt.lean) |
| P14 | `PromptMessage::new_resource_link` | The role and the `ResourceLink` block of the resource unchanged. | none | [`…PromptMessage.new_resource_link`](Specs/Model/Prompt.lean) |
| P02 = P01 | `from_raw(n, d, a)` and `new(n, d, a)` | The same computation for every `Into` instance and argument, failures included (H38). | none | [`…Prompt.from_raw_eq_new`](Specs/Model/Prompt.lean) |
| P13 = P11 | `new_text_with_meta(r, t, None)` and `new_text(r, t)` | The same computation for every `Into` instance and argument, failures included. | none | [`…PromptMessage.new_text_with_meta_none_eq_new_text`](Specs/Model/Prompt.lean) |
| P14 = P10 ∘ B22 | `new_resource_link(r, res)` and `new(r, ContentBlock::resource_link(res))` | The same computation for every argument. | none | [`…PromptMessage.new_resource_link_eq_new_contentBlock_resource_link`](Specs/Model/Prompt.lean) |

**MRTR model, top-level public API** — [`Specs/Model/Mrtr.lean`](Specs/Model/Mrtr.lean)
(`crates/rmcp/src/model/mrtr.rs`; the 9 top-level targets V03, V04, V07–V10, V12–V14, the failing
case of V13 and the 3 compositions that wrap a payload and convert it to `ServerResult` through
top-level functions only: 13 theorems; V11 `InputRequiredResult::new`, which V12 and V13 call, and
the two compositions that mention it, and V01, V02, V05, V06, which the `handler/server` code calls
(decision HSS2, 2026-12-08), with the four compositions that mention them, are under "Internal
guarantees"; 21 theorems here when signed off). All 14 targets are about the **unmodified** source
(`ORIGINAL`, no translation patch; the ten `From` impls V01–V10 are start points through four typed
`IMPL_MULTI` entries, decision VD1). Signed off by the spec owner on 2026-12-01 (decision VS1). No
new definition: the expected results are plain Lean. **Premises**: **caller code** — in V13 the
caller's `Into<String>` conversion returns the value named (decision QR4, as for the prompt model);
no other target converts anything, so they have no premise and no failing case. A diverging
conversion in V13 is covered only by the internal composition `from_request_state_eq_new`. Not
covered: `PartialEq for InputRequest`, the custom `Deserialize for InputRequiredResult`, the derived
impls (serde, `Debug`, `Clone`, `JsonSchema`), the 20 `From<X> for ServerResult` impls that
`ts_union!` generates in `model.rs` (translated, not targets; decision VD2), upstream's serde tests,
and the drop of a deeply nested replaced `_meta` in V14 (stated exception, decision VD1). Bugs
H40–H42 (low severity, decision VS2) are marked in their rows; R3–R7 are recorded behaviours, not
bugs ([`../docs/FINDINGS.md`](../docs/FINDINGS.md#recorded-behaviours-not-bugs)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| V03 | `From<CallToolResponse> for ServerResult` | Per variant: `Complete(r)` gives `CallToolResult(r)`, `InputRequired(r)` gives `InputRequiredResult(r)`, `Task(r)` gives `CreateTaskResult(r)`; the payload unchanged (R7); the `InputRequired` arm gives the same value as in V07 and V10 (R6). | none | [`…ServerResult.Insts.CoreConvertFromCallToolResponse.from`](Specs/Model/Mrtr.lean) |
| V04 | `From<CreateTaskResult> for CallToolResponse` | `Task(r)`, the payload unchanged (R7). | none | [`…CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from`](Specs/Model/Mrtr.lean) |
| V07 | `From<GetPromptResponse> for ServerResult` | Per variant: `Complete(r)` gives `GetPromptResult(r)`, `InputRequired(r)` gives `InputRequiredResult(r)`; the payload unchanged (R7); the `InputRequired` arm as in V03 and V10 (R6). | none | [`…ServerResult.Insts.CoreConvertFromGetPromptResponse.from`](Specs/Model/Mrtr.lean) |
| V08 | `From<ReadResourceResult> for ReadResourceResponse` | `Complete(r)`, the payload unchanged (R7). | none | [`…ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from`](Specs/Model/Mrtr.lean) |
| V09 | `From<InputRequiredResult> for ReadResourceResponse` | `InputRequired(r)`, the payload unchanged (R7). | none | [`…ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from`](Specs/Model/Mrtr.lean) |
| V10 | `From<ReadResourceResponse> for ServerResult` | Per variant: `Complete(r)` gives `ReadResourceResult(r)`, `InputRequired(r)` gives `InputRequiredResult(r)`; the payload unchanged (R7); the `InputRequired` arm as in V03 and V07 (R6). | none | [`…ServerResult.Insts.CoreConvertFromReadResourceResponse.from`](Specs/Model/Mrtr.lean) |
| V12 | `InputRequiredResult::from_input_requests` | Exactly the struct with `result_type` `INPUT_REQUIRED` (R5), `input_requests` `Some` of the map unchanged (keys unchecked, R3; the empty map included, which the crate's own client refuses, H42), `request_state` and `_meta` `None`. | none | [`…InputRequiredResult.from_input_requests`](Specs/Model/Mrtr.lean) |
| V13 | `InputRequiredResult::from_request_state` | Exactly the struct with `result_type` `INPUT_REQUIRED` (R5), `input_requests` `None`, `request_state` `Some` of the `into` result (the empty string included, R3), `_meta` `None`. | caller code | [`…InputRequiredResult.from_request_state`](Specs/Model/Mrtr.lean) |
| V13 | `InputRequiredResult::from_request_state` (failing case) | A failing `into` conversion is the result. | caller code | [`…InputRequiredResult.from_request_state_fail`](Specs/Model/Mrtr.lean) |
| V14 | `InputRequiredResult::with_meta` | `_meta` set to `Some(m)`, replacing any previous map, not merging (R4); every other field unchanged, `result_type` included (R5). | none | [`…InputRequiredResult.with_meta`](Specs/Model/Mrtr.lean) |
| V03 ∘ V04 | the same, `r` a `CreateTaskResult` | `ServerResult::CreateTaskResult(r)`. | none | [`…ServerResult.from_callToolResponse_from_createTaskResult`](Specs/Model/Mrtr.lean) |
| V10 ∘ V08 | `ServerResult::from(ReadResourceResponse::from(r))`, `r` a `ReadResourceResult` | `ServerResult::ReadResourceResult(r)`. | none | [`…ServerResult.from_readResourceResponse_from_readResourceResult`](Specs/Model/Mrtr.lean) |
| V10 ∘ V09 | the same, `r` an `InputRequiredResult` | `ServerResult::InputRequiredResult(r)` (R6). | none | [`…ServerResult.from_readResourceResponse_from_inputRequiredResult`](Specs/Model/Mrtr.lean) |

**Capability builders, top-level public API** —
[`Specs/Model/Capabilities.lean`](Specs/Model/Capabilities.lean)
(`crates/rmcp/src/model/capabilities.rs`; the 45 top-level targets J01–J09, J11–J31, J33–J47: 45
theorems, no failure companion, as no target can fail; J10 and J32 `build`, which the `From` impls
J11 and J33 call, and the 12 compositions, all of which mention them, are under "Internal
guarantees"). J30 and J44 `enable_tasks` are about the copy with translation patch 14
([`../trusted/patches/14-capabilities.patch`](../trusted/patches/14-capabilities.patch), hunk C1:
the closure `|| ExtensionCapabilities::new()` in place of the function item, hunk C2: `to_owned` in
place of `to_string`; decision JD1), the other 45 targets about the **unmodified** source. Signed
off by the spec owner on 2026-12-01 (decision JS1). No new definition: the maps use the existing
`KeysSorted`, `propertyLookup`, `propertyNames` of `Defs.ElicitationSchema` and `UsizeFits` of
`Defs.Skill`. **Typestate**: the const flags of the builder state are explicit `Bool` arguments;
every statement holds for every value of the flags it does not fix, and none uses the typestate as
an invariant (the builder fields are `pub`). **Premises**: **sorted map** — in J07 and J08, if
`extensions` is `Some(m)`, then `m` is sorted with distinct keys and each key has at most
`usize::MAX` bytes (every Rust map; the conditions of the `contains_key` model, decision JD2); no
other target has a premise. Not covered: the skills functions `ServerCapabilities::{skills,
supports_skills, supports_directory_read}` and `ServerCapabilitiesBuilder::{enable_skills,
enable_skills_with_directory_read}` (not targets, decision JD3),
`enable_elicitation_schema_validation` (feature `elicitation`, not translated), the serde and
derived impls, upstream's `mod test`, and the drop of a replaced JSON object in J12–J19, J30,
J34–J37, J40, J41, J44, J46, J47 (stated exception, decision JD2). Bugs H43–H45 (low severity,
decision JS2) are marked in their rows; R2 and R5 are recorded behaviours, not bugs
([`../docs/FINDINGS.md`](../docs/FINDINGS.md#recorded-behaviours-not-bugs)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| J01 | `FormElicitationCapability::new` | Exactly `{ schema_validation: None }` (the derived `Default`). | none | [`Theorems.capabilities.FormElicitationCapability.new`](Specs/Model/Capabilities.lean) |
| J02 | `FormElicitationCapability::with_schema_validation` | Exactly `{ schema_validation: Some(enabled) }`, whatever it was before (`Some(false)` for `false`, not `None`). | none | [`…FormElicitationCapability.with_schema_validation`](Specs/Model/Capabilities.lean) |
| J03 | `UrlElicitationCapability::new` | The unit value of the field-less struct. | none | [`…UrlElicitationCapability.new`](Specs/Model/Capabilities.lean) |
| J04 | `ElicitationCapability::new` | Exactly `{ form: None, url: None }`: neither mode declared. | none | [`…ElicitationCapability.new`](Specs/Model/Capabilities.lean) |
| J05 | `ElicitationCapability::with_form` | `form` set to `Some(form)`, replacing an existing form; `url` unchanged. | none | [`…ElicitationCapability.with_form`](Specs/Model/Capabilities.lean) |
| J06 | `ElicitationCapability::with_url` | `url` set to `Some(url)`, replacing an existing one; `form` unchanged. | none | [`…ElicitationCapability.with_url`](Specs/Model/Capabilities.lean) |
| J07 | `ClientCapabilities::supports_tasks` | `true` exactly when `extensions` is `Some(m)` and `m` has the key `"io.modelcontextprotocol/tasks"`, whatever its settings; `experimental` is not read, an empty map gives `false`, the comparison is byte-exact (R5). | sorted map | [`…ClientCapabilities.supports_tasks`](Specs/Model/Capabilities.lean) |
| J08 | `ServerCapabilities::supports_tasks` | As J07 (the same body) (R5). | sorted map | [`…ServerCapabilities.supports_tasks`](Specs/Model/Capabilities.lean) |
| J09 | `ServerCapabilities::builder` | The builder in the all-`false` state with every field `None`. | none | [`…ServerCapabilities.builder`](Specs/Model/Capabilities.lean) |
| J11 | `From<ServerCapabilitiesBuilder<S>> for ServerCapabilities` | The seven fields of the builder moved unchanged (`builder.build()`), for every state `S` (the state is not checked, H43). | none | [`…ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from`](Specs/Model/Capabilities.lean) |
| J12 | `ServerCapabilitiesBuilder::enable_experimental` | `experimental` set to `Some` of the default, the empty map, replacing an existing value (R2); the other six fields unchanged, the flag `EXPERIMENTAL` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental`](Specs/Model/Capabilities.lean) |
| J13 | `ServerCapabilitiesBuilder::enable_experimental_with` | `experimental` set to `Some(v)`, replacing an existing value (R2); the other six fields unchanged, the flag `EXPERIMENTAL` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_with`](Specs/Model/Capabilities.lean) |
| J14 | `ServerCapabilitiesBuilder::enable_extensions` | `extensions` set to `Some` of the default, the empty map, replacing an existing value (R2), including one holding the tasks key set by J30 (R4, H45); the other six fields unchanged, the flag `EXTENSIONS` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions`](Specs/Model/Capabilities.lean) |
| J15 | `ServerCapabilitiesBuilder::enable_extensions_with` | `extensions` set to `Some(v)`, replacing an existing value (R2), including one holding the tasks key set by J30 (R4, H45); the other six fields unchanged, the flag `EXTENSIONS` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_with`](Specs/Model/Capabilities.lean) |
| J16 | `ServerCapabilitiesBuilder::enable_logging` | `logging` set to `Some` of the default, the empty object, replacing an existing value (R2); deprecated, still functional; the other six fields unchanged, the flag `LOGGING` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging`](Specs/Model/Capabilities.lean) |
| J17 | `ServerCapabilitiesBuilder::enable_logging_with` | `logging` set to `Some(v)`, replacing an existing value (R2); deprecated, still functional; the other six fields unchanged, the flag `LOGGING` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_with`](Specs/Model/Capabilities.lean) |
| J18 | `ServerCapabilitiesBuilder::enable_completions` | `completions` set to `Some` of the default, the empty object, replacing an existing value (R2); the other six fields unchanged, the flag `COMPLETIONS` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions`](Specs/Model/Capabilities.lean) |
| J19 | `ServerCapabilitiesBuilder::enable_completions_with` | `completions` set to `Some(v)`, replacing an existing value (R2); the other six fields unchanged, the flag `COMPLETIONS` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_with`](Specs/Model/Capabilities.lean) |
| J20 | `ServerCapabilitiesBuilder::enable_prompts` | `prompts` set to `Some` of the default, `{ list_changed: None }`, replacing an existing value (R2); the other six fields unchanged, the flag `PROMPTS` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts`](Specs/Model/Capabilities.lean) |
| J21 | `ServerCapabilitiesBuilder::enable_prompts_with` | `prompts` set to `Some(v)`, replacing an existing value (R2); the other six fields unchanged, the flag `PROMPTS` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_with`](Specs/Model/Capabilities.lean) |
| J22 | `ServerCapabilitiesBuilder::enable_resources` | `resources` set to `Some` of the default, `{ subscribe: None, list_changed: None }`, replacing an existing value (R2); the other six fields unchanged, the flag `RESOURCES` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources`](Specs/Model/Capabilities.lean) |
| J23 | `ServerCapabilitiesBuilder::enable_resources_with` | `resources` set to `Some(v)`, replacing an existing value (R2); the other six fields unchanged, the flag `RESOURCES` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_with`](Specs/Model/Capabilities.lean) |
| J24 | `ServerCapabilitiesBuilder::enable_tools` | `tools` set to `Some` of the default, `{ list_changed: None }`, replacing an existing value (R2); the other six fields unchanged, the flag `TOOLS` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools`](Specs/Model/Capabilities.lean) |
| J25 | `ServerCapabilitiesBuilder::enable_tools_with` | `tools` set to `Some(v)`, replacing an existing value (R2); the other six fields unchanged, the flag `TOOLS` set. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_with`](Specs/Model/Capabilities.lean) |
| J26 | `ServerCapabilitiesBuilder::enable_tool_list_changed` | On `tools = Some(c)`: `tools` becomes `Some({ list_changed: Some(true) })`. On `tools = None`: nothing changes, no error, although the flag `TOOLS` is set (H43). The other fields unchanged. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed`](Specs/Model/Capabilities.lean) |
| J27 | `ServerCapabilitiesBuilder::enable_prompts_list_changed` | As J26 on `prompts` (H43). | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCTrueRT.enable_prompts_list_changed`](Specs/Model/Capabilities.lean) |
| J28 | `ServerCapabilitiesBuilder::enable_resources_list_changed` | On `resources = Some(c)`: `list_changed` set to `Some(true)` in `c`, `subscribe` kept. On `None`: nothing changes (H43). The other fields unchanged. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_list_changed`](Specs/Model/Capabilities.lean) |
| J29 | `ServerCapabilitiesBuilder::enable_resources_subscribe` | On `resources = Some(c)`: `subscribe` set to `Some(true)` in `c`, `list_changed` kept. On `None`: nothing changes (H43). The other fields unchanged. | none | [`…ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_subscribe`](Specs/Model/Capabilities.lean) |
| J30 | `ServerCapabilitiesBuilder::enable_tasks` | `extensions` becomes `Some(m)`, `m` the previous map (the empty map if there was none) with the key `"io.modelcontextprotocol/tasks"` set to `{}`, replacing settings already there (H44); every other lookup that of the previous map, and `m` sorted if the previous map was; every other field and the state `S` unchanged (the `EXTENSIONS` flag is not set, H45). For every state; no step fails. `patch-14`. | none | [`…ServerCapabilitiesBuilder.enable_tasks`](Specs/Model/Capabilities.lean) |
| J31 | `ClientCapabilities::builder` | The builder in the all-`false` state with every field `None`. | none | [`…ClientCapabilities.builder`](Specs/Model/Capabilities.lean) |
| J33 | `From<ClientCapabilitiesBuilder<S>> for ClientCapabilities` | The five fields of the builder moved unchanged (`builder.build()`), for every state `S` (H43). | none | [`…ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from`](Specs/Model/Capabilities.lean) |
| J34 | `ClientCapabilitiesBuilder::enable_experimental` | `experimental` set to `Some` of the default, the empty map, replacing an existing value (R2); the other four fields unchanged, the flag `EXPERIMENTAL` set. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental`](Specs/Model/Capabilities.lean) |
| J35 | `ClientCapabilitiesBuilder::enable_experimental_with` | `experimental` set to `Some(v)`, replacing an existing value (R2); the other four fields unchanged, the flag `EXPERIMENTAL` set. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_with`](Specs/Model/Capabilities.lean) |
| J36 | `ClientCapabilitiesBuilder::enable_extensions` | `extensions` set to `Some` of the default, the empty map, replacing an existing value (R2), including one holding the tasks key set by J44 (R4, H45); the other four fields unchanged, the flag `EXTENSIONS` set. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions`](Specs/Model/Capabilities.lean) |
| J37 | `ClientCapabilitiesBuilder::enable_extensions_with` | `extensions` set to `Some(v)`, replacing an existing value (R2), including one holding the tasks key set by J44 (R4, H45); the other four fields unchanged, the flag `EXTENSIONS` set. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_with`](Specs/Model/Capabilities.lean) |
| J38 | `ClientCapabilitiesBuilder::enable_roots` | `roots` set to `Some` of the default, `{ list_changed: None }`, replacing an existing value (R2); deprecated, still functional; the other four fields unchanged, the flag `ROOTS` set. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots`](Specs/Model/Capabilities.lean) |
| J39 | `ClientCapabilitiesBuilder::enable_roots_with` | `roots` set to `Some(v)`, replacing an existing value (R2); deprecated, still functional; the other four fields unchanged, the flag `ROOTS` set. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_with`](Specs/Model/Capabilities.lean) |
| J40 | `ClientCapabilitiesBuilder::enable_sampling` | `sampling` set to `Some` of the default, `{ tools: None, context: None }`, replacing an existing value (R2); deprecated, still functional; the other four fields unchanged, the flag `SAMPLING` set. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling`](Specs/Model/Capabilities.lean) |
| J41 | `ClientCapabilitiesBuilder::enable_sampling_with` | `sampling` set to `Some(v)`, replacing an existing value (R2); deprecated, still functional; the other four fields unchanged, the flag `SAMPLING` set. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_with`](Specs/Model/Capabilities.lean) |
| J42 | `ClientCapabilitiesBuilder::enable_elicitation` | `elicitation` set to `Some` of the default, `{ form: None, url: None }`, replacing an existing value (R2); the other four fields unchanged, the flag `ELICITATION` set. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation`](Specs/Model/Capabilities.lean) |
| J43 | `ClientCapabilitiesBuilder::enable_elicitation_with` | `elicitation` set to `Some(v)`, replacing an existing value (R2); the other four fields unchanged, the flag `ELICITATION` set. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_with`](Specs/Model/Capabilities.lean) |
| J44 | `ClientCapabilitiesBuilder::enable_tasks` | As J30 (the same body): the tasks key set to `{}` in `extensions` (H44), the `EXTENSIONS` flag not set (H45). `patch-14`. | none | [`…ClientCapabilitiesBuilder.enable_tasks`](Specs/Model/Capabilities.lean) |
| J45 | `ClientCapabilitiesBuilder::enable_roots_list_changed` | On `roots = Some(c)`: `roots` becomes `Some({ list_changed: Some(true) })`. On `None`: nothing changes (H43). The other fields unchanged. Deprecated. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTTrueSEL.enable_roots_list_changed`](Specs/Model/Capabilities.lean) |
| J46 | `ClientCapabilitiesBuilder::enable_sampling_tools` | On `sampling = Some(c)`: `tools` set to `Some({})` in `c` (replacing an existing object), `context` kept. On `None`: nothing changes (H43). The other fields unchanged. Deprecated. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_tools`](Specs/Model/Capabilities.lean) |
| J47 | `ClientCapabilitiesBuilder::enable_sampling_context` | On `sampling = Some(c)`: `context` set to `Some({})` in `c` (replacing an existing object), `tools` kept. On `None`: nothing changes (H43). The other fields unchanged. Deprecated. | none | [`…ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_context`](Specs/Model/Capabilities.lean) |

**Completion API, top-level public API** — [`Specs/Model.lean`](Specs/Model.lean), section
"Completion API (F01–F21)" (`crates/rmcp/src/model.rs`, section "COMPLETION AND AUTOCOMPLETE",
upstream lines 3491–3813; the 19 top-level targets F01–F06, F08–F13, F15–F21 with 8 failure
companions, 2 corollaries of F03, 6 boundary statements and 8 compositions: 43 theorems; F07
`CompletionInfo::new`, which F08 and F09 call, and F14 `CompleteResult::new`, which F13 calls, with
the 3 statements that mention F07, are under "Internal guarantees"). F07–F09 and F12 are about the
copy with translation patch 15
([`../trusted/patches/15-completion.patch`](../trusted/patches/15-completion.patch), hunk F1: the
`format!` of the error message moved into the opaque `prim::too_many_values_message`, which has an
exact model; decision FD1; F08 and F09 call F07), the other 17 targets about the **unmodified**
source. Signed off by the spec owner on 2026-12-01 (decision FS1). No new definition:
`Defs.utf8Bytes`, `Defs.Task.resultTypeBytes`, `Defs.Task.resultTypeComplete` and
`Defs.Skill.UsizeFits`. **Message**: the `Err` text of F07–F09 and F12 is `"Too many completion
values: <n> (max: 100)"`, `n` the number of values in decimal. **Premises**: **reached keys fit** —
in F03, if `arguments` is `Some(m)`, every key that the lookup borrows before the first key equal to
`name` has at most `usize::MAX` UTF-8 bytes (exactly the success condition of the `HashMap::get`
model with `Q = str`; a Lean-only size condition, met by every Rust map); **every key fits** — every
key of `m` has at most `usize::MAX` bytes (implies the former); **caller code** — the caller's
`Into<String>` conversions return the values named (as `prompt.rs`, `resource.rs`); **length** —
`values.len()` is 100, resp. 101; **successful call** — the statement takes `f … = ok (Ok(info))` as
a hypothesis, covers only successful calls and does not show that any call succeeds. Not covered:
`CompletionContext::argument_names` (not translated, decision FD2), the `RequestParamsMeta` impl of
`CompleteRequestParams` (decision FD3), the derived impls (so that deserialization accepts more than
100 values without validation), the `const_string!` marker `CompleteRequestMethod` and the alias
`CompleteRequest`, the hashing of `HashMap::get` (not modelled) and the drop of a replaced `context`
or `title`. Bugs H46 and H47 (low severity, decision FS2) are marked in their rows; R3–R11 are
recorded behaviours, not bugs
([`../docs/FINDINGS.md`](../docs/FINDINGS.md#recorded-behaviours-not-bugs)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| F01 | `CompletionContext::new` | Exactly `{ arguments: None }` (the derived `Default`). | none | [`Theorems.model.CompletionContext.new`](Specs/Model.lean) |
| F02 | `CompletionContext::with_arguments` | Exactly `{ arguments: Some(map) }`, the map unchanged, also when it is empty (R6). | none | [`…CompletionContext.with_arguments`](Specs/Model.lean) |
| F03 | `CompletionContext::get_argument` | `None` when `arguments` is `None`; for `Some(m)`, the value of the first entry whose key has the UTF-8 bytes of `name`, `None` when no key does; byte for byte, case-sensitive, no trimming (R5). | reached keys fit | [`…CompletionContext.get_argument`](Specs/Model.lean) |
| F03 | (failing case) | A key over `usize::MAX` bytes that the lookup reaches before a match makes the translated call fail (Lean model only; no Rust `String` is that long); with the row above, every input is covered. | such a key over `usize::MAX` bytes | [`…CompletionContext.get_argument_fail`](Specs/Model.lean) |
| F03 | (corollary) | As F03. | every key fits | [`…CompletionContext.get_argument_of_keys_fit`](Specs/Model.lean) |
| F03 | (corollary) | For `name` with the bytes of a Lean string `k`: the value of the first entry with key `k` (predicate `decide (e.1 = k)`, the form of the `HashMap.find?` laws), for callers. | reached keys fit | [`…CompletionContext.get_argument_of_val_eq_utf8Bytes`](Specs/Model.lean) |
| F04 | `CompletionContext::has_arguments` | `true` exactly when `arguments` is `Some(m)` with `m` non-empty; `Some` of the empty map gives `false`, as `None` does (R6). | none | [`…CompletionContext.has_arguments`](Specs/Model.lean) |
| F05 | `CompleteRequestParams::new` | Exactly `{ meta: None, ref, argument, context: None }`. | none | [`…CompleteRequestParams.new`](Specs/Model.lean) |
| F06 | `CompleteRequestParams::with_context` | `context` set to `Some(context)`, replacing a previous context (R9); the other fields unchanged. | none | [`…CompleteRequestParams.with_context`](Specs/Model.lean) |
| F08 | `CompletionInfo::with_all_values` | At most 100 values: `Ok { values, total: Some(n), has_more: Some(false) }`, the `u32` `n` exactly the number of values (the cast does not truncate, R8). More: the `Err` of F07. `patch-15`. | none | [`…CompletionInfo.with_all_values`](Specs/Model.lean) |
| F08 | (at 100, 101 values) | `Ok` with `total: Some(100)`, `has_more: Some(false)`; at 101, `Err("Too many completion values: 101 (max: 100)")`. | length | [`…CompletionInfo.with_all_values_of_length_eq_100`](Specs/Model.lean), [`…_101`](Specs/Model.lean) |
| F09 | `CompletionInfo::with_pagination` | At most 100 values: `Ok { values, total, has_more: Some(has_more) }`, `total` and `has_more` as given, not checked against the values or each other (R1, **bug H46**). More: the `Err` of F07. `patch-15`. | none | [`…CompletionInfo.with_pagination`](Specs/Model.lean) |
| F09 | (at 100, 101 values) | `Ok { values, total, has_more: Some(has_more) }`; at 101, `Err("Too many completion values: 101 (max: 100)")`, whatever `total` and `has_more`. | length | [`…CompletionInfo.with_pagination_of_length_eq_100`](Specs/Model.lean), [`…_101`](Specs/Model.lean) |
| F10 | `CompletionInfo::has_more_results` | `true` exactly when `has_more` is `Some(true)`; `None` reads as `false` (R3). | none | [`…CompletionInfo.has_more_results`](Specs/Model.lean) |
| F11 | `CompletionInfo::total_available` | `total`. | none | [`…CompletionInfo.total_available`](Specs/Model.lean) |
| F12 | `CompletionInfo::validate` | `Ok(())` exactly when there are at most 100 values; otherwise `Err` of the message for `values.len()`. `total` and `has_more` are not read (R2, **bug H47**); nothing in the SDK calls it (R11). `patch-15`. | none | [`…CompletionInfo.validate`](Specs/Model.lean) |
| F12 | (at 100, 101 values) | `Ok(())` whatever `total` and `has_more` (H47); at 101, `Err("Too many completion values: 101 (max: 100)")`. | length | [`…CompletionInfo.validate_of_length_eq_100`](Specs/Model.lean), [`…_101`](Specs/Model.lean) |
| F13 | `Default for CompleteResult` | Exactly `{ result_type: Some(ResultType::COMPLETE), completion: { values: [], total: None, has_more: None }, meta: None }`, not the field-wise default (R7); the result-type text is `"complete"`. | none | [`…CompleteResult.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| F15 | `Reference::for_prompt` | `Reference::Prompt { name, title: None }`, `name` the result of the caller's conversion; no title can be given (R4). | caller code | [`…Reference.for_prompt`](Specs/Model.lean) |
| F15 | (failing conversion) | The conversion's failure, unchanged. | caller code | [`…Reference.for_prompt_fail`](Specs/Model.lean) |
| F16 | `Reference::for_resource` | `Reference::Resource { uri }`, `uri` the result of the caller's conversion; not checked to be a URI (R10). | caller code | [`…Reference.for_resource`](Specs/Model.lean) |
| F16 | (failing conversion) | The conversion's failure, unchanged. | caller code | [`…Reference.for_resource_fail`](Specs/Model.lean) |
| F17 | `Reference::reference_type` | The bytes of `"ref/prompt"` for a prompt reference, of `"ref/resource"` for a resource reference: the serde tags of the two variants. | none | [`…Reference.reference_type`](Specs/Model.lean) |
| F18 | `ResourceTemplateReference::new` | `{ uri }`, `uri` the result of the caller's conversion (R10). | caller code | [`…ResourceTemplateReference.new`](Specs/Model.lean) |
| F18 | (failing conversion) | The conversion's failure, unchanged. | caller code | [`…ResourceTemplateReference.new_fail`](Specs/Model.lean) |
| F19 | `PromptReference::new` | `{ name, title: None }`, `name` the result of the caller's conversion (R10). | caller code | [`…PromptReference.new`](Specs/Model.lean) |
| F19 | (failing conversion) | The conversion's failure, unchanged. | caller code | [`…PromptReference.new_fail`](Specs/Model.lean) |
| F20 | `PromptReference::with_title` | `title` set to `Some(title.into())`, replacing a previous title (R9); `name` unchanged. | caller code | [`…PromptReference.with_title`](Specs/Model.lean) |
| F20 | (failing conversion) | The conversion's failure, unchanged. | caller code | [`…PromptReference.with_title_fail`](Specs/Model.lean) |
| F21 | `ArgumentInfo::new` | `{ name, value }`, the results of the caller's two conversions, `name` converted first (R10). | caller code | [`…ArgumentInfo.new`](Specs/Model.lean) |
| F21 | (failing conversion of `name`) | That failure; `value` is not converted. | caller code | [`…ArgumentInfo.new_fail_name`](Specs/Model.lean) |
| F21 | (failing conversion of `value`) | That failure, after `name` converted. | caller code | [`…ArgumentInfo.new_fail_value`](Specs/Model.lean) |
| F12 ∘ F08 | `with_all_values(v)?.validate()` | `Ok(())` for every `Ok` of F08. | successful call | [`…CompletionInfo.with_all_values_validate`](Specs/Model.lean) |
| F12 ∘ F09 | `with_pagination(v, t, h)?.validate()` | `Ok(())` for every `Ok` of F09, whatever `t` and `h` (H46, H47). | successful call | [`…CompletionInfo.with_pagination_validate`](Specs/Model.lean) |
| F10 ∘ F08 | `with_all_values(v)?.has_more_results()` | `false`. | successful call | [`…CompletionInfo.with_all_values_has_more_results`](Specs/Model.lean) |
| F11 ∘ F08 | `with_all_values(v)?.total_available()` | `Some(n)`, `n` the number of values. | successful call | [`…CompletionInfo.with_all_values_total_available`](Specs/Model.lean) |
| F10 ∘ F09 | `with_pagination(v, t, h)?.has_more_results()` | `h`. | successful call | [`…CompletionInfo.with_pagination_has_more_results`](Specs/Model.lean) |
| F11 ∘ F09 | `with_pagination(v, t, h)?.total_available()` | `t`, not checked against the values (H46). | successful call | [`…CompletionInfo.with_pagination_total_available`](Specs/Model.lean) |
| F15 = F19 | `Reference::for_prompt(n)` and `Reference::Prompt(PromptReference::new(n))` | The same `Result` for every instance and argument, failure included (R4). | none | [`…Reference.for_prompt_eq_promptReference_new`](Specs/Model.lean) |
| F16 = F18 | `Reference::for_resource(u)` and `Reference::Resource(ResourceTemplateReference::new(u))` | The same `Result` for every instance and argument, failure included. | none | [`…Reference.for_resource_eq_resourceTemplateReference_new`](Specs/Model.lean) |

**Subscription filter API, top-level public API** — [`Specs/Model.lean`](Specs/Model.lean), section
"Subscription filter API (Z01–Z13)" (`crates/rmcp/src/model.rs`, section "SUBSCRIPTIONS", upstream
lines 2234–2471; the 13 targets Z01–Z13, all top-level as no target calls another, with 5 failure
companions and 8 compositions: 26 theorems; the private patch-only helper Z03a `accepted_uris`,
which Z03 calls, is under "Internal guarantees"). Z03, Z04 and Z09 are about the copy with
translation patch 16
([`../trusted/patches/16-subscriptions.patch`](../trusted/patches/16-subscriptions.patch): hunk S1
moves the kept URIs of `intersection` into the loop `accepted_uris`, S2 iterates the flag pairs of
`is_subset_of` with `iter()` and writes `!(a == b)`, S3 builds the list of `resource_subscriptions`
with a `for` loop; decision ZD1), the other 10 targets about the **unmodified** source. Signed off
by the spec owner on 2026-12-02 (decision ZS1). No new definition: `Defs.CodecState.IterYields` (of
R15, reused unchanged). URI membership is `String` equality (byte equality). **Premises**: **caller
code** — Z09: the caller's `uris.into_iter()` returns an iterator that yields a finite list of items
and then `None` (`IterYields`), and each item converts by the caller's `into()` to the string at the
same position; Z10: the caller's `uri.into()` returns the string named (as R15, `prompt.rs`,
`resource.rs`; decision ZD2); **list size** — the result list has at most `usize::MAX` elements (the
Lean `Vec::push` bound; every Rust value meets it); **successful calls** — `is_subset_of_trans`
takes the two calls `= ok true` as hypotheses. **Rust-level condition** of Z09 (decisions ZD5–ZD5c;
not a Lean hypothesis: the statements hold for the patched loop, the condition says when they also
describe upstream's `collect`): the caller's iterator is finite, its `size_hint` returns without
side effect or panic with a lower bound not exceeding the items left, and no impl, written outside
the standard library, of an unstable std iterator-specialisation trait (`TrustedLen`,
`InPlaceIterable`, `TrustedRandomAccess`, `TrustedRandomAccessNoCoerce`, `TrustedStep`) applies to
the caller's iterator or anything it is built from (ZD5c); a finite length whose `Vec<String>` would
exceed `isize::MAX` bytes makes both forms fail at different points (not modelled). Not covered: the
`RequestParamsMeta` impl of `SubscriptionsListenRequestParams`, the listen result and
acknowledgement types (decision ZD3; their constructors, accessors and setters are RP23–RP31 of the
request/notification parameter builders since decisions RPD1–RPD3, below; their custom
`Deserialize`, `Deref`, `DerefMut` and `JsonSchema` stay not covered, RPD2, RPD3), the derived impls
(so the wire forms of `None` and `Some(vec![])` are stated only as Lean values), the `schemars`
meta-schema function, the `const_string!` marker `SubscriptionsListenRequestMethod` and the alias
`SubscriptionsListenRequest`, allocation failure and capacity overflow, the capacity of the built
vectors, and the drop of a replaced list or `_meta`. ZR1–ZR11 are recorded behaviours, not bugs
(decision ZS2; [`../docs/FINDINGS.md`](../docs/FINDINGS.md#recorded-behaviours-not-bugs)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| Z01 | `SubscriptionFilter::new` | Every field `None` (the derived `Default`). | none | [`Theorems.model.SubscriptionFilter.new`](Specs/Model.lean) |
| Z02 | `SubscriptionFilter::builder` | The builder holding the filter with every field `None`. | none | [`…SubscriptionFilter.builder`](Specs/Model.lean) |
| Z03 | `SubscriptionFilter::intersection` | Each flag `Some(true)` exactly when it is `Some(true)` in both filters, else `None` (ZR6). URIs: if both lists are present, `self`'s list filtered by membership in `other`'s, in `self`'s order with its duplicates (ZR1), and `None` if nothing is kept (ZR2); `None` if either list is `None`. `patch-16`. | none | [`…SubscriptionFilter.intersection`](Specs/Model.lean) |
| Z04 | `SubscriptionFilter::is_subset_of` | `true` exactly when each flag `Some(true)` in `self` is `Some(true)` in `other`, and, if `self` has a URI list, each of its URIs is in `other`'s list, which must be present; an absent or empty list of `self` passes (ZR5); membership only (ZR8). `patch-16`. | none | [`…SubscriptionFilter.is_subset_of`](Specs/Model.lean) |
| Z05 | `SubscriptionFilter::supported_by` | Each flag `Some(true)` exactly when `self`'s flag is `Some(true)` and the matching capability is present with `list_changed = Some(true)`, else `None` (ZR6); the URI list `self`'s, unchanged, exactly when `resources.subscribe = Some(true)`, else `None` (ZR3, ZR7). | none | [`…SubscriptionFilter.supported_by`](Specs/Model.lean) |
| Z06 | `SubscriptionFilterBuilder::tools_list_changed` | `tools_list_changed := Some(true)`, the other fields unchanged. | none | [`…SubscriptionFilterBuilder.tools_list_changed`](Specs/Model.lean) |
| Z07 | `SubscriptionFilterBuilder::prompts_list_changed` | `prompts_list_changed := Some(true)`, the other fields unchanged. | none | [`…SubscriptionFilterBuilder.prompts_list_changed`](Specs/Model.lean) |
| Z08 | `SubscriptionFilterBuilder::resources_list_changed` | `resources_list_changed := Some(true)`, the other fields unchanged. | none | [`…SubscriptionFilterBuilder.resources_list_changed`](Specs/Model.lean) |
| Z09 | `SubscriptionFilterBuilder::resource_subscriptions` | `resource_subscriptions := Some(strings)`, the converted items in iteration order, duplicates kept; any previous list replaced; an empty iterator gives `Some(vec![])` (ZR4, ZR9); the other fields unchanged. `patch-16`. | caller code, list size; Rust-level condition (not a Lean hypothesis) | [`…SubscriptionFilterBuilder.resource_subscriptions`](Specs/Model.lean) |
| Z09 | (failing `into_iter`) | The failure of the caller's `into_iter`, unchanged. | caller code | [`…resource_subscriptions_fail_into_iter`](Specs/Model.lean) |
| Z09 | (failing `into`) | The first failing conversion; no later item is converted. | caller code, list size; Rust-level condition | [`…resource_subscriptions_fail_into`](Specs/Model.lean) |
| Z09 | (too many items, Lean only) | `maximumSizeExceeded` when a push would exceed `usize::MAX` items (no Rust iterator gets there). | caller code; Rust-level condition | [`…resource_subscriptions_fail_size`](Specs/Model.lean) |
| Z10 | `SubscriptionFilterBuilder::resource_subscription` | The converted URI appended to the list, an absent list read as empty, duplicates kept (ZR9); the other fields unchanged. | caller code, list size | [`…SubscriptionFilterBuilder.resource_subscription`](Specs/Model.lean) |
| Z10 | (failing conversion) | That failure, unchanged. | caller code | [`…resource_subscription_fail_into`](Specs/Model.lean) |
| Z10 | (full list, Lean only) | `maximumSizeExceeded` for a list of `usize::MAX` URIs (no Rust `Vec<String>` has that many). | caller code | [`…resource_subscription_fail_size`](Specs/Model.lean) |
| Z11 | `SubscriptionFilterBuilder::build` | The stored filter, unchanged. | none | [`…SubscriptionFilterBuilder.build`](Specs/Model.lean) |
| Z12 | `SubscriptionsListenRequestParams::new` | `{ meta: None, notifications }`: the `_meta` the wire schema requires is left unset (ZR10). | none | [`…SubscriptionsListenRequestParams.new`](Specs/Model.lean) |
| Z13 | `SubscriptionsListenRequestParams::with_meta` | `meta := Some(meta)`, replacing a previous value; `notifications` unchanged. | none | [`…SubscriptionsListenRequestParams.with_meta`](Specs/Model.lean) |
| Z11 ∘ Z02 = Z01 | `builder().build()` and `new()` | The same `Result`. | none | [`…SubscriptionFilter.builder_build_eq_new`](Specs/Model.lean) |
| Z04 | `a.is_subset_of(&a)` | `true` (reflexive). | none | [`…SubscriptionFilter.is_subset_of_refl`](Specs/Model.lean) |
| Z04 | `a.is_subset_of(&b)`, `b.is_subset_of(&c)` | Both `true` give `a.is_subset_of(&c)` `true` (transitive). | successful calls | [`…SubscriptionFilter.is_subset_of_trans`](Specs/Model.lean) |
| Z04 ∘ Z03 | `a.intersection(&b).is_subset_of(&a)` | `true`, also for `Some(false)` flags and empty lists. | none | [`…SubscriptionFilter.intersection_is_subset_of_left`](Specs/Model.lean) |
| Z04 ∘ Z03 | `a.intersection(&b).is_subset_of(&b)` | `true`, although the list follows `a`'s order and multiplicity (ZR1, ZR8). | none | [`…SubscriptionFilter.intersection_is_subset_of_right`](Specs/Model.lean) |
| Z04 ∘ Z05 | `a.supported_by(&c).is_subset_of(&a)` | `true`. | none | [`…SubscriptionFilter.supported_by_is_subset_of`](Specs/Model.lean) |
| Z05 ∘ Z05 | `a.supported_by(&c).supported_by(&c)` | `a.supported_by(&c)`, the same `Result` (idempotent). | none | [`…SubscriptionFilter.supported_by_supported_by`](Specs/Model.lean) |
| Z03, Z04, Z05 | the `subscriptions/listen` pipeline (`handler/server.rs` lines 189–191) | The accepted filter `requested.intersection(&candidate).intersection(&requested.supported_by(&capabilities))` passes the client's check `is_subset_of(&requested)` (`service/client.rs` line 1349) and is a subset of the advertised filter, for every `requested`, `candidate` and `capabilities` (before serialization). | none | [`…SubscriptionFilter.listen_accepted_is_subset_of`](Specs/Model.lean) |

**Initialization and discovery API, top-level public API** — [`Specs/Model.lean`](Specs/Model.lean),
section "Initialization and discovery API (I01–I35)" (`crates/rmcp/src/model.rs`, upstream lines
156–1754; the 29 top-level targets I04–I15, I18–I30, I32–I35 with 11 failure companions, the
corollary of I22 under "every key fits" and 6 compositions: 47 theorems; I01 `Default for
ProtocolVersion`, I02 `as_str`, I03 `has_initialize` (with its two compositions, since the
`handler/server` cycle, decision HSS2, 2026-12-08), I16 `server_info`, I17 `set_server_info` and I31
`from_build_env`, which other targets call, the patch-only helpers I04a, I04b and the private I16a,
I17a, with their companions and the compositions I16 ∘ I17 and I16 ∘ I18 (the latter since decision
MHD9a, 2026-12-05), are under "Internal guarantees"). I04, I16–I19 and I22 are about the copy with
translation patch 17
([`../trusted/patches/17-initialization.patch`](../trusted/patches/17-initialization.patch): hunk K1
replaces the `take_while(..).count()` of `known_up_to` by the loop helper `count_known_up_to` and
its loop-free predicate `known_at_most`; D1 and D2 move the
`serde_json::from_value(value.clone()).ok()` of `server_info_from_meta` and the
`serde_json::to_value(..).expect(..)` of `set_server_info_on_meta`, unchanged, into
`prim::implementation_from_value` and `prim::implementation_to_value` of the module `prim` of patch
15; decision ID1), the other 29 targets about the **unmodified** source. Signed off by the spec
owner on 2026-12-02 (decision IS1). No new definition: `Defs.utf8Bytes`, `Defs.Meta.versionBytes`,
`Defs.Meta.VersionFits`, `Defs.Meta.KeysFit`, `Defs.Meta.Inserted`, `Defs.Skill.mapLookup`,
`Defs.Skill.UsizeFits`. Version texts are compared as UTF-8 bytes (the `PartialOrd` of `str`). The
server information under the key `"io.modelcontextprotocol/serverInfo"` is written as the opaque
outcome `ExtModel.encodeImplementation info` (patch 09, decision YD1) and read as the new opaque
outcome `ExtModel.decodeImplementationOwned v` (decision ID3), neither opened. **Premises**: **(P)
version fits** — an owned version text read through `as_str` has at most `usize::MAX` UTF-8 bytes
(the exact success condition of the `String::borrow` model; every Rust `String` meets it), its
negation in the `_fail` companions of I03, I04; **(K) reached keys fit** — in I22, if the meta is
`Some(m)`, every key that the lookup borrows before the first key equal to
`"io.modelcontextprotocol/serverInfo"` has at most `usize::MAX` UTF-8 bytes (exactly the success
condition of the `Map::get` model; a Lean-only size condition, met by every Rust map; precedent
F03), its negation in the `_fail` companion; **(KF) every key fits** — `Defs.Meta.KeysFit` on the
map read (implies (K)), for the corollary and the compositions; **(RT) round trip** —
`decodeImplementationOwned (encodeImplementation info) = some info` for the specific `info` stored,
never for every value (two opaque constants, so no Lean proof can discharge it; backed by the Rust
tests `i17_external_models` and `i17_discover_result_server_info`); **caller code** — the caller's
`Into<String>` conversions return the strings named (as `resource.rs`, `prompt.rs`); **successful
calls** — `has_initialize_of_le` and `known_up_to_prefix_of_le` take the calls `= ok …` as
hypotheses. Writers need no premise; `Inserted` determines the entries of a sorted map (every Rust
`BTreeMap`). Not covered (decision ID4): the `RequestParamsMeta` impl of `InitializeRequestParams`,
`Display for ProtocolVersion`, the derived, serde and `schemars` impls (so the wire forms), the
constants `LATEST_WITH_INITIALIZE` and `STANDARD_HEADERS` (not translated), the `env!` expansion
itself (the translated build's literals `"rmcp"` and `"3.10.0"`), the `serde_json` feature
`preserve_order`, a stack overflow on a deeply nested `Value` under the server-info key (a stated
exception), drop glue and allocation failure. IR3, IR4 and IR10 are bugs H48, H49 and H50 (IR10
concerns `negotiate_protocol_version`, a target since the `handler/server` cycle, HS04, whose
statements state it; see "Internal guarantees"); IR1, IR2 and IR5–IR9 are recorded behaviours, not
bugs (decision IS2; [`../docs/FINDINGS.md`](../docs/FINDINGS.md)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| I04 | `ProtocolVersion::known_up_to` | A prefix of `KNOWN_VERSIONS`, whose texts are exactly the known texts `≤` the bytes of `max` (`"10000-01-01"` gives `[]`, `"9"` all five; IR2). `patch-17`. | (P) | [`…ProtocolVersion.known_up_to`](Specs/Model.lean) |
| I04 | (owned `max` too long, Lean only) | `maximumSizeExceeded`, before any comparison. | negation of (P) | [`…ProtocolVersion.known_up_to_fail`](Specs/Model.lean) |
| I05 | `InitializeRequestParams::new` | `{ meta: None, protocol_version: V_2026_07_28, capabilities, client_info }`, a version without the handshake (IR4, H49). | none | [`…InitializeRequestParams.new`](Specs/Model.lean) |
| I06 | `InitializeRequestParams::with_protocol_version` | The version replaced, the other fields unchanged. | none | [`…InitializeRequestParams.with_protocol_version`](Specs/Model.lean) |
| I07 | `InitializeResult::new` | Version `V_2026_07_28` (IR4, H49), the given capabilities, server info `rmcp 3.10.0` with the optional fields `None` (IR3, H48), no instructions, no `_meta`. | none | [`…InitializeResult.new`](Specs/Model.lean) |
| I08 | `InitializeResult::with_instructions` | `instructions := Some(s)`, not validated (IR9); a failing `into` is the outcome (`_fail`). | caller code | [`…InitializeResult.with_instructions`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| I09 | `InitializeResult::with_server_info` | The server info replaced. | none | [`…InitializeResult.with_server_info`](Specs/Model.lean) |
| I10 | `InitializeResult::with_protocol_version` | The version replaced. | none | [`…InitializeResult.with_protocol_version`](Specs/Model.lean) |
| I11 | `ServerPeerInfo::new` | `{ protocol_version, capabilities, server_info: None, instructions: None, meta: None }`. | none | [`…ServerPeerInfo.new`](Specs/Model.lean) |
| I12 | `ServerPeerInfo::with_server_info` | `server_info := Some(info)`. | none | [`…ServerPeerInfo.with_server_info`](Specs/Model.lean) |
| I13 | `ServerPeerInfo::with_instructions` | `instructions := Some(s)` (IR9); a failing `into` is the outcome (`_fail`). | caller code | [`…ServerPeerInfo.with_instructions`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| I14 | `From<InitializeResult> for ServerPeerInfo` | Every field moved, the server info wrapped in `Some` (no serde round trip, unlike I22). | none | [`…ServerPeerInfo.Insts.CoreConvertFromInitializeResult.from`](Specs/Model.lean) |
| I15 | `DiscoverResult::new` | `result_type` `COMPLETE`, the given versions and capabilities, no instructions, `ttl_ms` 0, `cache_scope` `Private`, no `_meta`. | none | [`…DiscoverResult.new`](Specs/Model.lean) |
| I18 | `DiscoverResult::with_server_info` | As I17: `_meta` created if absent, the key set to `encodeImplementation info` (`Inserted`), the other fields unchanged. `patch-17`. | none | [`…DiscoverResult.with_server_info`](Specs/Model.lean) |
| I19 | `DiscoverResult::from_server_info` | `COMPLETE`, the given versions, the config's capabilities, instructions and `_meta` with its server info under the key (an earlier value replaced), `ttl_ms` 0, `Private`; the config's version dropped (IR6). `patch-17`. | none | [`…DiscoverResult.from_server_info`](Specs/Model.lean) |
| I20 | `DiscoverResult::with_ttl_ms` | `ttl_ms` replaced (any `u64`). | none | [`…DiscoverResult.with_ttl_ms`](Specs/Model.lean) |
| I21 | `DiscoverResult::with_cache_scope` | `cache_scope` replaced. | none | [`…DiscoverResult.with_cache_scope`](Specs/Model.lean) |
| I22 | `ServerPeerInfo::from_discover_result` | The given version, unchecked against `supported_versions` (IR7); the result's capabilities, instructions and whole `_meta`; `server_info` `None` without `_meta` or key, else `decodeImplementationOwned` of the stored value (also `None` if it does not decode, IR5). `patch-17`. | (K) | [`…ServerPeerInfo.from_discover_result`](Specs/Model.lean) |
| I22 | (a reached key too long, Lean only) | `maximumSizeExceeded`. | negation of (K) | [`…ServerPeerInfo.from_discover_result_fail`](Specs/Model.lean) |
| I22 | (every key fits) | As I22. | (KF) | [`…ServerPeerInfo.from_discover_result_of_keys_fit`](Specs/Model.lean) |
| I23 | `Default for InitializeResult` | As I07 with the all-`None` capabilities (IR3, H48; IR4, H49). | none | [`…InitializeResult.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| I24 | `Default for InitializeRequestParams` | No `_meta`, `V_2026_07_28`, the all-`None` capabilities, client info `rmcp 3.10.0` (IR3, H48; IR4, H49). | none | [`…InitializeRequestParams.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| I25 | `Icon::new` | `{ src, mime_type: None, sizes: None, theme: None }`, `src` not checked (IR9); a failing `into` is the outcome (`_fail`). | caller code | [`…Icon.new`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| I26 | `Icon::with_mime_type` | `mime_type := Some(s)` (IR9); `_fail` as I25. | caller code | [`…Icon.with_mime_type`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| I27 | `Icon::with_sizes` | `sizes := Some(sizes)`, also `Some(vec![])` (IR9). | none | [`…Icon.with_sizes`](Specs/Model.lean) |
| I28 | `Icon::with_theme` | `theme := Some(theme)`. | none | [`…Icon.with_theme`](Specs/Model.lean) |
| I29 | `Default for Implementation` | `rmcp 3.10.0`, the optional fields `None` (IR3, H48). | none | [`…Implementation.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| I30 | `Implementation::new` | `{ name, version }` with the optional fields `None`, any strings (IR9); the first failing `into`, `name` before `version`, is the outcome (`_fail_name`, `_fail_version`). | caller code | [`…Implementation.new`](Specs/Model.lean), [`…_fail_name`](Specs/Model.lean), [`…_fail_version`](Specs/Model.lean) |
| I32 | `Implementation::with_title` | `title := Some(s)`; `_fail` as I25. | caller code | [`…Implementation.with_title`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| I33 | `Implementation::with_description` | `description := Some(s)`; `_fail` as I25. | caller code | [`…Implementation.with_description`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| I34 | `Implementation::with_icons` | `icons := Some(icons)`. | none | [`…Implementation.with_icons`](Specs/Model.lean) |
| I35 | `Implementation::with_website_url` | `website_url := Some(s)`, not checked as a URL (IR9); `_fail` as I25. | caller code | [`…Implementation.with_website_url`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| I04 | monotone | `a ≤ b` (bytes): `known_up_to(a)` is a prefix of `known_up_to(b)`. | successful calls | [`…ProtocolVersion.known_up_to_prefix_of_le`](Specs/Model.lean) |
| I04 | at a known version | The `i`-th known version gives the first `i + 1` known versions. | none | [`…ProtocolVersion.known_up_to_getElem_known_versions`](Specs/Model.lean) |
| I23 = I07 | `InitializeResult::default()` | `new(ServerCapabilities::default())`. | none | [`…InitializeResult.default_eq_new`](Specs/Model.lean) |
| I24 = I05 | `InitializeRequestParams::default()` | `new(ClientCapabilities::default(), Implementation::default())`. | none | [`…InitializeRequestParams.default_eq_new`](Specs/Model.lean) |
| I22 ∘ I19 | `from_server_info`, then `from_discover_result` | The given version, the config's capabilities and instructions, server info `decodeImplementationOwned (encodeImplementation config.server_info)`, unopened (IR8). | (KF) | [`…ServerPeerInfo.from_discover_result_from_server_info`](Specs/Model.lean) |
| I22 ∘ I19 | the same, for a server info that round-trips | As above with server info `Some(config.server_info)` (IR8). | (KF), (RT) | [`…ServerPeerInfo.from_discover_result_from_server_info_of_decode_encode`](Specs/Model.lean) |

**Sampling API, top-level public API** — [`Specs/Model.lean`](Specs/Model.lean), section
"Sampling API (O01–O45)" (`crates/rmcp/src/model.rs`, upstream lines 2894–3489 and 4499–4533; the
38 top-level targets O01–O04, O06–O10, O15–O22, O24–O34, O36–O45 with 14 failure companions, the
`Ok`-iff corollary and the general corollary of O34, its 12 concrete vectors and 5 compositions: 71
theorems; O05 `SamplingContent::iter`, O11 `text`, O12 `tool_use`, O13 `tool_result`, O14
`SamplingMessage::new`, O23 `TryFrom<ContentBlock> for SamplingMessageContentBlock` and O35
`ModelPreferences::new`, which other targets call, the private O34a
`validate_tool_use_result_balance` and the patch-only helpers O34b–O34f, with their companions and
the composition `ModelPreferences.default_eq_new`, are under "Internal guarantees"). O05, O34 and
O42–O45 are about the copy with translation patch 18
([`../trusted/patches/18-sampling.patch`](../trusted/patches/18-sampling.patch): hunk E1 builds the
one-item vector of `iter` with `Vec::new()` and `push`; V1 and V2 move the loops of `validate` and
of its private balance check into patch-only helpers and the two `format!` texts, unchanged, into
`prim::unmatched_tool_result_message` and `prim::unbalanced_tool_use_message` of the module `prim`
of patch 15; R1 renames the field `model` of `CreateMessageResult` to `model_id` for Lean only, R2
the parameters `model`, R3 writes `!(a == b)`; decision OD1), the other 39 targets about the
**unmodified** source. Signed off by the spec owner on 2026-12-03 (decision OS1). Definitions:
`Defs.Sampling` ([`Defs/Sampling.lean`](Defs/Sampling.lean), signed off with the statements:
`validateResult` and the definitions it uses list the checks of `validate` in the Rust order with
their lines), `Defs.utf8Bytes`, `Defs.Skill.UsizeFits`. The balance error lists the ids through
`ExtModel.stringsDebug` (the `{:?}` of `Vec<String>`), unopened, exact and computable for ASCII ids;
every non-ASCII character goes through the opaque predicate `ExtModel.nonAsciiDebugEscaped`
(decisions OD2, OD2a). **Premises**: **caller code** — the caller's `into()` returns the value
named (`_fail` companions: the failing conversion, in Rust's order of evaluation, `id` before
`name`); **(U)** — the bytes of the `&str` of O22 are the UTF-8 encoding of a string (every Rust
`&str`); **(Ū)** its negation (Lean only); **(V)** — `Defs.Sampling.ValidateFits`: when no message
has a role or mixing error, the pending-id vector fits in `usize::MAX` entries (Lean only) and the
error text of the balance pass, if any, has at most `isize::MAX` UTF-8 bytes (which also bounds an
unmatched id by `usize::MAX` bytes); every Rust value meets the first, and the second fails only
for an unmatched id of nearly `isize::MAX` bytes or balance ids totalling at least about
`isize::MAX / 6` bytes, far beyond the `2^57`-byte address space of `x86_64`; **(V̄)** each way to
violate (V), one `_fail` companion each (`maximumSizeExceeded`, `maximumSizeExceeded`, `panic`,
`panic`); **(M)** — the balance text of `[i]` has at most `isize::MAX` bytes; **successful calls**
— the compositions take the calls `= ok …` as hypotheses. The four `f32` setters O29, O37–O39 state
the field that is set, with the value unchanged, and nothing about the float (decision OD5, float
rule). Not covered (decision OD4 and the section's "Not covered"): `SamplingContent::{into_vec,
is_empty, len, first}` as sampling targets (M09–M12 above), the `RequestParamsMeta` impl of
`CreateMessageRequestParams`, the derived, serde and `schemars` impls (so the wire forms,
including the wire name `model` of the Lean field `model_id`), the `STOP_REASON_*` constants, the
float values, the `impl Iterator` type and the capacity of O05, drop glue, allocation failure and
the SDK callers of the two `validate` functions (OR12). OR1, OR4 and OR12 are bugs H51, H52 and H53
(OR12 concerns the non-target callers and has no statement); OR2, OR3 and OR5–OR11 are recorded
behaviours, not bugs (decision OS2; [`../docs/FINDINGS.md`](../docs/FINDINGS.md)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| O01 | `ToolChoice::auto` | `{ mode: Some(Auto) }`. | none | [`Theorems.model.ToolChoice.auto`](Specs/Model.lean) |
| O02 | `ToolChoice::required` | `{ mode: Some(Required) }`. | none | [`…ToolChoice.required`](Specs/Model.lean) |
| O03 | `ToolChoice::none` | `{ mode: Some(None) }`, not the derived default `{ mode: None }` (OR10). | none | [`…ToolChoice.none`](Specs/Model.lean) |
| O04 | `Default for SamplingContent<T>` | `Multiple(vec![])`, the empty content (OR11). | none | [`…SamplingContent.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| O06 | `SamplingMessageContentBlock::as_text` | `Some(t)` for `Text(t)`, else `None`. | none | [`…SamplingMessageContentBlock.as_text`](Specs/Model.lean) |
| O07 | `SamplingMessageContentBlock::as_tool_use` | `Some(u)` for `ToolUse(u)`, else `None`. | none | [`…SamplingMessageContentBlock.as_tool_use`](Specs/Model.lean) |
| O08 | `SamplingMessageContentBlock::as_tool_result` | `Some(r)` for `ToolResult(r)`, else `None`. | none | [`…SamplingMessageContentBlock.as_tool_result`](Specs/Model.lean) |
| O09 | `From<T> for SamplingContent<T>` | `Single(item)`. | none | [`…SamplingContent.Insts.CoreConvertFrom.from`](Specs/Model.lean) |
| O10 | `From<Vec<T>> for SamplingContent<T>` | `Multiple(items)`. | none | [`…SamplingContent.Insts.CoreConvertFromVec.from`](Specs/Model.lean) |
| O15 | `SamplingMessage::new_multiple` | `{ role, content: Multiple(contents), meta: None }`. | none | [`…SamplingMessage.new_multiple`](Specs/Model.lean) |
| O16 | `SamplingMessage::user_text` | `{ User, Single(Text { s, None, None }), None }`; a failing `into` is the outcome (`_fail`). | caller code | [`…SamplingMessage.user_text`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| O17 | `SamplingMessage::assistant_text` | As O16 with the role `Assistant`. | caller code | [`…SamplingMessage.assistant_text`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| O18 | `SamplingMessage::user_tool_result` | `{ User, Single(ToolResult(r)), None }`, `r` with the converted `tool_use_id` and the `content` given, the other fields `None` (the struct of B15); `_fail` as O16. | caller code | [`…SamplingMessage.user_tool_result`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| O19 | `SamplingMessage::assistant_tool_use` | `{ Assistant, Single(ToolUse(u)), None }`, `u` with the converted `id` and `name`, the `input` given and `meta` `None` (the struct of B14); the first failing `into`, `id` before `name`, is the outcome. | caller code | [`…SamplingMessage.assistant_tool_use`](Specs/Model.lean), [`…_fail_id`](Specs/Model.lean), [`…_fail_name`](Specs/Model.lean) |
| O20 | `From<TextContent> for SamplingMessageContentBlock` | `Text(text)`. | none | [`…SamplingMessageContentBlock.Insts.CoreConvertFromTextContent.from`](Specs/Model.lean) |
| O21 | `From<String> for SamplingMessageContentBlock` | `Text { text, None, None }`. | none | [`…SamplingMessageContentBlock.Insts.CoreConvertFromString.from`](Specs/Model.lean) |
| O22 | `From<&str> for SamplingMessageContentBlock` | `Text { s, None, None }` for the string `s` whose UTF-8 bytes the `&str` holds; `undef` when no string has these bytes (`_fail`, Lean only). | (U); `_fail`: (Ū) | [`…SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| O24 | `TryFrom<ContentBlock> for SamplingContent<SamplingMessageContentBlock>` | As O23, the `Ok` wrapped in `Single`: `Text`, `Image`, `Audio` moved unchanged; `Resource` and `ResourceLink` give `Err` of the exact text, e.g. `"Resource content is not supported in sampling messages"` (OR9). | none | [`…SamplingContentSamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from`](Specs/Model.lean) |
| O25 | `CreateMessageRequestParams::new` | `messages` and `max_tokens` as given, every other field `None`. | none | [`…CreateMessageRequestParams.new`](Specs/Model.lean) |
| O26 | `CreateMessageRequestParams::with_model_preferences` | `model_preferences := Some(p)`, replacing (OR7). | none | [`…CreateMessageRequestParams.with_model_preferences`](Specs/Model.lean) |
| O27 | `CreateMessageRequestParams::with_system_prompt` | `system_prompt := Some(s)`; `_fail` as O16. | caller code | [`…CreateMessageRequestParams.with_system_prompt`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| O28 | `CreateMessageRequestParams::with_include_context` | `include_context := Some(c)`. | none | [`…CreateMessageRequestParams.with_include_context`](Specs/Model.lean) |
| O29 | `CreateMessageRequestParams::with_temperature` | `temperature := Some(t)`, `t` unchanged and unchecked (NaN, negative, above 1; OR7). | none | [`…CreateMessageRequestParams.with_temperature`](Specs/Model.lean) |
| O30 | `CreateMessageRequestParams::with_stop_sequences` | `stop_sequences := Some(v)`, also `Some([])` (OR7). | none | [`…CreateMessageRequestParams.with_stop_sequences`](Specs/Model.lean) |
| O31 | `CreateMessageRequestParams::with_metadata` | `metadata := Some(m)`. | none | [`…CreateMessageRequestParams.with_metadata`](Specs/Model.lean) |
| O32 | `CreateMessageRequestParams::with_tools` | `tools := Some(v)`, also `Some([])` (OR7). | none | [`…CreateMessageRequestParams.with_tools`](Specs/Model.lean) |
| O33 | `CreateMessageRequestParams::with_tool_choice` | `tool_choice := Some(c)`. | none | [`…CreateMessageRequestParams.with_tool_choice`](Specs/Model.lean) |
| O34 | `CreateMessageRequestParams::validate` | `Defs.Sampling.validateResult self.messages`: the first message's role or mixing error (every item's role check before the message's mixing check, messages in order), else the balance result: the first ToolResult whose id is not pending gives the unmatched error with the id verbatim, a ToolResult removes every pending copy of its id, and ids left pending give the unbalanced error in `Debug` form; reads only `messages` (OR1–OR6; H51, H52). `patch-18`. | (V) | [`…CreateMessageRequestParams.validate`](Specs/Model.lean) |
| O34 | `validate` (`Ok` iff) | `Ok(())` exactly when no message has a role or mixing error and the balance pass leaves no id unmatched or pending. | (V) | [`…CreateMessageRequestParams.validate_eq_ok_iff`](Specs/Model.lean) |
| O34 | `validate` (outside (V), Lean only or above `isize::MAX` bytes) | Exactly: `maximumSizeExceeded` for a pending vector over `usize::MAX` entries, `maximumSizeExceeded` for an unmatched id over `usize::MAX` bytes, `panic` for an unmatched or unbalanced text over `isize::MAX` bytes. | (V̄), one case each | [`…validate_fail_pending`](Specs/Model.lean), [`…validate_fail_unmatched_id`](Specs/Model.lean), [`…validate_fail_unmatched_message`](Specs/Model.lean), [`…validate_fail_unbalanced_message`](Specs/Model.lean) |
| O36 | `ModelPreferences::with_hints` | `hints := Some(v)`. | none | [`…ModelPreferences.with_hints`](Specs/Model.lean) |
| O37 | `ModelPreferences::with_cost_priority` | `cost_priority := Some(p)`, `p` unchanged and unchecked, although the field doc says 0.0 to 1.0 (OR7). | none | [`…ModelPreferences.with_cost_priority`](Specs/Model.lean) |
| O38 | `ModelPreferences::with_speed_priority` | `speed_priority := Some(p)`, likewise (OR7). | none | [`…ModelPreferences.with_speed_priority`](Specs/Model.lean) |
| O39 | `ModelPreferences::with_intelligence_priority` | `intelligence_priority := Some(p)`, likewise (OR7). | none | [`…ModelPreferences.with_intelligence_priority`](Specs/Model.lean) |
| O40 | `Default for ModelPreferences` | Every field `None`. | none | [`…ModelPreferences.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| O41 | `ModelHint::new` | `{ name: Some(s) }`; `_fail` as O16. | caller code | [`…ModelHint.new`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| O42 | `CreateMessageResult::new` | `{ model_id, stop_reason: None, message }` with the given model text and message, the role of the message not checked (OR8). `patch-18`. | none | [`…CreateMessageResult.new`](Specs/Model.lean) |
| O43 | `CreateMessageResult::with_stop_reason` | `stop_reason := Some(s)`, any text, not only the `STOP_REASON_*` constants (OR7); `_fail` as O16. `patch-18`. | caller code | [`…CreateMessageResult.with_stop_reason`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| O44 | `CreateMessageResult::with_model` | `model_id := s` (the Rust field `model`); `_fail` as O16. `patch-18`. | caller code | [`…CreateMessageResult.with_model`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| O45 | `CreateMessageResult::validate` | `Ok(())` exactly when the message's role is `Assistant`, else `Err("CreateMessageResult role must be 'assistant'")`; the content is not read (OR8). `patch-18`. | none | [`…CreateMessageResult.validate`](Specs/Model.lean) |
| O34 | no tool items | `Ok(())` when no message holds a ToolUse or ToolResult. | none | [`…CreateMessageRequestParams.validate_eq_ok_of_no_tool_items`](Specs/Model.lean) |
| O34 | vector (OR1, H51) | `[use a, use a, result a]`: `Ok(())`. | none | [`…validate_duplicate_tool_use_ids`](Specs/Model.lean) |
| O34 | vector (OR1, H51) | One assistant message `[use a, use a]`, then `result a`: `Ok(())`. | none | [`…validate_duplicate_tool_use_ids_multiple`](Specs/Model.lean) |
| O34 | vector (OR2) | `[result a, use a]`: the unmatched error for `a`. | none | [`…validate_tool_result_before_tool_use`](Specs/Model.lean) |
| O34 | vector (OR2) | `[use a, result a, result a]`: the unmatched error for `a`. | none | [`…validate_repeated_tool_result`](Specs/Model.lean) |
| O34 | vector (OR3) | A user message `[result a, text, use b]`: the ToolUse role error, not the mixing error. | none | [`…validate_role_error_before_mixed_content`](Specs/Model.lean) |
| O34 | vector | A user message `[result a, text]`: the mixing error. | none | [`…validate_mixed_tool_result_content`](Specs/Model.lean) |
| O34 | vector | An assistant message with `result a`: the ToolResult role error. | none | [`…validate_tool_result_in_assistant_message`](Specs/Model.lean) |
| O34 | vector (OR3) | `[use a, user use b]`: the role error, not the balance error. | none | [`…validate_role_error_before_balance`](Specs/Model.lean) |
| O34 | vector (OR4, H52) | `[use a, use b"c, use a]`: `ToolUse with id(s) ["a", "b\"c", "a"] not balanced with ToolResult`. | none | [`…validate_unbalanced_tool_uses`](Specs/Model.lean) |
| O34 | vector (OR4, H52) | `[use a, result it's]`: `ToolResult with toolUseId 'it's' has no matching ToolUse`, the id unescaped. | none | [`…validate_unmatched_id_verbatim`](Specs/Model.lean) |
| O34 | vector (OR5) | No messages: `Ok(())`. | none | [`…validate_empty_messages`](Specs/Model.lean) |
| O34 | vector (OR5) | One message with `Multiple(vec![])`: `Ok(())`. | none | [`…validate_empty_content`](Specs/Model.lean) |
| O34 ∘ O25 ∘ O16/O17 | text messages | `Ok(())` for messages built by `user_text` and `assistant_text`. | successful calls | [`…CreateMessageRequestParams.validate_new_of_text_messages`](Specs/Model.lean) |
| O34 ∘ O25 ∘ O19, O18 | a tool round trip | `[assistant_tool_use(i, …), user_tool_result(i, …)]`: `Ok(())`. | caller code (`id`, `tool_use_id`), successful calls | [`…CreateMessageRequestParams.validate_new_tool_round_trip`](Specs/Model.lean) |
| O34 ∘ O25 ∘ O19 | a tool use without result | `Err` of the unbalanced text of `[i]`. | caller code (`id`), successful calls, (M) | [`…CreateMessageRequestParams.validate_new_assistant_tool_use`](Specs/Model.lean) |
| O45 ∘ O42 ∘ O17 | `assistant_text`, `new`, `validate` | `Ok(())`. | successful calls | [`…CreateMessageResult.validate_new_assistant_text`](Specs/Model.lean) |
| O45 ∘ O42 ∘ O16 | `user_text`, `new`, `validate` | `Err("CreateMessageResult role must be 'assistant'")`: `new` accepts a user message (OR8). | successful calls | [`…CreateMessageResult.validate_new_user_text`](Specs/Model.lean) |

**Tool-call API, top-level public API** — [`Specs/Model.lean`](Specs/Model.lean), section
"Tool-call API (D01–D11)" (`crates/rmcp/src/model.rs`, upstream lines 4227–4461; the 10 top-level
targets D01, D02, D04–D11 with 5 failure companions (D04, D05, D07, D08, D11), one corollary of D07,
2 concrete vectors of D04/D05 and 6 compositions: 24 theorems; D03 `CallToolResult::error`, which
the `handler/server` code calls, and the composition D07 ∘ D03 are under "Internal guarantees",
decision HSS2, 2026-12-08; all 26 were top-level when signed off). D04, D05 and D07 are about the
copy with translation patch 19
([`../trusted/patches/19-toolcall.patch`](../trusted/patches/19-toolcall.patch): hunk H1 moves the
`value.to_string()` of `structured` and `structured_error`, unchanged, into
`prim::value_to_string` of the module `prim` of patch 15; T1 replaces the `match` of `into_typed`
by two early returns and a final call in the same order and builds `Value::Null` in
`prim::null_value`; decision DD1), the other 8 targets about the **unmodified** source. Signed off
by the spec owner on 2026-12-04 (decision DS1). Definitions: `Defs.ToolCall.JsonTextFits`
([`Defs/ToolCall.lean`](Defs/ToolCall.lean), signed off with the statements), `Defs.utf8Bytes`,
`Defs.Skill.UsizeFits`. D04/D05 state the content as one text block holding the exact compact JSON
text `ExtModel.jsonText` of the value (`serde_json 1.0.158`; only a float's text is the opaque
`ExtModel.f64JsonText`, of at most 24 bytes, decision DD2a; the vectors hold no float). D07 says
which opaque decoder (`ExtModel.serdeJsonFromValue`, `ExtModel.serdeJsonFromStr`) is applied to
what, in the Rust order of its three cases; no statement opens a decoder or relates two decoder
outcomes (decision DD2). **Premises**: **caller code** — the caller's `into()` returns the value
named (D08, D11; `_fail`: the failing conversion); **(J)** — `Defs.ToolCall.JsonTextFits v`: the
compact JSON text of `v` has at most `isize::MAX` UTF-8 bytes (it fails only for values far beyond
the `2^57`-byte address space of `x86_64`); **(J̄)** its negation: `panic` (the capacity overflow of
the text's `String`); **(S)** — with no structured content and a text first block, its text has at
most `usize::MAX` bytes (every Rust `String`); **(S̄)** its negation: `maximumSizeExceeded` (Lean
only). Not covered (decisions DD3, DD4 and the section's "Not covered"): the custom `Deserialize`
of `CallToolResult` (its wire rules are recorded as DR9, without a statement), the
`RequestParamsMeta` impl and the derived `Default` of `CallToolRequestParams`, the derived, serde
and `schemars` impls, what the decoders return, the text of a float, drop glue, allocation failure
and a stack overflow on a deeply nested `Value`. DR1, DR3, DR4 and DR5 are bugs H54, H55, H56 and
H57; DR2 and DR6–DR9 are recorded behaviours, not bugs (decision DS2;
[`../docs/FINDINGS.md`](../docs/FINDINGS.md)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| D01 | `Default for CallToolResult` | `{ result_type: Some(COMPLETE), content: [], structured_content: None, is_error: None, meta: None }`, unlike `success(vec![])` (DR6). | none | [`Theorems.model.CallToolResult.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| D02 | `CallToolResult::success` | `{ Some(COMPLETE), content, None, Some(false), None }`, the content unchanged, empty allowed (DR6). | none | [`…CallToolResult.success`](Specs/Model.lean) |
| D04 | `CallToolResult::structured` | `content` is the one text block of the compact JSON text of `v`, `structured_content` is `Some(v)`, `is_error` `Some(false)`, `result_type` `Some(COMPLETE)`, `meta` `None` (DR7); over `isize::MAX` bytes of text: `panic` (`_fail`). | (J); `_fail`: (J̄) | [`…CallToolResult.structured`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| D05 | `CallToolResult::structured_error` | As D04 with `is_error: Some(true)` (DR7). | (J); `_fail`: (J̄) | [`…CallToolResult.structured_error`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| D06 | `CallToolResult::with_meta` | `meta := meta`: `None` clears, `Some(m)` replaces; every other field unchanged (DR8). | none | [`…CallToolResult.with_meta`](Specs/Model.lean) |
| D07 | `CallToolResult::into_typed<T>` | `from_value(v)` if `structured_content` is `Some(v)`; else `from_str` of the first block's text if the first block is text; else `from_value(Null)`; `is_error` is not read (DR1–DR5, bugs H54–H57); a first text over `usize::MAX` bytes: `maximumSizeExceeded` (`_fail`, Lean only). | (S); `_fail`: (S̄) | [`…CallToolResult.into_typed`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| D08 | `CallToolRequestParams::new` | `{ meta: None, name: name.into(), arguments: None, input_responses: None, request_state: None }`, any name (DR8); a failing `into` is the outcome (`_fail`). | caller code | [`…CallToolRequestParams.new`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| D09 | `CallToolRequestParams::with_arguments` | `arguments := Some(a)`, any map, `Some({})` for an empty one; replacing (DR8). | none | [`…CallToolRequestParams.with_arguments`](Specs/Model.lean) |
| D10 | `CallToolRequestParams::with_input_responses` | `input_responses := Some(r)`, replacing, independent of `request_state` (DR8). | none | [`…CallToolRequestParams.with_input_responses`](Specs/Model.lean) |
| D11 | `CallToolRequestParams::with_request_state` | `request_state := Some(s.into())`, replacing, independent of `input_responses` (DR8); a failing `into` is the outcome (`_fail`). | caller code | [`…CallToolRequestParams.with_request_state`](Specs/Model.lean), [`…_fail`](Specs/Model.lean) |
| D07 | structured content present | `from_value(v)`, whatever the content, also for `v = Null` (DR2). | none | [`…CallToolResult.into_typed_of_structured_content_eq_some`](Specs/Model.lean) |
| D04 | vector (DR7) | `structured` of the object with the entries `"\n"`, `"a"`, `"b"` (ascending, as in every Rust map) has the one text block `{"\n":"v","a":[1,{"c":null}],"b":1}`, no whitespace, and the value as `structured_content`. | none | [`…CallToolResult.structured_nested_object`](Specs/Model.lean) |
| D05 | vector (DR7) | `structured_error` of a string of controls has the text `"\n\t\r\b\f\u0000\u001f\u000b"`. | none | [`…CallToolResult.structured_error_control_chars`](Specs/Model.lean) |
| D07 ∘ D04 | `structured(v).into_typed()` | `from_value(v)` (DR2). | (J) | [`…CallToolResult.into_typed_structured`](Specs/Model.lean) |
| D07 ∘ D05 | `structured_error(v).into_typed()` | `from_value(v)`: the error flag is ignored (DR3, bug H55). | (J) | [`…CallToolResult.into_typed_structured_error`](Specs/Model.lean) |
| D07 ∘ D02 | `success(c).into_typed()` | `from_str` of the first block's text if it is text, else `from_value(Null)` (DR1, bug H54; DR4, bug H56). | (S) for `c` | [`…CallToolResult.into_typed_success`](Specs/Model.lean) |
| D07 ∘ D01 | `CallToolResult::default().into_typed()` | `from_value(Null)`, so `Ok(None)` or `Ok(())` for a `T` that accepts `null` (DR4, bug H56). | none | [`…CallToolResult.into_typed_default`](Specs/Model.lean) |
| D07 ∘ D02 | vector (DR1, bug H54) | `success([image, text]).into_typed()` is `from_value(Null)`: the text is never read. | none | [`…CallToolResult.into_typed_success_image_first`](Specs/Model.lean) |
| D07 ∘ D02 | vector (DR1, bug H54) | `success([text t₁, text t₂]).into_typed()` is `from_str` of `t₁` only. | (S) for `t₁` | [`…CallToolResult.into_typed_success_two_texts`](Specs/Model.lean) |

**Request/notification parameter builders, top-level public API** —
[`Specs/Model.lean`](Specs/Model.lean), section "Request/notification parameter builders
(RP01–RP43)" (`crates/rmcp/src/model.rs`, upstream lines 1769–2830; of the 43 targets RP01–RP43, the
37 top-level ones with 14 failure companions, the 2 corollaries of RP24 and RP26 under "every key
fits" and 6 compositions: 59 theorems; the 5 intermediate targets RP06, RP10, RP33 `with_all_items`
(called by the `Default`s RP05, RP09, RP32), RP23 `SubscriptionsListenResultMeta::new` with its
failure companion and RP28 `SubscriptionsListenResult::new` (both called by RP29 `complete`), with
the five compositions that mention them (since decision MHD9a, 2026-12-05), and RP32
`Default for ListPromptsResult` (called by RT02 `list_prompts_result` of `handler/server/router.rs`;
since decision RTD7, 2026-12-13) are under "Internal guarantees"). RP23–RP25 and RP29 are about the
copy with translation patch 20
([`../trusted/patches/20-reqparams.patch`](../trusted/patches/20-reqparams.patch): hunk S1 moves the
`subscription_id.into_json_value()` of `new` and `set_subscription_id`, unchanged, into
`prim::request_id_to_value`, hunk S2 the `RequestId::deserialize(value).ok()` of the closure of
`subscription_id` into `prim::request_id_from_value`, both in the module `prim` of patch 15;
decision RPD1); RP26 and RP27 reach the helpers of patch 17 without a hunk of their own (linkage
`patch-17`, lead decision RPD4); the other 37 targets are about the **unmodified** source. Signed
off by the spec owner on 2026-12-04 (decision RPS1). No new definition: the statements use
`Defs.Meta` (`KeysFit`, `StringAtFits`, `Inserted`, `NumberOrStringEncodes`,
`NumberOrStringDecodes`, signed off with `meta.rs`) and `Defs.Skill` (`mapLookup`, `UsizeFits`). The
two `prim` wrappers are modelled by the `NumberOrString` codecs of patch 09; the server-info serde
outcomes stay opaque and unopened (decision YD1); the `F64` fields of `ProgressNotificationParam`
are only moved (decision XD3). **Premises**: **caller code** — the caller's `into()` returns the
string named (`_fail`: the failing conversion); **(U)** a string id is UTF-8 (`ExtModel.IsUtf8`;
every Rust `str`); **(Ū)** its negation: `fail undef` (Lean only); **(K)** the keys the lookup
borrows before the subscription-id or server-info key fit in `usize::MAX` bytes (as I16a; met by
every Rust map); **(K̄)** its negation: `maximumSizeExceeded` (Lean only); **(V)** a JSON string
stored under the subscription-id key fits in `usize::MAX` bytes (`Defs.Meta.StringAtFits`); **(V̄)**
its negation, under (K); **(KF)** every key fits (`Defs.Meta.KeysFit`, implies (K); sufficient, not
exact, on the round trips); **(RT)** `decodeImplementationOwned (encodeImplementation info) = some
info` for the specific `info` stored (review rule "Serde outcomes"). Not covered (decisions RPD2,
RPD3 and the section's "Not covered"): the six `RequestParamsMeta` impls, the custom `Deserialize`,
`Deref`, `DerefMut` and `JsonSchema` of `SubscriptionsListenResultMeta`, `deserialize_ttl_ms`,
`deserialize_cache_scope`, the derived `Default` of `PaginatedRequestParams` and
`GetPromptRequestParams`, the other derived, serde and `schemars` impls, `ListToolsResult` and
`ListSkillsResult` (MH10–MH13 and MH23–MH26 of the second half of `model.rs`, below), the `F64`
values, what the opaque serde outcomes return, drop glue, allocation failure and a stack overflow on
a deeply nested `Value`. RPR4, RPR8, RPR10 and RPR11 are bugs H58, H59, H60 and H61 (H61 without a
statement); RPR1–RPR3, RPR5–RPR7, RPR9 and RPR12 are recorded behaviours, not bugs (decision RPS2;
[`../docs/FINDINGS.md`](../docs/FINDINGS.md)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| RP01 | `PaginatedRequestParams::with_cursor` | `cursor := cursor` (`None` clears, RPR1). | none | [`Theorems.model.PaginatedRequestParams.with_cursor`](Specs/Model.lean) |
| RP02 | `ProgressNotificationParam::new` | `{token, progress, None, None, None}` (RPR2). | none | [`…ProgressNotificationParam.new`](Specs/Model.lean) |
| RP03 | `ProgressNotificationParam::with_total` | `total := Some(total)` (RPR2). | none | [`…ProgressNotificationParam.with_total`](Specs/Model.lean) |
| RP04 | `ProgressNotificationParam::with_message` | `message := Some(m.into())`. | caller code | [`…ProgressNotificationParam.with_message`](Specs/Model.lean), [`…ProgressNotificationParam.with_message_fail`](Specs/Model.lean) |
| RP05 | `Default for ListResourcesResult` | `{Some(COMPLETE), None, None, None, None, []}` (RPR3). | none | [`…ListResourcesResult.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| RP07 | `ListResourcesResult::with_ttl_ms` | `ttl_ms := Some(t)` (RPR5). | none | [`…ListResourcesResult.with_ttl_ms`](Specs/Model.lean) |
| RP08 | `ListResourcesResult::with_cache_scope` | `cache_scope := Some(s)` (RPR5). | none | [`…ListResourcesResult.with_cache_scope`](Specs/Model.lean) |
| RP09 | `Default for ListResourceTemplatesResult` | As RP05 (RPR3). | none | [`…ListResourceTemplatesResult.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| RP11 | `ListResourceTemplatesResult::with_ttl_ms` | As RP07. | none | [`…ListResourceTemplatesResult.with_ttl_ms`](Specs/Model.lean) |
| RP12 | `ListResourceTemplatesResult::with_cache_scope` | As RP08. | none | [`…ListResourceTemplatesResult.with_cache_scope`](Specs/Model.lean) |
| RP13 | `ReadResourceRequestParams::new` | `{None, uri.into(), None, None}` (RPR6). | caller code | [`…ReadResourceRequestParams.new`](Specs/Model.lean), [`…ReadResourceRequestParams.new_fail`](Specs/Model.lean) |
| RP14 | `ReadResourceRequestParams::with_meta` | `meta := Some(meta)` (RPR5). | none | [`…ReadResourceRequestParams.with_meta`](Specs/Model.lean) |
| RP15 | `ReadResourceRequestParams::with_input_responses` | `input_responses := Some(r)` (RPR5). | none | [`…ReadResourceRequestParams.with_input_responses`](Specs/Model.lean) |
| RP16 | `ReadResourceRequestParams::with_request_state` | `request_state := Some(s.into())` (RPR5). | caller code | [`…ReadResourceRequestParams.with_request_state`](Specs/Model.lean), [`…ReadResourceRequestParams.with_request_state_fail`](Specs/Model.lean) |
| RP17 | `ReadResourceResult::new` | `{Some(COMPLETE), None, None, contents, None}` (RPR4, bug H58). | none | [`…ReadResourceResult.new`](Specs/Model.lean) |
| RP18 | `ReadResourceResult::with_ttl_ms` | `ttl_ms := Some(t)` (RPR5). | none | [`…ReadResourceResult.with_ttl_ms`](Specs/Model.lean) |
| RP19 | `ReadResourceResult::with_cache_scope` | `cache_scope := Some(s)` (RPR5). | none | [`…ReadResourceResult.with_cache_scope`](Specs/Model.lean) |
| RP20 | `SubscribeRequestParams::new` | `{None, uri.into()}` (RPR6). | caller code | [`…SubscribeRequestParams.new`](Specs/Model.lean), [`…SubscribeRequestParams.new_fail`](Specs/Model.lean) |
| RP21 | `UnsubscribeRequestParams::new` | `{None, uri.into()}` (RPR6). | caller code | [`…UnsubscribeRequestParams.new`](Specs/Model.lean), [`…UnsubscribeRequestParams.new_fail`](Specs/Model.lean) |
| RP22 | `ResourceUpdatedNotificationParam::new` | `{uri.into(), None}` (RPR6). | caller code | [`…ResourceUpdatedNotificationParam.new`](Specs/Model.lean), [`…ResourceUpdatedNotificationParam.new_fail`](Specs/Model.lean) |
| RP24 | `SubscriptionsListenResultMeta::subscription_id` (patch 20) | `None` if the key is absent, else the `NumberOrString` decoding of its value (RPR8, bug H59). | (K), (V); `_fail_key`: (K̄); `_fail_value`: (K), (V̄) | [`…SubscriptionsListenResultMeta.subscription_id`](Specs/Model.lean), [`…SubscriptionsListenResultMeta.subscription_id_fail_key`](Specs/Model.lean), [`…SubscriptionsListenResultMeta.subscription_id_fail_value`](Specs/Model.lean) |
| RP25 | `SubscriptionsListenResultMeta::set_subscription_id` (patch 20) | The key set to the id's JSON value (`Inserted`, RPR7). | (U); `_fail`: (Ū) | [`…SubscriptionsListenResultMeta.set_subscription_id`](Specs/Model.lean), [`…SubscriptionsListenResultMeta.set_subscription_id_fail`](Specs/Model.lean) |
| RP26 | `SubscriptionsListenResultMeta::server_info` (patch 17) | As I16a on the map: `None` without the key, else `decodeImplementationOwned` of the stored value, unopened (RPR9). | (K); `_fail`: (K̄) | [`…SubscriptionsListenResultMeta.server_info`](Specs/Model.lean), [`…SubscriptionsListenResultMeta.server_info_fail`](Specs/Model.lean) |
| RP27 | `SubscriptionsListenResultMeta::set_server_info` (patch 17) | As I17a on the map: the server-info key set to `encodeImplementation info` (`Inserted`), every other key unchanged. | none | [`…SubscriptionsListenResultMeta.set_server_info`](Specs/Model.lean) |
| RP29 | `SubscriptionsListenResult::complete` (patch 20) | `COMPLETE`, meta as RP23 (RPR10, bug H60). | (U); `_fail`: (Ū) | [`…SubscriptionsListenResult.complete`](Specs/Model.lean), [`…SubscriptionsListenResult.complete_fail`](Specs/Model.lean) |
| RP30 | `SubscriptionsAcknowledgedNotificationParams::new` | `{None, notifications}`. | none | [`…SubscriptionsAcknowledgedNotificationParams.new`](Specs/Model.lean) |
| RP31 | `SubscriptionsAcknowledgedNotificationParams::with_meta` | `meta := Some(meta)` (RPR5). | none | [`…SubscriptionsAcknowledgedNotificationParams.with_meta`](Specs/Model.lean) |
| RP34 | `ListPromptsResult::with_ttl_ms` | As RP07. | none | [`…ListPromptsResult.with_ttl_ms`](Specs/Model.lean) |
| RP35 | `ListPromptsResult::with_cache_scope` | As RP08. | none | [`…ListPromptsResult.with_cache_scope`](Specs/Model.lean) |
| RP36 | `GetPromptRequestParams::new` | `{None, name.into(), None, None, None}` (RPR6). | caller code | [`…GetPromptRequestParams.new`](Specs/Model.lean), [`…GetPromptRequestParams.new_fail`](Specs/Model.lean) |
| RP37 | `GetPromptRequestParams::with_arguments` | `arguments := Some(a)` (RPR5). | none | [`…GetPromptRequestParams.with_arguments`](Specs/Model.lean) |
| RP38 | `GetPromptRequestParams::with_meta` | `meta := Some(meta)` (RPR5). | none | [`…GetPromptRequestParams.with_meta`](Specs/Model.lean) |
| RP39 | `GetPromptRequestParams::with_input_responses` | `input_responses := Some(r)` (RPR5). | none | [`…GetPromptRequestParams.with_input_responses`](Specs/Model.lean) |
| RP40 | `GetPromptRequestParams::with_request_state` | `request_state := Some(s.into())` (RPR5). | caller code | [`…GetPromptRequestParams.with_request_state`](Specs/Model.lean), [`…GetPromptRequestParams.with_request_state_fail`](Specs/Model.lean) |
| RP41 | `SetLevelRequestParams::new` | `{None, level}` (RPR12). | none | [`…SetLevelRequestParams.new`](Specs/Model.lean) |
| RP42 | `LoggingMessageNotificationParam::new` | `{level, None, data, None}` (RPR12). | none | [`…LoggingMessageNotificationParam.new`](Specs/Model.lean) |
| RP43 | `LoggingMessageNotificationParam::with_logger` | `logger := Some(l.into())` (RPR12). | caller code | [`…LoggingMessageNotificationParam.with_logger`](Specs/Model.lean), [`…LoggingMessageNotificationParam.with_logger_fail`](Specs/Model.lean) |
| RP24 | all keys fit | As RP24. | (KF), (V) | [`…SubscriptionsListenResultMeta.subscription_id_of_keys_fit`](Specs/Model.lean) |
| RP26 | all keys fit | As RP26. | (KF) | [`…SubscriptionsListenResultMeta.server_info_of_keys_fit`](Specs/Model.lean) |
| RP24 ∘ RP25 | `set_subscription_id(id)`, then `subscription_id()` | `Some(id)`. | (KF), (U) | [`…SubscriptionsListenResultMeta.subscription_id_set_subscription_id`](Specs/Model.lean) |
| RP24 ∘ RP29 | `complete(id).meta.subscription_id()` | `Some(id)`. | (U) | [`…SubscriptionsListenResult.subscription_id_meta_complete`](Specs/Model.lean) |
| RP26 ∘ RP27 | `set_server_info(info)`, then `server_info()` | `decodeImplementationOwned (encodeImplementation info)`, unopened (RPR9). | (KF) | [`…SubscriptionsListenResultMeta.server_info_set_server_info`](Specs/Model.lean) |
| RP26 ∘ RP27 | the same, for an `info` that round-trips | `Some(info)` (RPR9). | (KF), (RT) | [`…SubscriptionsListenResultMeta.server_info_set_server_info_of_decode_encode`](Specs/Model.lean) |
| RP24 ∘ RP27 | `set_server_info(info)`, then `subscription_id()` | `= subscription_id()` of the original, as computations. | none | [`…SubscriptionsListenResultMeta.subscription_id_set_server_info`](Specs/Model.lean) |
| RP26 ∘ RP25 | `set_subscription_id(id)`, then `server_info()` | `= server_info()` of the original, as computations. | (U) | [`…SubscriptionsListenResultMeta.server_info_set_subscription_id`](Specs/Model.lean) |

**Second half of `model.rs`, top-level public API** — [`Specs/Model.lean`](Specs/Model.lean),
section "Second half of `model.rs` (MH01–MH39)" (`crates/rmcp/src/model.rs`, upstream lines
3833–5164; of the 39 targets MH01–MH39, the 33 top-level ones with 10 failure companions, 8
corollaries and 19 compositions: 70 theorems; the intermediate MH11
`ListToolsResult::with_all_items`, MH15 `GetPromptResult::new`, MH20
`TaskStatusNotificationParams::new` and MH24 `ListSkillsResult::with_all_items` (called by the
`Default`s MH10, MH14, MH23 and by MH22 `From<DetailedTask>`), the conversion MH06 on the private
`ElicitRequestParamsWire` with its corollary, and the four identities that mention them, and MH10
`Default for ListToolsResult` (called by RT01 `list_tools_result` of `handler/server/router.rs`)
with the composition MH37 ∘ MH10 that names it (since decision RTD7, 2026-12-13), are under
"Internal guarantees"). MH36 is about the copy with translation patch 21
([`../trusted/patches/21-modelrest.patch`](../trusted/patches/21-modelrest.patch): hunk T1 replaces
`result_type.take_if(|result_type| result_type.is_complete())` by `if
result_type.as_ref().is_some_and(|result_type| result_type.is_complete()) { result_type.take(); }`;
decision MHD1), MH33 `ClientResult::empty` about the copy with patch 18 (no hunk of its own: its
enum carries `CreateMessageResult`, whose field hunk R1 of patch 18 renames; lead decision MHD5);
the other 37 targets are about the **unmodified** source. Signed off by the spec owner on 2026-12-05
(decision MHS1). Definitions: [`Defs/ModelRest.lean`](Defs/ModelRest.lean) (`clientRequestMethod`,
`initializeMethod`, `stripComplete`, `resultTypeField`, `legacyStripped`, `isCacheable`,
`cacheHints`, `fillCacheHints`, `hintsFilled`; signed off with the statements), with
`Defs.utf8Bytes`, `Defs.Skill.UsizeFits`, `Defs.Task.resultTypeBytes` and
`Defs.Task.resultTypeComplete`. The type `Extensions` of the request and notification envelopes is
abstract over an opaque carrier (decision MHD2); the statements never inspect it and compare whole
envelopes. `Option::get_or_insert` (MH37) has an exact model (decision MHD3). **Premises**: **caller
code** — the caller's `into()` returns the string named (`_fail`: the failing conversion); **(M)**
if `self` is a custom request, its method has at most `usize::MAX` UTF-8 bytes
(`Defs.Skill.UsizeFits`; every Rust `String`); **(M̄)** its negation: `maximumSizeExceeded` (Lean
only). Not covered (decisions MHD3, MHD4, MHD6 and the section's "Not covered"): the
`Deref`/`DerefMut` of `TaskStatusNotificationParams`, the six `RequestParamsMeta` impls, the
`ts_union!` `From` impls, the `const_string!` marker types with their impls, the
`ConstString::as_str` default and the `VALUE` constants, the serde, `schemars` and derived impls (so
the untagged deserialization of the envelopes), which `&str` MH32 returns (only its bytes), the call
sites of MH36 and MH37 in the server handler, drop glue and allocation failure. MHR7, MHR1 and MHR8
are bugs H62, H63 and H64, and MHR4 is part of bug H58; MHR2, MHR3, MHR5, MHR6, MHR9–MHR12, MHR14
and MHR15 are recorded behaviours, not bugs (decision MHS2;
[`../docs/FINDINGS.md`](../docs/FINDINGS.md)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| MH01 | `Root::new` | `{uri.into(), None, None}` (MHR9). | caller code | [`Theorems.model.Root.new`](Specs/Model.lean), [`…Root.new_fail`](Specs/Model.lean) |
| MH02 | `Root::with_name` | `name := Some(name.into())` (MHR10). | caller code | [`…Root.with_name`](Specs/Model.lean), [`…Root.with_name_fail`](Specs/Model.lean) |
| MH03 | `Root::with_meta` | `meta := Some(meta)` (MHR10). | none | [`…Root.with_meta`](Specs/Model.lean) |
| MH04 | `ListRootsResult::new` | `{roots, None}`. | none | [`…ListRootsResult.new`](Specs/Model.lean) |
| MH05 | `ListRootsResult::with_meta` | `meta := Some(meta)` (MHR10). | none | [`…ListRootsResult.with_meta`](Specs/Model.lean) |
| MH07 | `ElicitResult::new` | `{action, None, None}`. | none | [`…ElicitResult.new`](Specs/Model.lean) |
| MH08 | `ElicitResult::with_content` | `content := Some(content)`, whatever the action (MHR7, bug H62). | none | [`…ElicitResult.with_content`](Specs/Model.lean) |
| MH09 | `ElicitResult::with_meta` | `meta := Some(meta)` (MHR10). | none | [`…ElicitResult.with_meta`](Specs/Model.lean) |
| MH12 | `ListToolsResult::with_ttl_ms` | `ttl_ms := Some(t)` (MHR10). | none | [`…ListToolsResult.with_ttl_ms`](Specs/Model.lean) |
| MH13 | `ListToolsResult::with_cache_scope` | `cache_scope := Some(s)` (MHR10). | none | [`…ListToolsResult.with_cache_scope`](Specs/Model.lean) |
| MH14 | `Default for GetPromptResult` | `{Some(COMPLETE), None, [], None}` (MHR11). | none | [`…GetPromptResult.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| MH16 | `GetPromptResult::with_description` | `description := Some(d.into())` (MHR10). | caller code | [`…GetPromptResult.with_description`](Specs/Model.lean), [`…GetPromptResult.with_description_fail`](Specs/Model.lean) |
| MH17 | `GetTaskParams::new` | `{None, task_id.into()}` (MHR9). | caller code | [`…GetTaskParams.new`](Specs/Model.lean), [`…GetTaskParams.new_fail`](Specs/Model.lean) |
| MH18 | `UpdateTaskParams::new` | `{None, task_id.into(), input_responses}`, the keys not checked (MHR8, bug H64, MHR9). | caller code | [`…UpdateTaskParams.new`](Specs/Model.lean), [`…UpdateTaskParams.new_fail`](Specs/Model.lean) |
| MH19 | `CancelTaskParams::new` | `{None, task_id.into()}` (MHR9). | caller code | [`…CancelTaskParams.new`](Specs/Model.lean), [`…CancelTaskParams.new_fail`](Specs/Model.lean) |
| MH21 | `TaskStatusNotificationParams::with_meta` | `meta := Some(meta)` (MHR10). | none | [`…TaskStatusNotificationParams.with_meta`](Specs/Model.lean) |
| MH22 | `From<DetailedTask> for TaskStatusNotificationParams` | `{None, task}`. | none | [`…TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask.from`](Specs/Model.lean) |
| MH23 | `Default for ListSkillsResult` | As MH10 (MHR4, bug H58, MHR11). | none | [`…ListSkillsResult.Insts.CoreDefaultDefault.default`](Specs/Model.lean) |
| MH25 | `ListSkillsResult::with_ttl_ms` | As MH12. | none | [`…ListSkillsResult.with_ttl_ms`](Specs/Model.lean) |
| MH26 | `ListSkillsResult::with_cache_scope` | As MH13. | none | [`…ListSkillsResult.with_cache_scope`](Specs/Model.lean) |
| MH27 | `GetSkillRequestParams::new` | `{None, uri.into()}` (MHR9). | caller code | [`…GetSkillRequestParams.new`](Specs/Model.lean), [`…GetSkillRequestParams.new_fail`](Specs/Model.lean) |
| MH28 | `GetSkillRequestParams::with_meta` | `meta := Some(meta)` (MHR10). | none | [`…GetSkillRequestParams.with_meta`](Specs/Model.lean) |
| MH29 | `ReadResourceDirectoryRequestParams::new` | `{None, None, uri.into()}` (MHR9). | caller code | [`…ReadResourceDirectoryRequestParams.new`](Specs/Model.lean), [`…ReadResourceDirectoryRequestParams.new_fail`](Specs/Model.lean) |
| MH30 | `ReadResourceDirectoryRequestParams::with_cursor` | `cursor := Some(c.into())`, the bare value (MHR10). | caller code | [`…ReadResourceDirectoryRequestParams.with_cursor`](Specs/Model.lean), [`…ReadResourceDirectoryRequestParams.with_cursor_fail`](Specs/Model.lean) |
| MH31 | `ReadResourceDirectoryRequestParams::with_meta` | `meta := Some(meta)` (MHR10). | none | [`…ReadResourceDirectoryRequestParams.with_meta`](Specs/Model.lean) |
| MH32 | `ClientRequest::method` | The bytes of `clientRequestMethod self`: the literal of a typed variant, the stored string of a custom one (MHR1, bug H63). | (M); `_fail`: (M̄) | [`…ClientRequest.method`](Specs/Model.lean), [`…ClientRequest.method_fail`](Specs/Model.lean) |
| MH33 | `ClientResult::empty` (patch 18) | `EmptyResult({})`, the argument ignored (MHR12). | none | [`…ClientResult.empty`](Specs/Model.lean) |
| MH34 | `ServerResult::empty` | `EmptyResult({})` (MHR12). | none | [`…ServerResult.empty`](Specs/Model.lean) |
| MH35 | `ServerResult::task_ack` | `TaskAckResult({COMPLETE, None})` (MHR12). | none | [`…ServerResult.task_ack`](Specs/Model.lean) |
| MH36 | `ServerResult::strip_result_type_for_legacy_peer` (patch 21) | `legacyStripped self`: the discriminator removed exactly when it is `"complete"` on one of ten variants (MHR2, MHR14). | none | [`…ServerResult.strip_result_type_for_legacy_peer`](Specs/Model.lean) |
| MH37 | `ServerResult::fill_missing_cache_hints` | `hintsFilled self`: on the seven cacheable variants with no or a `"complete"` discriminator, a missing `ttl_ms` becomes `Some(0)`, a missing `cache_scope` `Some(Private)` (MHR3, MHR15). | none | [`…ServerResult.fill_missing_cache_hints`](Specs/Model.lean) |
| MH38 | `TryInto<CancelledNotification> for ServerNotification` | `Ok(t)` for `CancelledNotification(t)`, else `Err(self)` (MHR5). | none | [`…ServerNotification.Insts.CoreConvertTryInto…ServerNotification.try_into`](Specs/Model.lean) |
| MH39 | `TryInto<CancelledNotification> for ClientNotification` | As MH38 (MHR5). | none | [`…ClientNotification.Insts.CoreConvertTryInto…ClientNotification.try_into`](Specs/Model.lean) |
| MH32 | custom request | The stored string, verbatim, standard names and `""` included (MHR1, bug H63). | (M) | [`…ClientRequest.method_customRequest`](Specs/Model.lean) |
| MH36 | the discriminator | `resultTypeField` of the result mapped by `stripComplete`. | none | [`…ServerResult.strip_result_type_for_legacy_peer_resultTypeField`](Specs/Model.lean) |
| MH36 | the other variants | Unchanged when `resultTypeField` is `None` (MHR2). | none | [`…ServerResult.strip_result_type_for_legacy_peer_eq_self_of_resultTypeField_eq_none`](Specs/Model.lean) |
| MH37 | the hints | `cacheHints` of the result mapped by `fillCacheHints`. | none | [`…ServerResult.fill_missing_cache_hints_cacheHints`](Specs/Model.lean) |
| MH37 | the other variants | Unchanged when `cacheHints` is `None`. | none | [`…ServerResult.fill_missing_cache_hints_eq_self_of_cacheHints_eq_none`](Specs/Model.lean) |
| MH37 | hints set | Unchanged when both hints are set, `Public` included (MHR3). | none | [`…ServerResult.fill_missing_cache_hints_eq_self_of_hints_set`](Specs/Model.lean) |
| MH38 | custom notification | `Err(self)`, whatever its method (MHR5). | none | [`…ServerNotification.Insts.CoreConvertTryInto…ServerNotification.try_into_customNotification`](Specs/Model.lean) |
| MH39 | custom notification | `Err(self)`, whatever its method (MHR5). | none | [`…ClientNotification.Insts.CoreConvertTryInto…ClientNotification.try_into_customNotification`](Specs/Model.lean) |
| MH02 ∘ MH02 | `with_name(a).with_name(b)` | `name := Some(b.into())`. | caller code | [`…Root.with_name_with_name`](Specs/Model.lean) |
| MH03 ∘ MH03 | `with_meta(a).with_meta(b)` | `meta := Some(b)`. | none | [`…Root.with_meta_with_meta`](Specs/Model.lean) |
| MH05 ∘ MH05 | `with_meta(a).with_meta(b)` | `meta := Some(b)`. | none | [`…ListRootsResult.with_meta_with_meta`](Specs/Model.lean) |
| MH08 ∘ MH08 | `with_content(a).with_content(b)` | `content := Some(b)`. | none | [`…ElicitResult.with_content_with_content`](Specs/Model.lean) |
| MH09 ∘ MH09 | `with_meta(a).with_meta(b)` | `meta := Some(b)`. | none | [`…ElicitResult.with_meta_with_meta`](Specs/Model.lean) |
| MH12 ∘ MH12 | `with_ttl_ms(a).with_ttl_ms(b)` | `ttl_ms := Some(b)`. | none | [`…ListToolsResult.with_ttl_ms_with_ttl_ms`](Specs/Model.lean) |
| MH13 ∘ MH13 | `with_cache_scope(a).with_cache_scope(b)` | `cache_scope := Some(b)`. | none | [`…ListToolsResult.with_cache_scope_with_cache_scope`](Specs/Model.lean) |
| MH16 ∘ MH16 | `with_description(a).with_description(b)` | `description := Some(b.into())`. | caller code | [`…GetPromptResult.with_description_with_description`](Specs/Model.lean) |
| MH21 ∘ MH21 | `with_meta(a).with_meta(b)` | `meta := Some(b)`. | none | [`…TaskStatusNotificationParams.with_meta_with_meta`](Specs/Model.lean) |
| MH25 ∘ MH25 | `with_ttl_ms(a).with_ttl_ms(b)` | `ttl_ms := Some(b)`. | none | [`…ListSkillsResult.with_ttl_ms_with_ttl_ms`](Specs/Model.lean) |
| MH26 ∘ MH26 | `with_cache_scope(a).with_cache_scope(b)` | `cache_scope := Some(b)`. | none | [`…ListSkillsResult.with_cache_scope_with_cache_scope`](Specs/Model.lean) |
| MH28 ∘ MH28 | `with_meta(a).with_meta(b)` | `meta := Some(b)`. | none | [`…GetSkillRequestParams.with_meta_with_meta`](Specs/Model.lean) |
| MH30 ∘ MH30 | `with_cursor(a).with_cursor(b)` | `cursor := Some(b.into())`. | caller code | [`…ReadResourceDirectoryRequestParams.with_cursor_with_cursor`](Specs/Model.lean) |
| MH31 ∘ MH31 | `with_meta(a).with_meta(b)` | `meta := Some(b)`. | none | [`…ReadResourceDirectoryRequestParams.with_meta_with_meta`](Specs/Model.lean) |
| MH36 ∘ MH36 | strip twice | `= legacyStripped self` (MHR14). | none | [`…ServerResult.strip_result_type_for_legacy_peer_idem`](Specs/Model.lean) |
| MH37 ∘ MH37 | fill twice | `= hintsFilled self` (MHR15). | none | [`…ServerResult.fill_missing_cache_hints_idem`](Specs/Model.lean) |
| MH36 ∘ MH35 | `task_ack(())`, then strip | `TaskAckResult({COMPLETE, None})`, kept (MHR2). | none | [`…ServerResult.strip_result_type_for_legacy_peer_task_ack`](Specs/Model.lean) |
| MH36 ∘ D02 | `CallToolResult(success(c))`, then strip (doc example) | `result_type: None`, the rest as D02. | none | [`…ServerResult.strip_result_type_for_legacy_peer_callToolResult_success`](Specs/Model.lean) |
| MH37 ∘ RP05 | `ListResourcesResult(default())`, then fill (doc example) | `ttl_ms: Some(0)`, `cache_scope: Some(Private)`, the rest as RP05. | none | [`…ServerResult.fill_missing_cache_hints_listResourcesResult_default`](Specs/Model.lean) |

**`Annotations` builders, top-level public API** —
[`Specs/Model/Annotated.lean`](Specs/Model/Annotated.lean) (`crates/rmcp/src/model/annotated.rs`,
upstream lines 13 and 48–67; of the five targets AN01–AN05, the four top-level ones AN01, AN02, AN04
and AN05 with the corollary `with_audience_vec_new` and the four compositions that name only them: 9
theorems; the intermediate AN03 `Annotations::with_timestamp`, called by AN04 (upstream line 66),
and the two compositions that name it are under "Internal guarantees"). All five are about the
**unmodified** source (no translation patch). Signed off by the spec owner on 2026-12-06 (decision
ANS1). Definitions: [`Defs/Annotated.lean`](Defs/Annotated.lean) (`utcNow`, the value of the
`Utc::now` model; signed off with the statements), with the opaque `ExtModel.rfc3339` of the trusted
base, of which no statement states a law (AND7). The ten lemmas about the chrono models that AN03
and AN04 reach are proved in
[`../proofs/Proofs/External/Chrono.lean`](../proofs/Proofs/External/Chrono.lean) and not restated
(AND7b, ANSD2). `F32` is abstract (float rule, XD3): AN02 says which field is set to which value,
nothing about the float. No restated statement has a premise, and no target fails in the model, so
there is no failure companion. **Clock** (the clock rule extended by AND7–AND7c,
[`../docs/TRUSTED_BASE.md`, "Review rules"](../docs/TRUSTED_BASE.md#review-rules)): only AN04 and
the unrestated step lemma `chrono.offset.utc.Utc.now_spec` mention `with_timestamp_now`, `Utc::now`
or `Defs.Annotated.utcNow` (which names only `nowMs` and `nowSubmilliNanos`); AN04 holds for the
model's one clock reading and says nothing about two calls (in Rust each call reads the clock anew).
Inherited exception, **not a premise**: **(K)** in this section is exception (K) of the
request-state table above together with the stated exception "Clock" of
[`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md): the system clock is before 1970 or outside
chrono's range, where `Utc::now` panics (chrono `offset/utc.rs` lines 96–98), while its model always
returns, so AN04 promises a result where Rust panics. Not covered (decisions AND1, AND2 and the
file's "Not covered"): `Annotations::for_resource`, `model/extension.rs`, the serde, `schemars` and
derived impls other than `Default` (so the wire forms), the `lastModified` text itself, any relation
between two clock readings, the wasm branch (`target_family = "wasm"`) of `Utc::now`, drop glue and
allocation failure.
ANR1 and ANR4 are bugs H65 and H66; ANR2, ANR3, ANR5, ANR6 and ANR7 are recorded behaviours, not
bugs (decision ANS2; [`../docs/FINDINGS.md`](../docs/FINDINGS.md)); the `for_resource` comparison,
the bound and the receive side of H65, the text of H66, the `:60` text of ANR4 (not part of H66),
ANR2, part of ANR3 (its serialization), the `Deserialize` part of ANR5, the wall clock and panic of
ANR6 and the routes of ANR7 other than `Default` rest on Rust evidence only (the file's "Recorded
behaviours").

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| AN05 | `Default for Annotations` | `{None, None, None}` (ANR7). | none | [`Theorems.annotated.Annotations.Insts.CoreDefaultDefault.default`](Specs/Model/Annotated.lean) |
| AN01 | `Annotations::with_audience` | `audience := Some(audience)`, every other field unchanged; any vector, duplicates kept (ANR3, ANR7). | none | [`…Annotations.with_audience`](Specs/Model/Annotated.lean) |
| AN02 | `Annotations::with_priority` | `priority := Some(priority)`, every other field unchanged; any `f32`, unchecked: NaN, `±inf`, values outside `0.0..=1.0` (ANR1, bug H65; ANR2, ANR7). | none | [`…Annotations.with_priority`](Specs/Model/Annotated.lean) |
| AN04 | `Annotations::with_timestamp_now` | `last_modified := Some(rfc3339 utcNow.dtUtc 0)`, every other field unchanged: the value of `with_timestamp` at the `Utc::now` model value (one reading; ANR6). | inherited exception (K) | [`…Annotations.with_timestamp_now`](Specs/Model/Annotated.lean) |
| AN01 | `with_audience(vec![])` | `audience: Some([])`, not `None` (ANR3). | none | [`…Annotations.with_audience_vec_new`](Specs/Model/Annotated.lean) |
| AN01 ∘ AN01 | `with_audience(a).with_audience(b)` | `audience := Some(b)`. | none | [`…Annotations.with_audience_with_audience`](Specs/Model/Annotated.lean) |
| AN02 ∘ AN02 | `with_priority(a).with_priority(b)` | `priority := Some(b)`. | none | [`…Annotations.with_priority_with_priority`](Specs/Model/Annotated.lean) |
| AN05 then AN01 | `Annotations::default().with_audience(a)` | `{Some(a), None, None}`, `Some([])` for the empty vector (ANR3). | none | [`…Annotations.with_audience_default`](Specs/Model/Annotated.lean) |
| AN05 then AN02 | `Annotations::default().with_priority(p)` | `{None, Some(p), None}`, unchecked (ANR1, bug H65). | none | [`…Annotations.with_priority_default`](Specs/Model/Annotated.lean) |

**Synchronous `handler/server` code, top-level public API** —
[`Specs/Handler/Server/Tool.lean`](Specs/Handler/Server/Tool.lean) (HS06–HS10),
[`Specs/Handler/Server/Prompt.lean`](Specs/Handler/Server/Prompt.lean) (HS11–HS14), one file per
Rust file (`crates/rmcp/src/handler/server/tool.rs` lines 101–146, `handler/server/prompt.rs` lines
97–119); of the 19 targets HS01–HS15, HS04a–HS04d, the nine top-level ones HS06–HS14 with the
`Ok`-branch equation and the caller-code `_fail` companion of HS10 and the `Ok`-branch equation of
HS14: 12 theorems; the intermediate HS01 and HS05, the private, crate-internal and patch-only
HS02–HS04, HS04a–HS04d, HS15 and their companions and corollaries are under "Internal guarantees".
HS01 `validate_and_warn_tool_name` was top-level until 2026-12-14; since decision TRRD11 it is
intermediate (TRR03 `ToolRouter::add_route` calls it) and its restatement, statement and docstring
unchanged, has moved from `Specs/Handler/Server/ToolNameValidation.lean` (removed) to
[`Internal/Handler/Server/ToolNameValidation.lean`](../proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean)
(top-level 13 → 12). HS06–HS14 are about the **unmodified** source (`ORIGINAL`). Signed off by the
spec owner on 2026-12-08 together with the internal statements (decision HSS1). **Premises**:
**caller code** (HS10, HS14) — the component conversion (the trait instance of `T`, `E`) returns the
value named; HS10's `into_call_tool_result_ok` and HS14's `into_get_prompt_result_ok`: for `Ok(v)`
the call equals the conversion of `v`, whatever its outcome (no premise); HS10's
`into_call_tool_result_fail`: for `Err(e)` whose conversion does not return (fails or diverges),
that outcome, unchanged. Theorem namespaces: `Theorems.tool_name_validation.…` for
`handler/server/tool_name_validation.rs`, `Theorems.tool.…` for `handler/server/tool.rs` (HS06–HS10)
and `handler/server/router/tool.rs` (HS15), `Theorems.prompt.…` for `handler/server/prompt.rs`,
`Theorems.server.…` for `service/server.rs`, `Theorems.model.…` for `model.rs` (HS05); an impl on a
foreign type (`Result`, `Vec`) keeps the full generated path (precedent B29). `Theorems.tool.…` is
shared with `model/tool.rs` and `Theorems.prompt.…` with `model/prompt.rs`, without name clashes.
Not covered (decision HSD1): `Router` (registration and routing; only the three expressions patch 24
moves into the helpers RT01–RT03 are stated, about the patched copy, RTD1), of `PromptRouter` the
prompt lookup and call (`get_prompt`) and the route constructors (its registration API is stated
since 2026-12-16, PRR01–PRR12, seven of them about the copy with translation patch 26, decision
PRRD1, below), of `ToolRouter` the routing (`call`) and the builders (its registration and
visibility API is stated since 2026-12-14, TRR01–TRR17 and TRR07a, about the copy with translation
patch 25, decision TRRD1, below), the request contexts, the schema caches, the generic
`IntoCallToolResult` for `T: IntoContents`, the callers of `negotiate_protocol_version` and
`into_tool_argument_error`, the logging side effects and the texts of the opaque invalid-characters
warning and unsupported-protocol-version data. HSR1–HSR4 and HSR6–HSR11 are bugs H67–H70 and H71–H76
of low severity, HSR5 is bug H50 (decision HSS5; [`../docs/FINDINGS.md`](../docs/FINDINGS.md)); H74
and H75 have no statement, H71 is stated only through the opaque data and rests on Rust evidence,
and H70 is stated by HS01 for validity only and, since decision TRRD16, about the copy with
translation patch 25, by TRR03 `add_route` and TRR04 `merge` for the registration (any name is
stored; a later route replaces the route of an equal key).

Consequence for earlier areas (decision HSS2, 2026-12-08, "move all"; precedents MHD8, MHD9, MHD9a):
HS04, HS04a and HS04d call I03 `ProtocolVersion::has_initialize`; HS06, HS10 and HS15 call V01; HS07
calls V02; HS11 and HS13 call V05; HS12 calls V06; HS15 calls D03 `CallToolResult::error`. Their 14
statements (I03 with its failure companion and two compositions, D03 and D07 ∘ D03, V01, V02, V05,
V06 and the four `ServerResult` compositions that mention them) moved unchanged from `Specs/` to
`Internal/` (top-level 731 → 717, intermediate 169 → 183, before the HS statements were added). HS13
calls MH15 `GetPromptResult::new`, HS15 calls B17 `ContentBlock::text`, and HS04d calls I02
`ProtocolVersion::as_str` (directly, and through I03), all already internal.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| HS06 | `IntoCallToolResult for CallToolResult` | `Ok(Complete(self))`, `is_error` unchanged. | none | [`Theorems.tool.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`](Specs/Handler/Server/Tool.lean) |
| HS07 | `IntoCallToolResult for InputRequiredResult` | `Ok(InputRequired(self))`. | none | [`…InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`](Specs/Handler/Server/Tool.lean) |
| HS08 | `IntoCallToolResult for CallToolResponse` | `Ok(self)`. | none | [`…CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`](Specs/Handler/Server/Tool.lean) |
| HS09 | `IntoCallToolResult for ErrorData` | `Err(self)`. | none | [`…ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`](Specs/Handler/Server/Tool.lean) |
| HS10 | `IntoCallToolResult for Result<T, E>` | `Ok(v)`: `v`'s conversion unchanged; `Err(e)`: `e`'s conversion with `Complete(c)` ↦ `Complete(c with is_error = Some(true))`, `InputRequired`/`Task` ↦ `Err(internal_error(..))` (payload dropped), `Err` unchanged (HSR8, bug H73). | caller code | [`Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`](Specs/Handler/Server/Tool.lean) |
| HS10 | the `Ok` branch | `into_call_tool_result(Ok(v))` equals the conversion of `v`, whatever its outcome. | none | [`…into_call_tool_result_ok`](Specs/Handler/Server/Tool.lean) |
| HS10 | `…` (`_fail`) | `Err(e)` whose conversion does not return: that outcome. | caller code | [`…into_call_tool_result_fail`](Specs/Handler/Server/Tool.lean) |
| HS11 | `IntoGetPromptResult for GetPromptResult` | `Ok(Complete(self))`. | none | [`Theorems.prompt.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`](Specs/Handler/Server/Prompt.lean) |
| HS12 | `IntoGetPromptResult for InputRequiredResult` | `Ok(InputRequired(self))`. | none | [`…InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`](Specs/Handler/Server/Prompt.lean) |
| HS13 | `IntoGetPromptResult for Vec<PromptMessage>` | `Ok(Complete({COMPLETE, no description, self, no meta}))`. | none | [`Theorems.prompt.alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`](Specs/Handler/Server/Prompt.lean) |
| HS14 | `IntoGetPromptResult for Result<T, ErrorData>` | `Ok(v)`: `v`'s conversion; `Err(e)`: `Err(e)`. | caller code | [`Theorems.prompt.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`](Specs/Handler/Server/Prompt.lean) |
| HS14 | the `Ok` branch | `into_get_prompt_result(Ok(v))` equals the conversion of `v`, whatever its outcome. | none | [`…into_get_prompt_result_ok`](Specs/Handler/Server/Prompt.lean) |

**`ToolRouter` registration and visibility, top-level public API** —
[`Specs/Handler/Server/Router/Tool.lean`](Specs/Handler/Server/Router/Tool.lean)
(`crates/rmcp/src/handler/server/router/tool.rs`, the copy with translation patches 01–25; upstream
lines: TRR17 211–213, TRR01 389–391, TRR05 456–458, TRR06 462–464, TRR07 472–479, TRR08 483–489,
TRR09 494–496, TRR10 503–506, TRR11 509–511, TRR12 513–515, TRR13 581–590, TRR14 596–601, TRR15 impl
604–614, TRR16 impl 616–623; the patched lines are in the file's paragraph "Line citations"); of the
18 targets TRR01–TRR17 and TRR07a, the 14 top-level ones with the order-free companions of TRR15 and
TRR16: 16 theorems; the intermediate TRR02 `Default::default` (called by `new`), TRR03 `add_route`
(called by `merge`) and TRR04 `merge` (called by `Add::add` and `AddAssign::add_assign`) with its
order-free companion, and the private TRR07a `notify_if_visible` (called by `disable_route` and
`enable_route`) are under "Internal guarantees". All eighteen are about the copy with translation
patch 25 ([`../trusted/patches/25-tool-router.patch`](../trusted/patches/25-tool-router.patch),
hunks N1, N2, A, L, M; decisions TRRD1–TRRD8; signed off on 2026-12-14, TRRD9): N1 changes the type
`ToolRouter` (its notifier behind the newtype `prim::Notifier`, a ghost call counter in the model)
and A the read of `attr` in `ToolRoute::name`, so none is `ORIGINAL`. Signed off by the spec owner
on 2026-12-14 together with the 5 internal statements (decision TRRD16; the draft
`specs/Drafts/ToolRouter.lean` at `8e629ba`, removed at incorporation) and proved on 2026-12-14.
Definitions: [`Defs/ToolRouter.lean`](Defs/ToolRouter.lean) (19 definitions, among them the fit and
distinctness predicates, `routeName`, `notifyOnce`, `mergeEntries`, `unionNames`, `visibleTools` and
`IsMergeOf`), signed off with the statements. Models
([`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md), bullet "`ToolRouter` registration and
visibility"; decisions TRRD2–TRRD8): the abstract `ToolRoute`, whose `attr` is the opaque
`ExtModel.toolAttr` (used only unopened; facts about the `attr` of a route enter only as premises),
the ghost notifier counter, `HashMap` and `HashSet` over association lists, the `Cow` models and
`slice::sort_by` as a stable insertion sort. Two rules bound what a statement says. **Notifier
counter** (TRRD3, TRRD5, TRRD8): a statement says only that an operation leaves the field `notifier`
unchanged, that it adds one to its `calls` (`notifyOnce`), that the field is `none`, or that
`set_notifier` installs a notifier with `calls = 0`; the model's `notify` always returns, so the
statements hold for the ghost-counter model only: a callback that panics (bug H88) or does not
return is not modelled (TRRD14), nor what the callback does. **`HashSet` order** (extended to
`HashMap` entries): every changed entry or element list is stated up to `List.Perm`, and `list_all`
as a permutation of the visible tools sorted by name bytes; the order of `into_values` matters for
`Add` and `AddAssign` only when two routes of `other` carry equal `attr` names, which the premise
**(O)** excludes, and the order-free companions state, through `IsMergeOf`, only what does not
depend on it (TRRD11 (2)). **Premises**: **fits** — the names, keys, disabled names or route names
have at most `usize::MAX` bytes (`NameFits`, `KeysFit`, `DisabledFit`, `RouteNamesFit`), and for
TRR13 the visible tools number at most `usize::MAX`; **distinct** — keys and disabled names are
pairwise distinct (`KeysDistinct`, `DisabledDistinct`, the `HashMap`/`HashSet` invariant, which the
association lists do not carry); both are met by every Rust value; TRR14 takes `KeysDistinct`, which
its model does not need, so that it does not depend on the entry order (TRRD11 (3)); **(O)** (TRR15,
TRR16, not their companions) the route names of `other` are pairwise distinct (`RouteNamesDistinct
other`), not a Rust invariant (a map filled only through `add_route` meets it, as long as no
`attr.name` is changed afterwards through the public field `map`); **caller code** (TRR07, TRR10)
the caller's `name.into()` returns `n`. Inherited exceptions, **not premises** (keys of
"Request-state codec, top-level public API" above): **(N)** TRR01 (`HashMap::new` and
`HashSet::new`; TRRD11 (4)) and, through `add_route` and HS01, TRR15, TRR16 and their companions
(the `HashSet`s of `validate_tool_name`; TRRD12 (1)); **(P)** TRR05, TRR11, TRR12, TRR15, TRR16 and
their companions: a caller `Drop` impl that panics, run when a route (its handler closure) or a
notifier callback is dropped; **(I)** TRR07, TRR10: a caller conversion `name.into()` with side
effects outside its argument (TRRD13 (1)). Not covered: a caller-installed `tracing` subscriber that
panics or blocks on HS01's events, inherited by TRR15, TRR16 and their companions (TRRD13 (2)); the
drop of a replaced or removed route's `Tool` (TRR05, TRR15, TRR16 and their companions), recursive
through the `serde_json` values of its `_meta` and, when the last reference goes, of its schema
maps, which may overflow the stack on a deeply nested value (TRRD15 (1)); a stack overflow while
cloning a deeply nested `_meta` of a listed tool in `list_all` (TRR13, `item.attr.clone()`, line
586; `../docs/TRUSTED_BASE.md`, bullet "`ToolRouter` registration and visibility", item (6)); and
(TRRD1) `IntoIterator`, the `WithToolAttr` builders, `with_route`, `with_sync_tool`,
`with_async_tool`, `bind_peer_notifier`, `deferred_peer_notifier`, `call`, `Clone` and `Debug` of
`ToolRouter`, `ToolRoute::new`, `ToolRoute::new_dyn`, `Debug` and `Clone` of `ToolRoute`, the trait
`IntoToolRoute` and its impls, and `CallToolHandlerExt`. **Known gap** (PRRD13): that a replaced
route's stored key is kept (TRR03, TRR04, TRR15, TRR16) and that adding an equal disabled name keeps
the stored one (TRR04, TRR07, TRR10, TRR15, TRR16) is pinned by no patch-02 test
(`../trusted/evidence/README.md`, "`ToolRouter` externals"). No concrete vector: a route exists only
as a value of an opaque carrier, whose name is unknown. Theorem namespace `Theorems.tool.…`, shared
with `model/tool.rs` and `handler/server/tool.rs`, without name clashes. Bugs and recorded
behaviours ([`../docs/FINDINGS.md`](../docs/FINDINGS.md); decisions TRRD10, TRRD17) are marked in
the rows: H70 (any name registered; a later route replaces the route of an equal key), H85 (no
notifier call where the visible list can change), H87 (observation O1: lookups by map key,
`list_all` by `attr.name`, re-keying by `Add` and `AddAssign`), H88 (O5; no statement), and the
recorded behaviours O2 (`Add`, `AddAssign` keep self's notifier and flag), O3 (the order of the
notifier call and the change, not visible in the model) and O4 (`with_disabled` never calls the
notifier). Found at the spec stage and classified by the spec owner on 2026-12-15 (decision TRRD17):
**TRRSR-1**, a recorded behaviour (related to O2, cross-reference H85): `a + b` keeps the left
operand's notifier, so `router.tool_router += other` and `router.tool_router + other` keep the
deferred notifier that `Router::new` installs, while `other + router.tool_router`, or assigning to
the public field `router.tool_router` a router that does not carry it, drop it; **TRRSR-2**, part of
bug H87 (under O1, TRR13): the relative order of listed tools with equal names follows the hash
table, so it is unspecified in Rust and may differ between runs.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| TRR17 | `ToolRoute::name` | The bytes of the route's `attr.name` (read through `prim::tool_attr`, hunk A). `patch-25`. | fits | [`Theorems.tool.ToolRoute.name`](Specs/Handler/Server/Router/Tool.lean) |
| TRR01 | `ToolRouter::new` | As TRR02 `Default::default`: no route, no disabled name, flag `transparent_when_not_found` `false`, no notifier; nothing about the `hash_builder`. `patch-25`. | none; inherited exception (N) | [`Theorems.tool.ToolRouter.new`](Specs/Handler/Server/Router/Tool.lean) |
| TRR05 | `ToolRouter::remove_route` | The entries without the key `name`, up to order (by key, not by `attr.name`: H87); disabled set, flag and notifier unchanged; no notifier call (H85). `patch-25`. | fits, distinct (keys); inherited exception (P) | [`…ToolRouter.remove_route`](Specs/Handler/Server/Router/Tool.lean) |
| TRR06 | `ToolRouter::has_route` | `true` iff `name` is a key and not disabled (by key: H87). `patch-25`. | fits (keys, disabled) | [`…ToolRouter.has_route`](Specs/Handler/Server/Router/Tool.lean) |
| TRR07 | `ToolRouter::disable_route` | `true` iff the name was not disabled; the name inserted into the disabled set; one call of the notifier, if one is installed, iff the name was a key and not disabled (before the insert, O3; for a callback that returns: H88). `patch-25`. | caller code, fits; inherited exception (I) | [`…ToolRouter.disable_route`](Specs/Handler/Server/Router/Tool.lean) |
| TRR08 | `ToolRouter::enable_route` | `true` iff the name was disabled; the name removed; one call of the notifier, if one is installed, iff it was disabled and is a key (after the removal, O3; for a callback that returns). `patch-25`. | fits, distinct (disabled) | [`…ToolRouter.enable_route`](Specs/Handler/Server/Router/Tool.lean) |
| TRR09 | `ToolRouter::is_disabled` | `true` iff `name` is a key and disabled (by key: H87). `patch-25`. | fits (keys, disabled) | [`…ToolRouter.is_disabled`](Specs/Handler/Server/Router/Tool.lean) |
| TRR10 | `ToolRouter::with_disabled` | The router with the name inserted into the disabled set; no notifier call (O4). `patch-25`. | caller code, fits; inherited exception (I) | [`…ToolRouter.with_disabled`](Specs/Handler/Server/Router/Tool.lean) |
| TRR11 | `ToolRouter::set_notifier` | A notifier with `calls = 0` installed (the previous one dropped, `f` not called); nothing else changes (TRRSR-1, a recorded behaviour, TRRD17). `patch-25`. | none; inherited exception (P) | [`…ToolRouter.set_notifier`](Specs/Handler/Server/Router/Tool.lean) |
| TRR12 | `ToolRouter::clear_notifier` | No notifier; nothing else changes. `patch-25`. | none; inherited exception (P) | [`…ToolRouter.clear_notifier`](Specs/Handler/Server/Router/Tool.lean) |
| TRR13 | `ToolRouter::list_all` | A permutation of `visibleTools` (the `attr` of each route whose `attr.name`, not its key, is not disabled: H87) sorted by name bytes; names as stored, not validated (H70); the order of equal names not stated (TRRSR-2, part of H87, TRRD17). `patch-25`. | fits (visible tools) | [`…ToolRouter.list_all`](Specs/Handler/Server/Router/Tool.lean) |
| TRR14 | `ToolRouter::get` | `None` if `name` is disabled, else the `attr` of the route stored under the key `name`, `None` if there is none (by key, its name may differ: H87). `patch-25`. | fits (keys, disabled), distinct (keys) | [`…ToolRouter.get`](Specs/Handler/Server/Router/Tool.lean) |
| TRR15 | `Add::add` | As TRR04 `merge`: up to order `mergeEntries` (the routes of `other` re-keyed by `attr.name`, H87, replacing the route under self's key of that text, H70) and `unionNames` of the disabled sets; self's flag and notifier (O2, TRRSR-1: recorded behaviours, TRRD17); no notifier call (H85). `patch-25`. | fits (self's keys, `other`'s route names), distinct (self's keys, `other`'s disabled names), (O); inherited exceptions (N), (P) | [`Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add`](Specs/Handler/Server/Router/Tool.lean) |
| TRR15 | `Add::add` (order-free) | `IsMergeOf self other result`: the key set, distinct keys, where each entry comes from; disabled names, flag and notifier as TRR15. `patch-25`. | as TRR15 without (O); inherited exceptions (N), (P) | [`…CoreOpsArithAddToolRouterToolRouter.add_unordered`](Specs/Handler/Server/Router/Tool.lean) |
| TRR16 | `AddAssign::add_assign` | As TRR15. `patch-25`. | as TRR15; inherited exceptions (N), (P) | [`Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign`](Specs/Handler/Server/Router/Tool.lean) |
| TRR16 | `AddAssign::add_assign` (order-free) | As the TRR15 companion. `patch-25`. | as TRR15 without (O); inherited exceptions (N), (P) | [`…CoreOpsArithAddAssignToolRouter.add_assign_unordered`](Specs/Handler/Server/Router/Tool.lean) |

**`PromptRouter` registration, top-level public API** —
[`Specs/Handler/Server/Router/Prompt.lean`](Specs/Handler/Server/Router/Prompt.lean)
(`crates/rmcp/src/handler/server/router/prompt.rs`; upstream lines: PRR10 64–66, PRR12 impl 85–92,
PRR02 impl 115–121, PRR01 144–148, PRR11 150–156, PRR05 168–170, PRR06 172–174, PRR07 191–195, PRR08
impl 198–208, PRR09 impl 210–217; the patched lines are in the file's paragraph "Line citations");
of the 12 targets PRR01–PRR12, the 10 top-level ones with the order-free companions of PRR08 and
PRR09: 12 theorems; the intermediate PRR03 `add_route` (called by `merge` and `with_route`) and
PRR04 `merge` (called by `Add::add` and `AddAssign::add_assign`) with its order-free companion are
under "Internal guarantees". PRR03, PRR04 and PRR07–PRR11 are about the copy with translation patch
26 ([`../trusted/patches/26-prompt-router.patch`](../trusted/patches/26-prompt-router.patch), hunks
A, L; decisions PRRD1–PRRD3; signed off on 2026-12-16, PRRD4); PRR01, PRR02, PRR05, PRR06 and PRR12
are `ORIGINAL`, translated from the unmodified source with `PromptRoute` opaque (a Charon setting).
Signed off by the spec owner on 2026-12-16 together with the 3 internal statements (decision PRRD8;
the draft `specs/Drafts/PromptRouter.lean` at `2cb8d8d`, removed at incorporation) and proved on
2026-12-16. Definitions: [`Defs/PromptRouter.lean`](Defs/PromptRouter.lean) (12 definitions, among
them the fit and distinctness predicates, `routeName`, `keyFor`, `insertRoute`, `mergeEntries`,
`allPrompts` and `IsMergeOf`), signed off with the statements. Models
([`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md), bullet "`PromptRouter` registration";
decisions PRRD2, PRRD5): the abstract `PromptRoute`, whose `attr` is the opaque
`ExtModel.promptAttr` (used only unopened; facts about the `attr` of a route enter only as premises,
PRRD11), `prim::prompt_attr`, `prim::all_prompts` and `From<String> for Cow<str>`, and, from earlier
cycles, the `HashMap`, `Cow` and `slice::sort_by` models. **`HashSet` order** (extended to `HashMap`
entries): every changed entry list is stated up to `List.Perm`, and `list_all` as a permutation of
all prompts sorted by name bytes; the order of `into_values` matters for `merge`, `Add` and
`AddAssign` only when two routes of `other` carry equal `attr` names, which the premise **(O)**
excludes, and the order-free companions state, through `IsMergeOf`, only what does not depend on it.
Unlike the `ToolRouter` companions (TRRD12 (2)), they fix the stored key of a route of `other` whole
(`keyFor`), not only its text (PRRD8). **Premises**: **fits** — the keys, the names or the route
names of `other` have at most `usize::MAX` bytes (`KeysFit`, `UsizeFits`, `RouteNamesFit`), and for
PRR07 the entries number at most `usize::MAX`; **distinct** — the keys are pairwise distinct
(`KeysDistinct`, the `HashMap` invariant, which the association list does not carry); both are met
by every Rust value; **(O)** (PRR08, PRR09, not their companions) the route names of `other` are
pairwise distinct (`RouteNamesDistinct other`), not a Rust invariant (a map filled only through
`add_route` meets it, as long as no `attr.name` is changed afterwards through the public field
`map`); **caller code** (PRR11, `h_into`) the caller's `into_prompt_route` returns `item`. Inherited
exceptions, **not premises** (keys of "Request-state codec, top-level public API" above; accepted on
2026-12-16, PRRD9): **(N)** PRR01, PRR02 (`HashMap::new`), and no other: unlike `ToolRouter`'s,
`add_route` validates no name, so neither (N) nor the `tracing` boundary of HS01 reaches PRR08,
PRR09 or PRR11; **(I)** PRR11: a caller conversion `into_prompt_route` with side effects outside its
argument, or whose result depends on anything else; **(P)** PRR05, PRR08, PRR09, PRR11 and the
companions: a caller `Drop` impl that panics, run when a replaced or removed route (its handler
closure) is dropped. Not covered: for the same statements, a stack overflow while dropping the
replaced or removed route's `Prompt`, recursive through the `serde_json` values of its `_meta`
(PRRD9); a stack overflow while cloning a deeply nested `_meta` in `list_all` (PRR07, line 192); and
(PRRD1) `PromptRoute::new`, `PromptRoute::new_dyn`, the `IntoPromptRoute` impls of `(P, H)` and of
the `#[prompt]` adapter, `IntoIterator`, `Clone` and `Debug` of `PromptRouter`, `Clone` and `Debug`
of `PromptRoute`, and the async `get_prompt`. **Known gap** (PRRD10): that a replaced route's stored
key is kept (`keyFor`, `insertRoute`, `mergeEntries`, `IsMergeOf`) rests on the std documentation of
`HashMap::insert` and on reviewers' runs; no patch-02 test pins it
([`../trusted/evidence/README.md`](../trusted/evidence/README.md), "`PromptRouter` externals"). No
concrete vector, as for `ToolRouter`. Theorem namespace `Theorems.prompt.…`, shared with
`model/prompt.rs` and `handler/server/prompt.rs`, without name clashes. The marks O1–O6 and O11 in
the rows are the `PromptRouter` observations (evidence file, "Observations for the owner (patch
26)"; classified by the spec owner, PRRD12: O2 and O3 are bug H89, O1 and O11 bug H90, O4–O10
recorded behaviours, [`../docs/FINDINGS.md`](../docs/FINDINGS.md)), a list separate from the O1–O5
of `ToolRouter` above: what `ToolRouter` calls O1 (map key against `attr.name`, bug H87) is O2 here,
and O1 here is the silent replacement without name validation (H90; for tools H70). O6 (no change
notification is sent) has no statement: there is no notifier field; O7–O10 concern code that is not
a target.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| PRR10 | `PromptRoute::name` | The bytes of the route's `attr.name` (read through `prim::prompt_attr`, hunk A), not necessarily the key it is stored under (O2). `patch-26`. | fits | [`Theorems.prompt.PromptRoute.name`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR12 | `IntoPromptRoute for PromptRoute` (identity) | The route itself. `ORIGINAL`. | none | [`Theorems.prompt.PromptRoute.Insts.RmcpHandlerServerRouterPromptIntoPromptRouteSTuple.into_prompt_route`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR02 | `Default for PromptRouter` | No route; nothing about the `hash_builder`. `ORIGINAL`. | none; inherited exception (N) | [`Theorems.prompt.PromptRouter.Insts.CoreDefaultDefault.default`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR01 | `PromptRouter::new` | As PRR02: no route. `ORIGINAL`. | none; inherited exception (N) | [`Theorems.prompt.PromptRouter.new`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR11 | `PromptRouter::with_route` | As PRR03 `add_route` for the route the caller's conversion returns: up to order `insertRoute` (silent replacement, no name validation: O1). `patch-26`. | caller code, fits (keys, name), distinct (keys); inherited exceptions (I), (P) | [`…PromptRouter.with_route`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR05 | `PromptRouter::remove_route` | The entries without the key `name`, up to order (by key, not by `attr.name`: O2; a name that is no key is not reported: O5). `ORIGINAL`. | fits, distinct (keys); inherited exception (P) | [`…PromptRouter.remove_route`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR06 | `PromptRouter::has_route` | `true` iff `name` is a key (by key: O2; exact bytes: O5). `ORIGINAL`. | fits (keys) | [`…PromptRouter.has_route`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR07 | `PromptRouter::list_all` | A permutation of `allPrompts` (the `attr` of every entry, nothing filtered) sorted by name bytes (O4); names as stored, not validated (O1); the order of equal names not stated (O3). `patch-26`. | fits (entries) | [`…PromptRouter.list_all`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR08 | `Add::add` | As PRR04 `merge`: up to order `mergeEntries` (the routes of `other` re-keyed by `attr.name`, O2, each replacing the route under self's key of that text, O1, O11, whose key is kept). `patch-26`. | fits (self's keys, `other`'s route names), distinct (self's keys), (O); inherited exception (P) | [`Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR08 | `Add::add` (order-free) | `IsMergeOf self other result`: the key set, distinct keys, where each entry comes from and its stored key; which of several routes of `other` with one name is kept is not stated (O3). `patch-26`. | as PRR08 without (O); inherited exception (P) | [`…CoreOpsArithAddPromptRouterPromptRouter.add_unordered`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR09 | `AddAssign::add_assign` | As PRR08. `patch-26`. | as PRR08; inherited exception (P) | [`Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign`](Specs/Handler/Server/Router/Prompt.lean) |
| PRR09 | `AddAssign::add_assign` (order-free) | As the PRR08 companion. `patch-26`. | as PRR08 without (O); inherited exception (P) | [`…CoreOpsArithAddAssignPromptRouter.add_assign_unordered`](Specs/Handler/Server/Router/Prompt.lean) |

**Targeted `transport/` helpers, top-level public API** —
[`Specs/Transport/Common/ServerSideHttp.lean`](Specs/Transport/Common/ServerSideHttp.lean)
(TR03–TR07),
[`Specs/Transport/StreamableHttpServer/Session/Local.lean`](Specs/Transport/StreamableHttpServer/Session/Local.lean)
(TR08, TR09),
[`Specs/Transport/StreamableHttpServer/Session/Store.lean`](Specs/Transport/StreamableHttpServer/Session/Store.lean)
(TR10), [`Specs/Transport/Common/ClientSideSse.lean`](Specs/Transport/Common/ClientSideSse.lean)
(TR30–TR34),
[`Specs/Transport/StreamableHttpClient.lean`](Specs/Transport/StreamableHttpClient.lean) (TR35–TR37,
TR44), one file per Rust file (`crates/rmcp/src/transport/common/server_side_http.rs`,
`streamable_http_server/session/local.rs`, `session/store.rs`, `common/client_side_sse.rs`,
`streamable_http_client.rs`); of the 33 targets TR01–TR14, TR19–TR26, TR30–TR38, TR43, TR44 and the
five patch-created helpers TR12a, TR12b, TR13a–TR13c, the 17 top-level ones with the equations of
TR04 and TR06 for every outcome of the conversion: 19 theorems; the private and crate-internal TR01,
TR02, TR11–TR14, TR19–TR26, TR38, TR43 and the patch-only helpers are under "Internal guarantees".
TR03 and TR08 are about the copy with translation patch 23
([`../trusted/patches/23-transport.patch`](../trusted/patches/23-transport.patch), hunks U1 and E1;
decisions TRD1–TRD11), the others about the **unmodified** source (`ORIGINAL`). Signed off by the
spec owner on 2026-12-10 together with the 29 internal statements (decision TRD16). Definitions:
[`Defs/TransportServer.lean`](Defs/TransportServer.lean) (`isSessionIdText`, `parseUnsigned`,
`eventIdOf`, `seconds`) and [`Defs/TransportClient.lean`](Defs/TransportClient.lean)
(`retryLimitReached`, `durationNanos`, `maxDurationNanos`, `backoffMultiplier`,
`backoffDelayNanos`), signed off with the statements, and `Defs.Skill.UsizeFits`. **Premises**:
**caller code** (TR04, TR06) — the `Into<String>` of the event id returns the string named; `new_eq`
and `priming_eq` hold for every outcome of the conversion (no premise); **fits** (TR35, TR37) — a
given `String` fits a slice (`Defs.Skill.UsizeFits`; every Rust `String` meets it). Stated
exception, **not a premise**: TR03 never fails in the model, while `Uuid::new_v4` panics if the
operating system's random source fails; the model has one random value (`ExtModel.uuidRandomBits`),
so TR03 states only the shape of the id and no statement relates two session ids (review rule
"`transport/` values", [`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md)). Theorem namespaces:
`Theorems.server_side_http.…`, `Theorems.local.…`, `Theorems.store.…`, `Theorems.client_side_sse.…`,
`Theorems.streamable_http_client.…`. Bugs H77 (TR08) and H81 (TR31) and the recorded behaviours
TRSR-A2 and TRSR-B2–B4 are marked in their rows ([`../docs/FINDINGS.md`](../docs/FINDINGS.md);
decision TRD20).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| TR03 | `session_id` | The text of a hyphenated lowercase version-4 UUID (`isSessionIdText`): 36 bytes, `-` at positions 8, 13, 18, 23, `4` at 14, one of `8`–`b` at 19, lowercase hexadecimal digits elsewhere; nothing about which id. `patch-23`. | exception: random source | [`Theorems.server_side_http.session_id`](Specs/Transport/Common/ServerSideHttp.lean) |
| TR04 | `ServerSseMessage::new` | `{event_id: Some(s), message: Some(Arc(message)), retry: None}` for the conversion `s` of `event_id`. | caller code | [`Theorems.server_side_http.ServerSseMessage.new`](Specs/Transport/Common/ServerSideHttp.lean) |
| TR04 | every outcome | `new` is the conversion of `event_id` followed by that message (a failing conversion fails the same way). | none | [`…ServerSseMessage.new_eq`](Specs/Transport/Common/ServerSideHttp.lean) |
| TR05 | `ServerSseMessage::from_message` | `{event_id: None, message: Some(Arc(message)), retry: None}`. | none | [`…ServerSseMessage.from_message`](Specs/Transport/Common/ServerSideHttp.lean) |
| TR06 | `ServerSseMessage::priming` | `{event_id: Some(s), message: None, retry: Some(retry)}` for the conversion `s` of `event_id`. | caller code | [`…ServerSseMessage.priming`](Specs/Transport/Common/ServerSideHttp.lean) |
| TR06 | every outcome | `priming` is the conversion of `event_id` followed by that event. | none | [`…ServerSseMessage.priming_eq`](Specs/Transport/Common/ServerSideHttp.lean) |
| TR07 | `ServerSseMessage::retry` | `{event_id: None, message: None, retry: Some(retry)}`. | none | [`…ServerSseMessage.impl.retry`](Specs/Transport/Common/ServerSideHttp.lean) |
| TR08 | `EventId::from_str` | Never fails; `Ok` exactly when `eventIdOf` succeeds: the index before the first `/`, the request id after it, each by Rust's unsigned `from_str` grammar; every error is `InvalidIndex` with the kind of the first failing parse (TRSR-A1, bug H77); `+5`, `007`, `1/02` accepted (TRSR-A2). `patch-23`. | none | [`Theorems.local.EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str`](Specs/Transport/StreamableHttpServer/Session/Local.lean) |
| TR09 | `Default for SessionConfig` | Channel capacity 16, keep-alive `Some(300 s)`, SSE retry `Some(3 s)`, completed-cache TTL 60 s, `init_timeout` `Some(60 s)`, as documented. | none | [`Theorems.local.SessionConfig.Insts.CoreDefaultDefault.default`](Specs/Transport/StreamableHttpServer/Session/Local.lean) |
| TR10 | `SessionState::new` | The state holding the given `InitializeRequestParams` unchanged. | none | [`Theorems.store.SessionState.new`](Specs/Transport/StreamableHttpServer/Session/Store.lean) |
| TR30 | `SseRetryPolicy::retry` for `FixedInterval` | `None` when `max_times = Some(m)` and `current_times ≥ m` (`retryLimitReached`), else `Some(duration)`: `Some(0)` never retries, `None` retries forever (TRSR-B3). | none | [`Theorems.client_side_sse.FixedInterval.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry`](Specs/Transport/Common/ClientSideSse.lean) |
| TR31 | `SseRetryPolicy::retry` for `ExponentialBackoff` | The limit as TR30; else the base times `2^(current_times mod 2^32)` saturated at `u32::MAX`, saturated at `Duration::MAX`, capped by `max_delay` if set (`backoffDelayNanos`): back to the base at `current_times = 2^32` (TRSR-B1, bug H81); uncapped up to about 136 years for a one-second base (TRSR-B2). | none | [`…ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry`](Specs/Transport/Common/ClientSideSse.lean) |
| TR32 | `SseRetryPolicy::retry` for `NeverRetry` | Always `None`. | none | [`…NeverRetry.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry`](Specs/Transport/Common/ClientSideSse.lean) |
| TR33 | `Default for ExponentialBackoff` | No attempt limit, base one second, no `max_delay` (TRSR-B2, TRSR-B3). | none | [`…ExponentialBackoff.Insts.CoreDefaultDefault.default`](Specs/Transport/Common/ClientSideSse.lean) |
| TR34 | `Default for FixedInterval` | No attempt limit, one second. | none | [`…FixedInterval.Insts.CoreDefaultDefault.default`](Specs/Transport/Common/ClientSideSse.lean) |
| TR35 | `HttpStatusError::new` | The status unchanged; the `Retry-After` value kept exactly when it has at most 128 bytes, else dropped; its text not otherwise checked (TRSR-B4). | fits | [`Theorems.streamable_http_client.HttpStatusError.new`](Specs/Transport/StreamableHttpClient.lean) |
| TR36 | `InsufficientScopeError::can_upgrade` | `true` exactly when a required scope is known. | none | [`…InsufficientScopeError.can_upgrade`](Specs/Transport/StreamableHttpClient.lean) |
| TR37 | `InsufficientScopeError::get_required_scope` | The text of the required scope, `None` if there is none (the clients set it from TR02's result, bugs H78, H79). | fits | [`…InsufficientScopeError.get_required_scope`](Specs/Transport/StreamableHttpClient.lean) |
| TR44 | `Default for StreamableHttpResponseLimits` | 16 MiB per SSE event, 16 MiB per JSON response, 64 KiB per error-body prefix, as documented. | none | [`…StreamableHttpResponseLimits.Insts.CoreDefaultDefault.default`](Specs/Transport/StreamableHttpClient.lean) |

**`Host` and `Origin` checks: the configuration, top-level public API** —
[`Specs/Transport/StreamableHttpServer/Tower.lean`](Specs/Transport/StreamableHttpServer/Tower.lean)
(`crates/rmcp/src/transport/streamable_http_server/tower.rs`; upstream lines: HV06 impl 336–352,
HV07 355–361, HV08 363–366, HV09 367–373, HV10 375–378, HV11 380–384; the patched lines are in the
file's paragraph "Line citations"); of the 11 targets HV01–HV11, the 6 public ones with the failure
companions of HV07 and HV09: 12 theorems; the private HV01–HV05, among them the decision HV05, are
under "Internal guarantees". All eleven are about the copy with translation patch 27
([`../trusted/patches/27-http-checks.patch`](../trusted/patches/27-http-checks.patch), hunks D, B1,
B2, H1, V1, V2, S1, S2; decisions HVD1–HVD3; signed off on 2026-12-17, HVD6), whose hunk D changes
the type of the field `session_store`. Signed off by the spec owner on 2026-12-18 together with the
13 internal statements and the 2 laws of the `Authority` model (decision HVD8; the draft
`specs/Drafts/HttpChecks.lean` at `406918c`, removed at incorporation) and proved on 2026-12-18.
Each statement of a returning call gives the whole resulting configuration, and each failing case
the failure of the call; what the two lists and the enforcement flag decide is HV05. The entries are
read as TR22, TR23, TR25 and TR26 state, bug H82 included. Models
([`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md), bullet "HTTP `Host` and `Origin` checks"):
the token of HV06 is the opaque `ExtModel.newCancellationToken`, used only unopened. **Premises**
(HV07, HV09): **caller code**, the caller's `into_iter` returns, its iterator yields a finite list
of items and then `None` (`Defs.CodecState.IterYields`) and each `into()` returns; **list size**, at
most `usize::MAX` entries (Lean only; met by every Rust `Vec`). Exceptions, **not premises** (keys
of "Request-state codec, top-level public API" above; accepted on 2026-12-18, HVD8): **(I)** a
caller conversion or iterator with side effects outside its argument or state, or whose result
depends on anything else; **(P)** a caller `Drop` that panics. As for Z09, they describe upstream's
`collect` only under the Rust-level iterator condition stated in HV07. Not covered (HVD1): the async
`handle` and the other setters; not claimed: that every request is checked, or that DNS rebinding is
prevented. The marks O1–O13 are the observations of patch 27 (evidence file, "Observations for the
owner (patch 27)"; classified by the spec owner, HVD7: bugs H91–H96 and recorded behaviours,
[`../docs/FINDINGS.md`](../docs/FINDINGS.md)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| HV06 | `Default for StreamableHttpServerConfig` | Every field: both lists, the flag, the modes and durations; `allowed_hosts` is `localhost`, `127.0.0.1`, `::1`; no `Origin` is checked (O4, bug H91); the cancellation token is new and named only unopened. `patch-27`. | none | [`Theorems.tower.StreamableHttpServerConfig.Insts.CoreDefaultDefault.default`](Specs/Transport/StreamableHttpServer/Tower.lean) |
| HV07 | `StreamableHttpServerConfig::with_allowed_hosts` | `allowed_hosts` is the list of the converted entries, in order; nothing else changes; every text is accepted (O13). `patch-27`. | caller code, list size; exceptions (I), (P); Rust-level condition (not a Lean hypothesis) | [`Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts`](Specs/Transport/StreamableHttpServer/Tower.lean) |
| HV07 | `…` (failing cases) | The failure of the caller's `into_iter`, of the first failing `into()`, and the Lean-only list bound, each as the result of the call. `patch-27`. | the failing case; exceptions (I), (P); Rust-level condition (not for `_fail_into_iter`) | [`…with_allowed_hosts_fail_into_iter`](Specs/Transport/StreamableHttpServer/Tower.lean), [`…with_allowed_hosts_fail_into`](Specs/Transport/StreamableHttpServer/Tower.lean), [`…with_allowed_hosts_fail_size`](Specs/Transport/StreamableHttpServer/Tower.lean) |
| HV08 | `StreamableHttpServerConfig::disable_allowed_hosts` | `allowed_hosts` is empty, so every well-formed host passes (O3); nothing else changes. `patch-27`. | none | [`Theorems.tower.StreamableHttpServerConfig.disable_allowed_hosts`](Specs/Transport/StreamableHttpServer/Tower.lean) |
| HV09 | `StreamableHttpServerConfig::with_allowed_origins` | As HV07 for `allowed_origins`; the enforcement flag is kept. `patch-27`. | as HV07 | [`Theorems.tower.StreamableHttpServerConfig.with_allowed_origins`](Specs/Transport/StreamableHttpServer/Tower.lean) |
| HV09 | `…` (failing cases) | As for HV07. `patch-27`. | the failing case; exceptions (I), (P); Rust-level condition (not for `_fail_into_iter`) | [`…with_allowed_origins_fail_into_iter`](Specs/Transport/StreamableHttpServer/Tower.lean), [`…with_allowed_origins_fail_into`](Specs/Transport/StreamableHttpServer/Tower.lean), [`…with_allowed_origins_fail_size`](Specs/Transport/StreamableHttpServer/Tower.lean) |
| HV10 | `StreamableHttpServerConfig::enforce_origin_validation` | The enforcement flag is set; nothing else changes. `patch-27`. | none | [`Theorems.tower.StreamableHttpServerConfig.enforce_origin_validation`](Specs/Transport/StreamableHttpServer/Tower.lean) |
| HV11 | `StreamableHttpServerConfig::disable_allowed_origins` | `allowed_origins` is empty and the flag cleared; nothing else changes. `patch-27`. | none | [`Theorems.tower.StreamableHttpServerConfig.disable_allowed_origins`](Specs/Transport/StreamableHttpServer/Tower.lean) |

## Internal guarantees

Statements about functions that are not top-level public rmcp API. First the intermediate public
functions, whose callers are verified (next paragraph); then functions that are not public. For
those, "Used by" names the public functions or features whose code calls them (from
`crates/rmcp/src`, or the patched copy for Phase 1); those callers are **not** verified, so the
guarantee covers only the called function. Where one caller covers every row of a section, the
section says it once and the table has no "Used by" column. Every row about a call also says that it
does not panic.

**Intermediate public functions** (human decision 2026-11-28). `Specs/` states only the
**top-level** public functions: those that no other verified function calls. A public function
that another verified function calls is verified as well, and its statement is here. Unlike the rows
below, its callers **are** verified: the caller's statement is proved from it.

*Request-state codec* —
[`Internal/Model/RequestState.lean`](../proofs/Proofs/Internal/Model/RequestState.lean), section
"Intermediate public functions" (`request_state.rs`, patched copy). Called by: R05 `new_unchecked`
by R04 `new`; R08 `open_with` by R07 `open` and R14 `open_json_with` (so by R13 `open_json` through
R14); R10 `seal_with` by R09 `seal`; R14 `open_json_with` by R13 `open_json`. Premise and exception
keys as in "Request-state codec, top-level public API" above, plus **(T)** the MAC transcript of the
decoded components and `ad` fits in `usize::MAX` bytes, **(L)** `ad.len() + sealed.len() + 36 ≤
usize::MAX` (implies (T)), and the inherited exception **(V)** the transcript `Vec` is modelled up
to `usize::MAX` bytes while Rust panics above `isize::MAX` (not with empty `ad`, nor under (Ls)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| R05 | `RequestStateCodec::new_unchecked` | Returns the single-key codec of `v`, for a key of any length; it satisfies `CodecValid`. | `h_into`; inherited exception (I) | [`…RequestStateCodec.new_unchecked`](../proofs/Proofs/Internal/Model/RequestState.lean) |
| R08 | `RequestStateCodec::open_with` | Returns exactly `openAt` of the token with associated data `ad` at the clock reading (one reading; says nothing about two calls). | (T), (F); inherited exceptions (K) clock range, (H) HMAC `2^61`, (V) `Vec` above `isize::MAX` | [`…RequestStateCodec.open_with`](../proofs/Proofs/Internal/Model/RequestState.lean) |
| R08 | `open_with` (corollary) | As R08, with the length premise (L) in place of (T). | (L), (F); inherited exceptions (K) clock range, (H) HMAC `2^61`, (V) `Vec` above `isize::MAX` | [`…RequestStateCodec.open_with_of_length_le`](../proofs/Proofs/Internal/Model/RequestState.lean) |
| R10 | `RequestStateCodec::seal_with` | Returns the token `sealAt` gives with the options' associated data and time-to-live at the clock reading (one reading; says nothing about two calls). | (S), (D); inherited exceptions (K), (H), (V) | [`…RequestStateCodec.seal_with`](../proofs/Proofs/Internal/Model/RequestState.lean) |
| R10 | `seal_with` (corollary) | As R10, with `CodecValid` and (Ls) in place of (S), (D). | `CodecValid`, (Ls); inherited exceptions (K), (H) | [`…RequestStateCodec.seal_with_of_length_le`](../proofs/Proofs/Internal/Model/RequestState.lean) |
| R14 | `RequestStateCodec::open_json_with` | As R13, with associated data `ad`. | (T), (F); inherited exceptions (K), (H), (V), (J) | [`…RequestStateCodec.open_json_with`](../proofs/Proofs/Internal/Model/RequestState.lean) |

*Skills* — [`Internal/Model/Skill.lean`](../proofs/Proofs/Internal/Model/Skill.lean)
(`skill.rs`). Called by: K04 `SkillResource::new` and K07 `sha256_digest` by K05 `from_bytes`
(K07 also by K06 `verify`); K13 `Skill::validate` by K16 `validate_skills`; K12 `Skill::name`,
K14 `skill_name_from_uri`, K15 `is_sha256_digest` by K13. With the corollary of K13, the 5
compositions that involve an intermediate function and the 18 consequences of the model
`Defs.Skill` (statements with no Rust call; `model` rows): 30 theorems. Keys as in "Skills,
top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| K04 | `SkillResource::new` | The entry with the converted URI and digest and the given size. | caller code; not covered: caller side effects | [`…SkillResource.new`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K07 | `sha256_digest` | `sha256:` followed by the lowercase hex of the SHA-256 digest (`sha256Digest`). | none; not covered: SHA-256 at `2^61` bytes | [`Theorems.skill.sha256_digest`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K12 | `Skill::name` | The bytes of the frontmatter name. | name: string fits | [`…Skill.name`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K13 | `Skill::validate` | `validateResult self`: the first failing check in the Rust order, with its payload, else `Ok(())`. | skill fits, NFKC fits (patch-induced); not covered: `HashSet` random source | [`…Skill.validate`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K13 | `validate` (corollary) | `Ok(())` exactly when the skill is valid (`ValidSkill`). | as K13 | [`…Skill.validate_eq_ok_iff`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K14 | `skill_name_from_uri` | `skillNameOfUri uri`. | none | [`Theorems.skill.skill_name_from_uri`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K15 | `is_sha256_digest` | `isSha256Digest digest`: `sha256:` followed by 64 lowercase hex digits. | none | [`Theorems.skill.is_sha256_digest`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K07+K15 | `sha256_digest`, then `is_sha256_digest` | A computed digest is well-formed (`true`). | none; not covered: SHA-256 at `2^61` bytes | [`…is_sha256_digest_sha256_digest`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K11+K13 | `Skill::with_meta`, then `validate` | `validate` ignores `_meta`: the result is `validateResult self`. | skill fits, NFKC fits for `self`; not covered: `HashSet` random source | [`…Skill.validate_with_meta`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K13+K14 | `skill_name_from_uri`, `validate` | On the skill's URI, `None` exactly when `validate` returns `UriNotSkillMd(uri)`. | as K13 | [`…Skill.skill_name_from_uri_eq_none_iff_validate_eq_err`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K13+K14 | `skill_name_from_uri`, `validate` | If `validate` returns `Ok(())`, `Some(segment)` with a segment that matches the name. | as K13 | [`…Skill.exists_skill_name_from_uri_eq_some_of_validate_eq_ok`](../proofs/Proofs/Internal/Model/Skill.lean) |
| K16+K13 | `validate_skills`, `validate` | On one skill, `validate_skills` returns what `validate` returns. | skill fits, URI fits, NFKC fits for the skill; not covered: `HashSet` random source | [`…validate_skills_singleton`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | What `skillNameOfUri` accepts: no `?`/`#`, and the URI is `dir ++ segment ++ "/SKILL.md"`. | none | [`…skillNameOfUri_eq_some_iff`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | Example: `billing/SKILL.md` names the skill `billing`. | none | [`…skillNameOfUri_billing`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | `sha256Digest` of any bytes is well-formed (71 ASCII bytes). | none | [`…isSha256Digest_sha256Digest`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | The name rule as words joined by single `-`. | none | [`…nameCharsValid_iff_words`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | `validateResult s = Ok` exactly when `ValidSkill s`. | none | [`…validateResult_eq_ok_iff`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | `UriNotSkillMd u` exactly when the URI names no skill, with `u` the URI. | none | [`…validateResult_eq_err_uriNotSkillMd_iff`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | `InvalidName n` exactly when the URI names a skill and the name `n` is invalid. | none | [`…validateResult_eq_err_invalidName_iff`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | `NameMismatch u n` exactly when the URI names a skill, the name is valid and does not match the segment, with the payloads. | none | [`…validateResult_eq_err_nameMismatch_iff`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | `MissingSkillMd u` exactly when checks 1–3 pass and `resources` is a manifest without the skill's URI. | none | [`…validateResult_eq_err_missingSkillMd_iff`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | A per-file error `e` exactly when checks 1–5 pass and `e` is the first file fault. | none | [`…validateResult_eq_err_iff_firstFileFault_eq_some`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | `validateResult` never gives `DuplicateSkill`. | none | [`…validateResult_ne_err_duplicateSkill`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | `validateResult` does not depend on `_meta`. | none | [`…validateResult_with_meta`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | Files with well-formed digests never give `MalformedDigest`. | none | [`…firstFileFault_ne_malformedDigest`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | `validateSkillsResult l = Ok` exactly when `ValidSkills l`. | none | [`…validateSkillsResult_eq_ok_iff`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | `validateSkillsResult [s] = validateResult s`. | none | [`…validateSkillsResult_singleton`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | A sublist (e.g. a prefix) of a valid listing is valid. | none | [`…ValidSkills.sublist`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | An error of a prefix is the error of the whole listing. | none | [`…validateSkillsResult_append_of_eq_err`](../proofs/Proofs/Internal/Model/Skill.lean) |
| model | — | NFKC fits follows from `72 * n ≤ isize::MAX` for the `n` bytes of the name and of the URI. | the law that NFKC expands a character sequence of length `m` to at most `18 * m` characters (a premise in law form about the opaque NFKC function; true of `unicode-normalization 0.1.26`, largest expansion U+FDFA) | [`…NfkcFits.of_utf8ByteSize_le`](../proofs/Proofs/Internal/Model/Skill.lean) |

"Model" rows are statements about the definitions of `Defs/Skill.lean` only (no Rust call); a
reader can use them to check that the expected results say what the Rust documentation says.

*Elicitation schema* —
[`Internal/Model/ElicitationSchema.lean`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean)
(`elicitation_schema.rs`). Called by: X01 `StringSchema::new` by X49, X50, X55, X56, X59, X60;
X02 `StringSchema::email` by X57, X58; X14 `IntegerSchema::new` by X51, X52, X61–X64; X16
`IntegerSchema::range` by X61, X62; X22 `BooleanSchema::new` by X53, X54, X65–X68; X25
`BooleanSchema::with_default` by X66; X30 `EnumSchemaBuilder::<SingleSelect>::new` by X39
`EnumSchema::builder`; the `Default` impl of `EnumSchemaBuilder<SingleSelect>` (public, not a
target) by X30; X46 `ElicitationSchemaBuilder::new` by X45 `ElicitationSchema::builder`; X47
`property` by X56, X58, X60, X62, X64, X66, X68, X70; X48 `required_property` by X55, X57, X59,
X61, X63, X65, X67, X69; X74 `build` by X75 `build_unchecked`. With their failing cases and the
corollaries of X47 and X48 (the exact entry list through the `BTreeMap` insertion model), the
compositions that involve an intermediate function and the 3 consequences of the model
`Defs.ElicitationSchema` (`model` rows, no Rust call): 23 theorems. Keys as in "Elicitation schema
builders, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| X01 | `StringSchema::new` | The default string schema (`defaultStringSchema`). | none | [`Theorems.elicitation_schema.StringSchema.new`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X02 | `StringSchema::email` | The default string schema with format `Email`. | none | [`…StringSchema.email`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X14 | `IntegerSchema::new` | The default integer schema (`defaultIntegerSchema`). | none | [`…IntegerSchema.new`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X16 | `IntegerSchema::range` | Both bounds set. | `min ≤ max` | [`…IntegerSchema.range`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X16 | `IntegerSchema::range` (failing case) | Panics (`assert!`). | `min > max` | [`…IntegerSchema.range_fail`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X22 | `BooleanSchema::new` | The default boolean schema (`defaultBooleanSchema`). | none | [`…BooleanSchema.new`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X25 | `BooleanSchema::with_default` | Default set, other fields unchanged. | none | [`…BooleanSchema.with_default`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X30 | `EnumSchemaBuilder<SingleSelect>::new` | The builder for `values` with nothing else set (`newEnumSchemaBuilder values`). | none | [`…EnumSchemaBuilderSingleSelect.new`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X46 | `ElicitationSchemaBuilder::new` | The empty builder (`emptyElicitationSchemaBuilder`). | none | [`…ElicitationSchemaBuilder.new`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X47 | `ElicitationSchemaBuilder::property` | Property `name.into()` set to `schema` (`PropertyInserted`), other fields unchanged. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.property`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X47 | `ElicitationSchemaBuilder::property` (corollary) | The entries are `ExtModel.mapInsert n schema self.properties.entries`. | caller code; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.property_entries_eq_mapInsert`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X48 | `ElicitationSchemaBuilder::required_property` | `name.into()` appended to the required list (H20) and set to `schema`. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_property`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X48 | `ElicitationSchemaBuilder::required_property` (corollary) | The entries are `ExtModel.mapInsert n schema self.properties.entries`. | caller code, required list fits; not covered: caller side effects, unsorted map, allocation | [`…ElicitationSchemaBuilder.required_property_entries_eq_mapInsert`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X48 | `ElicitationSchemaBuilder::required_property` (failing case) | Fails in the model (`Vec::push`; no Rust `Vec` is that long). | caller code; required list of `Usize.max` names | [`…ElicitationSchemaBuilder.required_property_fail`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X74 | `ElicitationSchemaBuilder::build` | `Ok` exactly when `RequiredPropertiesExist` (H19, H20), with the builder's fields and property order; else `Err` with its message. | properties fit; not covered: allocation | [`…ElicitationSchemaBuilder.build`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X74 | `ElicitationSchemaBuilder::build` (failing case) | Panics in the model (`prim::sorted_keys`; no Rust map is that large). | properties do not fit (model only) | [`…ElicitationSchemaBuilder.build_fail`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X30 | `EnumSchemaBuilder<SingleSelect>::new` (composition) | The builder meets `ValidEnumSchemaBuilder`. | none | [`…EnumSchemaBuilderSingleSelect.new_valid`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| — | `impl Default for EnumSchemaBuilder<SingleSelect>` | `newEnumSchemaBuilder` of the empty vector, meeting `ValidEnumSchemaBuilder`. | none | [`…EnumSchemaBuilderSingleSelect.default_valid`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X74 | `ElicitationSchemaBuilder::build` (composition) | Every `Ok` schema is `ConsistentElicitationSchema` (H19, H20). | properties fit; not covered: allocation | [`…ElicitationSchemaBuilder.build_consistent`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| X46+X74 | `new`, then `build` | `Ok`, no property and no required list (H19). | none | [`…ElicitationSchemaBuilder.build_new`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| model | — | After property `n` is inserted, a required list whose names are all properties, with `n` appended, still names only properties (why the property helpers keep “required names exist”). | none | [`…PropertyInserted.forall_mem_propertyNames_append`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| model | — | The empty builder meets “required names exist” (it has no required name). | none | [`…requiredPropertiesExist_emptyElicitationSchemaBuilder`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |
| model | — | The map of the empty builder is sorted. | none | [`…keysSorted_emptyElicitationSchemaBuilder_properties`](../proofs/Proofs/Internal/Model/ElicitationSchema.lean) |

"Model" rows are statements about the definitions of `Defs/ElicitationSchema.lean` only (no
Rust call).

*`_meta` helpers* — [`Internal/Model/Meta.lean`](../proofs/Proofs/Internal/Model/Meta.lean)
(`meta.rs`). Called by: Y01 `MetaObject::new` by RP23 `SubscriptionsListenResultMeta::new` of
`model.rs` (its statement moved here unchanged from `Specs/Model/Meta.lean` on 2026-12-04, decision
RPD5); Y08 `MetaObject::extend` by Y23 and Y27; Y09 `RequestMetaObject::new` by
Y10, Y11; Y13 `set_progress_token` by Y10; Y14 `protocol_version` and Y18 `client_capabilities` by
Y22; Y15 `set_protocol_version`, Y17 `set_client_info`, Y19 `set_client_capabilities` by Y11. With
the 8 compositions that involve them: 17 theorems; the definitions used only here
(`knownVersions`, `ProtocolVersionDecodes`) are in
[`../proofs/Proofs/Defs/Meta.lean`](../proofs/Proofs/Defs/Meta.lean) (decision XS3). Keys as in
"`_meta` helpers, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| Y01 | `MetaObject::new` | The empty map. | none | [`Theorems.meta.MetaObject.new`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y08 | `MetaObject::extend` | Every entry of `other` inserted, `other` winning on a conflict (`Extended`, for `other` with distinct keys). | none | [`…MetaObject.extend`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y09 | `RequestMetaObject::new` | The empty map. | none | [`…RequestMetaObject.new`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y13 | `RequestMetaObject::set_progress_token` | `"progressToken"` set to the encoding of the token, every other key unchanged. | (U) | [`…RequestMetaObject.set_progress_token`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y14 | `RequestMetaObject::protocol_version` | The decoding of the stored value (`ProtocolVersionDecodes`: any JSON string, `""` included, S2; the five known versions as the borrowed constants), `None` if absent or not a string. | (K) | [`…RequestMetaObject.protocol_version`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y15 | `RequestMetaObject::set_protocol_version` | The version key set to a JSON string of `as_str()`, every other key unchanged. | (U), (P) | [`…RequestMetaObject.set_protocol_version`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y17 | `RequestMetaObject::set_client_info` | The client-info key set to the opaque encoding, every other key unchanged. | none | [`…RequestMetaObject.set_client_info`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y18 | `RequestMetaObject::client_capabilities` | The opaque decoding of the stored value (S3), `None` if absent. | (K) | [`…RequestMetaObject.client_capabilities`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y19 | `RequestMetaObject::set_client_capabilities` | The capabilities key set to the opaque encoding, every other key unchanged. | none | [`…RequestMetaObject.set_client_capabilities`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y13+Y12 | `set_progress_token`, then `get_progress_token` | `Some(token)`. | (K), (U) | [`…RequestMetaObject.get_progress_token_set_progress_token`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y15+Y14 | `set_protocol_version`, then `protocol_version` | The decoding of a string with the version's text (same text; borrowed/owned as `ProtocolVersionDecodes`). | (K), (U), (P) | [`…RequestMetaObject.protocol_version_set_protocol_version`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y17+Y16 | `set_client_info`, then `client_info` | `decodeImplementation (encodeImplementation client_info)`, unopened. | (K) | [`…RequestMetaObject.client_info_set_client_info`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y19+Y18 | `set_client_capabilities`, then `client_capabilities` | `decodeClientCapabilities (encodeClientCapabilities c)`, unopened. | (K) | [`…RequestMetaObject.client_capabilities_set_client_capabilities`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y11+Y14 | `with_client_context`, then `protocol_version` | As Y15+Y14. | (U), (P) | [`…RequestMetaObject.protocol_version_with_client_context`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y11+Y18 | `with_client_context`, then `client_capabilities` | The opaque round trip of the capabilities, unopened. | (U), (P) | [`…RequestMetaObject.client_capabilities_with_client_context`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y09+Y22 | `RequestMetaObject::new`, then `missing_required_keys(V_2025_11_25)` | `[]` (doc test). | none | [`…RequestMetaObject.missing_required_keys_new_v2025_11_25`](../proofs/Proofs/Internal/Model/Meta.lean) |
| Y09+Y22 | `RequestMetaObject::new`, then `missing_required_keys(V_2026_07_28)` | Both required keys, version key first (`DRAFT_REQUIRED_KEYS`; doc test). | none | [`…RequestMetaObject.missing_required_keys_new_v2026_07_28`](../proofs/Proofs/Internal/Model/Meta.lean) |

*Task model* — [`Internal/Model/Task.lean`](../proofs/Proofs/Internal/Model/Task.lean) (`task.rs`).
Called by: Q05 `TaskPayload::status` by Q06 `DetailedTask::new`; Q13 `Default for TaskAckResult` by
Q14 `TaskAckResult::new`; since the second half of `model.rs` (decision MHD8, 2026-12-05), Q14 by
MH35 `ServerResult::task_ack` and Q15 `ResultType::is_complete` by MH36
`ServerResult::strip_result_type_for_legacy_peer` and MH37 `ServerResult::fill_missing_cache_hints`.
The wire conversions Q08/Q09 are on the private `DetailedTaskWire` (private-function rule), used by
the untranslated serde impls of `DetailedTask`. With their 5 compositions (Q12+Q15 and Q14+Q15 since
decision MHD8) and 2 corollaries: 13 theorems. Keys as in "Task model, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| Q05 | `TaskPayload::status` | The status of the payload's variant. | none | [`Theorems.task.TaskPayload.status`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q08 | `From<DetailedTask> for DetailedTaskWire` | The task copied; the payload in its own wire field, the other fields `None`. | none | [`…DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q09 | `TryFrom<DetailedTaskWire> for DetailedTask` | By status: `Ok` with the payload read from the status's own field (none for working/cancelled), the task unchanged; else `Err` with the exact missing-field message; other fields dropped. | none | [`…DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q13 | `Default for TaskAckResult` | `resultType` `COMPLETE`, no `_meta`. | none | [`…TaskAckResult.Insts.CoreDefaultDefault.default`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q14 | `TaskAckResult::new` | `resultType` `COMPLETE`, no `_meta` (H25). | none | [`…TaskAckResult.new`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q15 | `ResultType::is_complete` | `true` exactly when the text is `"complete"` (borrowed or owned). | none | [`Theorems.model.ResultType.is_complete`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q08+Q09 | `from`, then `try_from` | `Ok value` when status and payload agree; otherwise the status decides (`Ok` with an empty payload, or the missing-field error) (H24). | none | [`…DetailedTask.try_from_from`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q08+Q09 | `from`, then `try_from` (corollary) | `Ok value` exactly when status and payload agree. | none | [`…DetailedTask.try_from_from_eq_ok_iff`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q09 | `try_from` (corollary) | Every `Ok` value's status agrees with its payload. | none | [`…DetailedTask.try_from_task_status_eq_payloadStatus`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q06+Q08+Q09 | `new`, `from`, then `try_from` | `Ok (new task payload)`. | none | [`…DetailedTask.try_from_from_new`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q09+Q08 | `try_from`, then `from` | On `Ok`: the wire with only the status's own field kept; equal to the wire exactly when it carried no other field. | none | [`…DetailedTask.from_try_from`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q12+Q15 | `GetTaskResult::new`, then `is_complete` | `true`. | none | [`…GetTaskResult.is_complete_result_type_new`](../proofs/Proofs/Internal/Model/Task.lean) |
| Q14+Q15 | `TaskAckResult::new`, then `is_complete` | `true`. | none | [`…TaskAckResult.is_complete_result_type_new`](../proofs/Proofs/Internal/Model/Task.lean) |

*Content model* — [`Internal/Model/Content.lean`](../proofs/Proofs/Internal/Model/Content.lean)
(`content.rs`). Called by: B01 `TextContent::new` by B17 `ContentBlock::text`; B04
`ImageContent::new` by B18 `ContentBlock::image`; B07 `AudioContent::new` by B19
`ContentBlock::audio`; B10 `EmbeddedResource::new` by B20 `ContentBlock::resource` and B21
`ContentBlock::embedded_text`; B17 `ContentBlock::text` by B29 `IntoContents for String`; B14
`ToolUseContent::new` by O12 `SamplingMessageContentBlock::tool_use` and B15
`ToolResultContent::new` by O13 `SamplingMessageContentBlock::tool_result` of `model.rs` (reached
from the top-level O19 and O18; their five signed-off statements moved here unchanged from
`Specs/Model/Content.lean` on 2026-12-03, decision OD8); B23 `ContentBlock::as_text` by D07
`CallToolResult::into_typed` of `model.rs` (its statement and the composition `as_text_image`, which
mentions it, moved here unchanged from `Specs/Model/Content.lean` on 2026-12-04, decision DD6). With
their 9 failing cases and the compositions `as_text_text` and `as_text_image`: 19 theorems. All
eight are `ORIGINAL`. Keys as in "Content model, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| B01 | `TextContent::new` | Exactly the struct with the `into` result as text (not trimmed or checked, H35), `_meta` and annotations `None`. | caller code | [`Theorems.content.TextContent.new`](../proofs/Proofs/Internal/Model/Content.lean) |
| B01 | `TextContent::new` (failing case) | A failing `into` conversion is the result. | caller code | [`…TextContent.new_fail`](../proofs/Proofs/Internal/Model/Content.lean) |
| B04 | `ImageContent::new` | Exactly the struct with the two `into` results as data and MIME type, `_meta` and annotations `None`; neither is checked (Base64, MIME type: `"audio/wav"` is accepted, H35). | caller code | [`…ImageContent.new`](../proofs/Proofs/Internal/Model/Content.lean) |
| B04 | `ImageContent::new` (failing cases) | The first failing `into` conversion, in the order data, MIME type, is the result. | caller code (the earlier conversion succeeds) | [`…ImageContent.new_fail_data`](../proofs/Proofs/Internal/Model/Content.lean) |
| B04 |  | (the second conversion) |  | [`…ImageContent.new_fail_mime_type`](../proofs/Proofs/Internal/Model/Content.lean) |
| B07 | `AudioContent::new` | As B04, for audio (H35). | caller code | [`…AudioContent.new`](../proofs/Proofs/Internal/Model/Content.lean) |
| B07 | `AudioContent::new` (failing cases) | The first failing `into` conversion, in the order data, MIME type, is the result. | caller code (the earlier conversion succeeds) | [`…AudioContent.new_fail_data`](../proofs/Proofs/Internal/Model/Content.lean) |
| B07 |  | (the second conversion) |  | [`…AudioContent.new_fail_mime_type`](../proofs/Proofs/Internal/Model/Content.lean) |
| B10 | `EmbeddedResource::new` | Exactly the struct with the resource unchanged, `_meta` and annotations `None`. | none | [`…EmbeddedResource.new`](../proofs/Proofs/Internal/Model/Content.lean) |
| B14 | `ToolUseContent::new` | Exactly the struct with the two `into` results as id and name, the input unchanged, `_meta` `None` (H36); nothing is checked (H35). | caller code | [`…ToolUseContent.new`](../proofs/Proofs/Internal/Model/Content.lean) |
| B14 | `ToolUseContent::new` (failing cases) | The first failing `into` conversion, in the order id, name, is the result. | caller code (the earlier conversion succeeds) | [`…ToolUseContent.new_fail_id`](../proofs/Proofs/Internal/Model/Content.lean) |
| B14 |  | (the second conversion) |  | [`…ToolUseContent.new_fail_name`](../proofs/Proofs/Internal/Model/Content.lean) |
| B15 | `ToolResultContent::new` | Exactly the struct with the `into` result as tool-use id, the blocks unchanged, `_meta`, `structured_content` and `is_error` `None`, not `Some(false)` (H36). | caller code | [`…ToolResultContent.new`](../proofs/Proofs/Internal/Model/Content.lean) |
| B15 | `ToolResultContent::new` (failing case) | A failing `into` conversion is the result. | caller code | [`…ToolResultContent.new_fail`](../proofs/Proofs/Internal/Model/Content.lean) |
| B17 | `ContentBlock::text` | `Text` of the B01 struct. | caller code | [`…ContentBlock.text`](../proofs/Proofs/Internal/Model/Content.lean) |
| B17 | `ContentBlock::text` (failing case) | A failing `into` conversion is the result. | caller code | [`…ContentBlock.text_fail`](../proofs/Proofs/Internal/Model/Content.lean) |
| B23 | `ContentBlock::as_text` | `Some(t)` for `Text(t)`, `None` for the other four variants (the reference is not stated). | none | [`…ContentBlock.as_text`](../proofs/Proofs/Internal/Model/Content.lean) |
| B17+B23 | `text(t)`, then `as_text` | `Some` of the B01 struct. | caller code | [`…ContentBlock.as_text_text`](../proofs/Proofs/Internal/Model/Content.lean) |
| B18+B23 | `image(d, m)`, then `as_text` | `None`. | caller code | [`…ContentBlock.as_text_image`](../proofs/Proofs/Internal/Model/Content.lean) |

*Prompt model* — [`Internal/Model/Prompt.lean`](../proofs/Proofs/Internal/Model/Prompt.lean)
(`prompt.rs`). All 14 targets P01–P14 are top-level; this is the one prompt-model composition that
mentions an intermediate public function, B17 `ContentBlock::text` (called by P11
`PromptMessage::new_text` and by B29; its own statements are under "Content model" above): 1
theorem. P10 and P11 are `ORIGINAL`. Keys as in "Prompt model, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| P11 = P10 ∘ B17 | `new_text(r, t)` and `new(r, ContentBlock::text(t))` | The same computation for every `Into` instance and argument, failures included. | none | [`Theorems.prompt.PromptMessage.new_text_eq_new_contentBlock_text`](../proofs/Proofs/Internal/Model/Prompt.lean) |

*MRTR model* — [`Internal/Model/Mrtr.lean`](../proofs/Proofs/Internal/Model/Mrtr.lean) (`mrtr.rs`).
Called by: V11 `InputRequiredResult::new` by V12 `from_input_requests` (line 305) and V13
`from_request_state` (line 310); since the `handler/server` cycle (decision HSS2, 2026-12-08) V01
`From<CallToolResult> for CallToolResponse` by HS06, HS10 and HS15, V02 `From<InputRequiredResult>
for CallToolResponse` by HS07, V05 `From<GetPromptResult> for GetPromptResponse` by HS11 and HS13,
V06 `From<InputRequiredResult> for GetPromptResponse` by HS12. With the two compositions that
mention V11 and the four `ServerResult` compositions that mention V01, V02, V05, V06: 11 theorems (3
when signed off). All are `ORIGINAL`. Keys as in "MRTR model, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| V11 | `InputRequiredResult::new` | Exactly the struct with `result_type` `INPUT_REQUIRED` (R5), both options unchanged and `_meta` `None`; nothing checks that one of them is `Some`, so `new(None, None)` violates the type's documented invariant (H40), and the doc says "both" (H41). | none | [`Theorems.mrtr.InputRequiredResult.new`](../proofs/Proofs/Internal/Model/Mrtr.lean) |
| V12 = V11 | `from_input_requests(m)` and `new(Some(m), None)` | The same computation for every argument (definitional). | none | [`…InputRequiredResult.from_input_requests_eq_new`](../proofs/Proofs/Internal/Model/Mrtr.lean) |
| V13 = V11 ∘ `into` | `from_request_state(s)` and `new(None, Some(s.into()))` | The same computation for every `Into` instance and argument, failures and a diverging conversion included (definitional). | none | [`…InputRequiredResult.from_request_state_eq_new`](../proofs/Proofs/Internal/Model/Mrtr.lean) |
| V01 | `From<CallToolResult> for CallToolResponse` | `Complete(r)`, the payload unchanged (its `result_type` not checked, R7). | none | [`Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from`](../proofs/Proofs/Internal/Model/Mrtr.lean) |
| V02 | `From<InputRequiredResult> for CallToolResponse` | `InputRequired(r)`, the payload unchanged (R7). | none | [`…CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from`](../proofs/Proofs/Internal/Model/Mrtr.lean) |
| V05 | `From<GetPromptResult> for GetPromptResponse` | `Complete(r)`, the payload unchanged (R7). | none | [`…GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from`](../proofs/Proofs/Internal/Model/Mrtr.lean) |
| V06 | `From<InputRequiredResult> for GetPromptResponse` | `InputRequired(r)`, the payload unchanged (R7). | none | [`…GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from`](../proofs/Proofs/Internal/Model/Mrtr.lean) |
| V03 ∘ V01 | `ServerResult::from(CallToolResponse::from(r))`, `r` a `CallToolResult` | `ServerResult::CallToolResult(r)`. | none | [`…ServerResult.from_callToolResponse_from_callToolResult`](../proofs/Proofs/Internal/Model/Mrtr.lean) |
| V03 ∘ V02 | the same, `r` an `InputRequiredResult` | `ServerResult::InputRequiredResult(r)`, the same value as V07 ∘ V06 and V10 ∘ V09 (R6). | none | [`…ServerResult.from_callToolResponse_from_inputRequiredResult`](../proofs/Proofs/Internal/Model/Mrtr.lean) |
| V07 ∘ V05 | `ServerResult::from(GetPromptResponse::from(r))`, `r` a `GetPromptResult` | `ServerResult::GetPromptResult(r)`. | none | [`…ServerResult.from_getPromptResponse_from_getPromptResult`](../proofs/Proofs/Internal/Model/Mrtr.lean) |
| V07 ∘ V06 | the same, `r` an `InputRequiredResult` | `ServerResult::InputRequiredResult(r)` (R6). | none | [`…ServerResult.from_getPromptResponse_from_inputRequiredResult`](../proofs/Proofs/Internal/Model/Mrtr.lean) |

*Capability builders* —
[`Internal/Model/Capabilities.lean`](../proofs/Proofs/Internal/Model/Capabilities.lean)
(`capabilities.rs`). Called by: J10 `ServerCapabilitiesBuilder::build` by J11
`From<ServerCapabilitiesBuilder<S>> for ServerCapabilities` and J32
`ClientCapabilitiesBuilder::build` by J33 (`builder!` line 304). With the 12 compositions, which all
mention J10 or J32: 14 theorems. J10, J32 are `ORIGINAL`; the compositions through J30, J44 are
about the copy with translation patch 14. Keys as in "Capability builders, top-level public API"
above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| J10 | `ServerCapabilitiesBuilder::build` | The seven fields moved unchanged into `ServerCapabilities`, for every state `S`: the state is not checked (H43). | none | [`Theorems.capabilities.ServerCapabilitiesBuilder.build`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J32 | `ClientCapabilitiesBuilder::build` | The five fields moved unchanged into `ClientCapabilities`, for every state `S` (H43). | none | [`…ClientCapabilitiesBuilder.build`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J11 = J10 | `ServerCapabilities::from(b)` and `b.build()` | The same computation, for every state `S`. | none | [`…ServerCapabilities.from_eq_build`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J33 = J32 | `ClientCapabilities::from(b)` and `b.build()` | The same computation, for every state `S`. | none | [`…ClientCapabilities.from_eq_build`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J10 ∘ J09 | `ServerCapabilities::builder().build()` | `ok` of the capabilities with every field `None`. | none | [`…ServerCapabilities.builder_build`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J32 ∘ J31 | `ClientCapabilities::builder().build()` | `ok` of the capabilities with every field `None`. | none | [`…ClientCapabilities.builder_build`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| doc example | server doc example (lines 212–218): `builder().enable_experimental().enable_prompts().enable_resources().enable_tools().enable_tool_list_changed().build()` | `ok` of the capabilities with the empty `experimental` map, `prompts` and `resources` with every flag `None`, `tools` with `list_changed: Some(true)`, the other fields `None`. | none | [`…ServerCapabilities.builder_doc_example`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| doc example | client doc example (lines 171–173): `builder().enable_experimental().build()` | `ok` of the capabilities with the empty `experimental` map, every other field `None`. | none | [`…ClientCapabilities.builder_doc_example`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J08 ∘ J10 ∘ J30 | `b.enable_tasks().build().supports_tasks()`, any server builder `b` | `ok true`, whatever the state and the other fields. | sorted map (on `b.extensions`) | [`…ServerCapabilitiesBuilder.enable_tasks_build_supports_tasks`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J07 ∘ J32 ∘ J44 | the same, any client builder `b` | `ok true`. | sorted map (on `b.extensions`) | [`…ClientCapabilitiesBuilder.enable_tasks_build_supports_tasks`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J08 ∘ J10 ∘ J30 ∘ J09 | `ServerCapabilities::builder().enable_tasks().build().supports_tasks()` | `ok true` (upstream test `test_tasks_extension_capability`). | none | [`…ServerCapabilities.builder_enable_tasks_supports_tasks`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J07 ∘ J32 ∘ J44 ∘ J31 | the same, client | `ok true`. | none | [`…ClientCapabilities.builder_enable_tasks_supports_tasks`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J08 ∘ J10 ∘ J14 ∘ J30 ∘ J09 | `ServerCapabilities::builder().enable_tasks().enable_extensions().build().supports_tasks()` | `ok false`: `enable_extensions` is still callable after `enable_tasks` and replaces the map holding the tasks key (H45). | none | [`…ServerCapabilities.builder_enable_tasks_enable_extensions_supports_tasks`](../proofs/Proofs/Internal/Model/Capabilities.lean) |
| J07 ∘ J32 ∘ J36 ∘ J44 ∘ J31 | the same, client | `ok false` (H45). | none | [`…ClientCapabilities.builder_enable_tasks_enable_extensions_supports_tasks`](../proofs/Proofs/Internal/Model/Capabilities.lean) |

*Completion API* — [`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean) (`model.rs`).
Called by: F07 `CompletionInfo::new` by F08 `with_all_values` (line 3620) and F09
`with_pagination` (line 3634); F14 `CompleteResult::new` by F13 `Default for CompleteResult` (line
3689). With the two F07 boundary statements and the composition `new_validate`, which mention F07:
5 theorems. F07 is about the copy with translation patch 15 (`patch-15`), F14 about the unmodified
source (`ORIGINAL`). Keys as in "Completion API, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| F07 | `CompletionInfo::new` | At most 100 values: `Ok { values, total: None, has_more: None }`; more: `Err("Too many completion values: <n> (max: 100)")`, `n` the number of values in decimal. `patch-15`. | none | [`Theorems.model.CompletionInfo.new`](../proofs/Proofs/Internal/Model.lean) |
| F07 | (at 100, 101 values) | `Ok { values, total: None, has_more: None }` (the largest accepted length); at 101, `Err("Too many completion values: 101 (max: 100)")`. | length | [`…CompletionInfo.new_of_length_eq_100`](../proofs/Proofs/Internal/Model.lean), [`…_101`](../proofs/Proofs/Internal/Model.lean) |
| F14 | `CompleteResult::new` | Exactly `{ result_type: Some(ResultType::COMPLETE), completion, meta: None }`, the completion unchanged and not validated (R11); the result-type text is `"complete"`. | none | [`…CompleteResult.new`](../proofs/Proofs/Internal/Model.lean) |
| F12 ∘ F07 | `CompletionInfo::new(v)?.validate()` | `Ok(())` for every `Ok` of F07. | successful call | [`…CompletionInfo.new_validate`](../proofs/Proofs/Internal/Model.lean) |

*Initialization and discovery API* — [`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean)
(`model.rs`). Called by: I01 `Default for ProtocolVersion` by I05 `InitializeRequestParams::new`,
I07 `InitializeResult::new` and the `Default` impls I23, I24; I02 `ProtocolVersion::as_str` by I03,
I04 and the patch-only I04b (and by the `meta.rs` targets Y15, Y22 and the patch-only HS04d); I03
`ProtocolVersion::has_initialize` by HS04 `negotiate_protocol_version` and its patch-only helpers
HS04a, HS04d (since the `handler/server` cycle, decision HSS2, 2026-12-08); I16
`DiscoverResult::server_info` by I22 `ServerPeerInfo::from_discover_result`; I17
`DiscoverResult::set_server_info` by I18 `with_server_info` and I19 `from_server_info`; I31
`Implementation::from_build_env` by I07, I23, I24 and I29. With the failure companions of I02, I03
and I16, the corollary of I16 under "every key fits", the composition I16 ∘ I17, which mentions only
intermediate functions, the composition I16 ∘ I18, which mentions I16 (decision MHD9a, 2026-12-05),
and the compositions `has_initialize_of_le` and `mapM_has_initialize_known_versions`, which mention
I03 (decision HSS2): 14 theorems (20 with the private and patch-only statements of the
initialization API below). I16 and I17 are about the copy with translation patch 17 (`patch-17`,
through the private helpers), I01, I02, I03 and I31 about the unmodified source (`ORIGINAL`). Keys
as in "Initialization and discovery API, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| I01 | `Default for ProtocolVersion` | `V_2026_07_28` (`LATEST`), the text `"2026-07-28"`, a version without the handshake (IR4, H49). | none | [`Theorems.model.ProtocolVersion.Insts.CoreDefaultDefault.default`](../proofs/Proofs/Internal/Model.lean) |
| I02 | `ProtocolVersion::as_str` | The UTF-8 bytes of the version's text (borrowed, or the owned `String` borrowed). | (P) | [`…ProtocolVersion.as_str`](../proofs/Proofs/Internal/Model.lean) |
| I02 | (owned text too long, Lean only) | `maximumSizeExceeded` for an owned text over `usize::MAX` bytes (no Rust `String`). | negation of (P) | [`…ProtocolVersion.as_str_fail`](../proofs/Proofs/Internal/Model.lean) |
| I03 | `ProtocolVersion::has_initialize` | `true` exactly when the UTF-8 bytes of the text are below those of `"2026-07-28"`: a byte comparison for every string, not a date comparison (IR1). | (P) | [`Theorems.model.ProtocolVersion.has_initialize`](../proofs/Proofs/Internal/Model.lean) |
| I03 | (owned text too long, Lean only) | `maximumSizeExceeded` for an owned text over `usize::MAX` bytes (no Rust `String`). | negation of (P) | [`…ProtocolVersion.has_initialize_fail`](../proofs/Proofs/Internal/Model.lean) |
| I16 | `DiscoverResult::server_info` | `None` without `_meta` or without the key `"io.modelcontextprotocol/serverInfo"`, else `decodeImplementationOwned` of the stored value, unopened; an undecodable value also gives `None` (IR5). `patch-17`. | (K) | [`…DiscoverResult.server_info`](../proofs/Proofs/Internal/Model.lean) |
| I16 | (a reached key too long, Lean only) | `maximumSizeExceeded`. | negation of (K) | [`…DiscoverResult.server_info_fail`](../proofs/Proofs/Internal/Model.lean) |
| I16 | (every key fits) | As I16. | (KF) | [`…DiscoverResult.server_info_of_keys_fit`](../proofs/Proofs/Internal/Model.lean) |
| I17 | `DiscoverResult::set_server_info` | `_meta` created if absent, the key set to `encodeImplementation info` (`Inserted`: an earlier value replaced, the other keys unchanged), the other fields unchanged. `patch-17`. | none | [`…DiscoverResult.set_server_info`](../proofs/Proofs/Internal/Model.lean) |
| I31 | `Implementation::from_build_env` | `{ name: "rmcp", version: "3.10.0" }` with the optional fields `None`: the SDK's own `env!` values, never the application's (IR3, H48). | none | [`…Implementation.from_build_env`](../proofs/Proofs/Internal/Model.lean) |
| I16 ∘ I17 | `set_server_info(info)`, then `server_info()` | `decodeImplementationOwned (encodeImplementation info)`, unopened (IR8). | (KF) | [`…DiscoverResult.server_info_set_server_info`](../proofs/Proofs/Internal/Model.lean) |
| I16 ∘ I18 | `with_server_info(info)`, then `server_info()`, for an `info` that round-trips | `Some(info)` (IR8). | (KF), (RT) | [`…DiscoverResult.server_info_with_server_info_of_decode_encode`](../proofs/Proofs/Internal/Model.lean) |
| I03 | monotone | `a ≤ b` (bytes) and `b` has the handshake: `a` has it. | (P), successful call | [`…ProtocolVersion.has_initialize_of_le`](../proofs/Proofs/Internal/Model.lean) |
| I03 | the five known versions | `[true, true, true, true, false]`. | none | [`…ProtocolVersion.mapM_has_initialize_known_versions`](../proofs/Proofs/Internal/Model.lean) |

*Sampling API* — [`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean) (`model.rs`). Called
by: O05 `SamplingContent::iter` by the helpers `validate_message`, `push_tool_use_ids` and
`take_tool_result_ids` of O34; O11 `SamplingMessageContentBlock::text` by O16, O17, O21 and O22; O12
`tool_use` by O19; O13 `tool_result` by O18; O14 `SamplingMessage::new` by O16–O19; O23
`TryFrom<ContentBlock> for SamplingMessageContentBlock` by O24; O35 `ModelPreferences::new` by O40.
With the failure companions of O11, O12 (two), O13 and O14 and the composition
`ModelPreferences.default_eq_new`, which mentions the intermediate O35: 13 theorems. O05 is about
the copy with translation patch 18 (`patch-18`, hunk E1), the other six about the unmodified source
(`ORIGINAL`). Keys as in "Sampling API, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| O05 | `SamplingContent::iter` | The items as a `vec::IntoIter`: `[x]` for `Single(x)`, `v` for `Multiple(v)`, nothing for the default (OR11). `patch-18`. | none | [`Theorems.model.SamplingContent.iter`](../proofs/Proofs/Internal/Model.lean) |
| O11 | `SamplingMessageContentBlock::text` | `Text { text, None, None }` with the converted text; a failing `into` is the outcome (`_fail`). | caller code | [`…SamplingMessageContentBlock.text`](../proofs/Proofs/Internal/Model.lean), [`…_fail`](../proofs/Proofs/Internal/Model.lean) |
| O12 | `SamplingMessageContentBlock::tool_use` | `ToolUse` of B14's struct: the converted `id` and `name`, the `input` given, `meta` `None`; the first failing `into`, `id` before `name`, is the outcome. | caller code | [`…SamplingMessageContentBlock.tool_use`](../proofs/Proofs/Internal/Model.lean), [`…_fail_id`](../proofs/Proofs/Internal/Model.lean), [`…_fail_name`](../proofs/Proofs/Internal/Model.lean) |
| O13 | `SamplingMessageContentBlock::tool_result` | `ToolResult` of B15's struct: the converted `tool_use_id`, the `content` given, the other fields `None`; `_fail` as O11. | caller code | [`…SamplingMessageContentBlock.tool_result`](../proofs/Proofs/Internal/Model.lean), [`…_fail`](../proofs/Proofs/Internal/Model.lean) |
| O14 | `SamplingMessage::new` | `{ role, content: Single(block), meta: None }` with the block the caller's `Into<SamplingMessageContentBlock>` returns (the SDK's callers pass the identity); `_fail` as O11. | caller code | [`…SamplingMessage.new`](../proofs/Proofs/Internal/Model.lean), [`…_fail`](../proofs/Proofs/Internal/Model.lean) |
| O23 | `TryFrom<ContentBlock> for SamplingMessageContentBlock` | `Text`, `Image`, `Audio` moved unchanged, with their `meta` and annotations; `Resource` gives `Err("Resource content is not supported in sampling messages")`, `ResourceLink` `Err("ResourceLink content is not supported in sampling messages")`; nothing converts to `ToolUse` or `ToolResult` (OR9). | none | [`…SamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from`](../proofs/Proofs/Internal/Model.lean) |
| O35 | `ModelPreferences::new` | Every field `None`. | none | [`…ModelPreferences.new`](../proofs/Proofs/Internal/Model.lean) |
| O40 = O35 | `ModelPreferences::default()` | `ModelPreferences::new()` (axioms `propext`, `Quot.sound`). | none | [`…ModelPreferences.default_eq_new`](../proofs/Proofs/Internal/Model.lean) |

*Tool-call API* — [`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean) (`model.rs`). Called
by: D03 `CallToolResult::error` by HS15 `into_tool_argument_error` (`handler/server/router/tool.rs`
line 152), since the `handler/server` cycle (decision HSS2, 2026-12-08). With the composition D07 ∘
D03, which mentions it: 2 theorems, top-level when signed off (decision DS1) and moved here
unchanged. D03 is `ORIGINAL`; D07 is about the copy with translation patch 19. Keys as in "Tool-call
API, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| D03 | `CallToolResult::error` | As D02 with `is_error: Some(true)` (DR6). | none | [`Theorems.model.CallToolResult.error`](../proofs/Proofs/Internal/Model.lean) |
| D07 ∘ D03 | `error(c).into_typed()` | As for `success(c)`: the error flag is ignored (DR3, bug H55). | (S) for `c` | [`…CallToolResult.into_typed_error`](../proofs/Proofs/Internal/Model.lean) |

*Request/notification parameter builders* —
[`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean) (`model.rs`). Called by: RP06
`ListResourcesResult::with_all_items` by RP05, RP10 `ListResourceTemplatesResult::with_all_items` by
RP09 and RP33 `ListPromptsResult::with_all_items` by RP32 (the `Default` impls of
`paginated_result!`); RP23 `SubscriptionsListenResultMeta::new` (`patch-20`) and RP28
`SubscriptionsListenResult::new` by RP29 `SubscriptionsListenResult::complete`; RP32 `Default for
ListPromptsResult` by RT02 `list_prompts_result` (`handler/server/router.rs`, patch 24; since
decision RTD7, 2026-12-13). With the failure companion of RP23 and the five compositions that
mention these functions (decision MHD9a, 2026-12-05: the three `default_eq_with_all_items`,
`complete_eq_new` and `subscription_id_new`): 12 theorems. RP06, RP10, RP28, RP32, RP33 are
`ORIGINAL`. Keys as in "Request/notification parameter builders, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| RP06 | `ListResourcesResult::with_all_items` | `{Some(COMPLETE), None, None, None, None, items}` (RPR4, bug H58). | none | [`Theorems.model.ListResourcesResult.with_all_items`](../proofs/Proofs/Internal/Model.lean) |
| RP10 | `ListResourceTemplatesResult::with_all_items` | As RP06 (RPR4, bug H58). | none | [`…ListResourceTemplatesResult.with_all_items`](../proofs/Proofs/Internal/Model.lean) |
| RP23 | `SubscriptionsListenResultMeta::new` (patch 20) | The one entry subscription-id key ↦ the id's JSON value (RPR7). | (U); `_fail`: (Ū) | [`…SubscriptionsListenResultMeta.new`](../proofs/Proofs/Internal/Model.lean), [`…SubscriptionsListenResultMeta.new_fail`](../proofs/Proofs/Internal/Model.lean) |
| RP28 | `SubscriptionsListenResult::new` | `{COMPLETE, meta}` (RPR10, bug H60). | none | [`…SubscriptionsListenResult.new`](../proofs/Proofs/Internal/Model.lean) |
| RP32 | `Default for ListPromptsResult` | `{Some(COMPLETE), None, None, None, None, []}` (RPR3; RPR4, bug H58). | none | [`…ListPromptsResult.Insts.CoreDefaultDefault.default`](../proofs/Proofs/Internal/Model.lean) |
| RP33 | `ListPromptsResult::with_all_items` | As RP06 (RPR4, bug H58). | none | [`…ListPromptsResult.with_all_items`](../proofs/Proofs/Internal/Model.lean) |
| RP05 = RP06 | `ListResourcesResult::default()` | `= with_all_items(Vec::new())` (RPR3). | none | [`…ListResourcesResult.default_eq_with_all_items`](../proofs/Proofs/Internal/Model.lean) |
| RP09 = RP10 | `ListResourceTemplatesResult::default()` | `= with_all_items(Vec::new())` (RPR3). | none | [`…ListResourceTemplatesResult.default_eq_with_all_items`](../proofs/Proofs/Internal/Model.lean) |
| RP32 = RP33 | `ListPromptsResult::default()` | `= with_all_items(Vec::new())` (RPR3). | none | [`…ListPromptsResult.default_eq_with_all_items`](../proofs/Proofs/Internal/Model.lean) |
| RP29 = RP28 ∘ RP23 | `complete(id)` | `= new(SubscriptionsListenResultMeta::new(id))`. | none | [`…SubscriptionsListenResult.complete_eq_new`](../proofs/Proofs/Internal/Model.lean) |
| RP24 ∘ RP23 | `SubscriptionsListenResultMeta::new(id).subscription_id()` | `Some(id)`. | (U) | [`…SubscriptionsListenResultMeta.subscription_id_new`](../proofs/Proofs/Internal/Model.lean) |

*Second half of `model.rs`* — [`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean)
(`model.rs`). Called by: MH11 `ListToolsResult::with_all_items` by MH10 and MH24
`ListSkillsResult::with_all_items` by MH23 (the `Default` impls of `paginated_result!`); MH15
`GetPromptResult::new` by MH14 `Default for GetPromptResult`; MH20
`TaskStatusNotificationParams::new` by MH22 `From<DetailedTask> for TaskStatusNotificationParams`;
MH10 `Default for ListToolsResult` by RT01 `list_tools_result` (`handler/server/router.rs`, patch
24; since decision RTD7, 2026-12-13). With the four identities that mention them (decision MHD9) and
the composition MH37 ∘ MH10, which names MH10 (decision RTD7): 10 theorems. All five are `ORIGINAL`.
Keys as in "Second half of `model.rs`, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| MH10 | `Default for ListToolsResult` | `{Some(COMPLETE), None, None, None, None, []}` (MHR4, bug H58, MHR11). | none | [`Theorems.model.ListToolsResult.Insts.CoreDefaultDefault.default`](../proofs/Proofs/Internal/Model.lean) |
| MH11 | `ListToolsResult::with_all_items` | `{Some(COMPLETE), None, None, None, None, items}` (MHR4, bug H58). | none | [`…ListToolsResult.with_all_items`](../proofs/Proofs/Internal/Model.lean) |
| MH15 | `GetPromptResult::new` | `{Some(COMPLETE), None, messages, None}`. | none | [`…GetPromptResult.new`](../proofs/Proofs/Internal/Model.lean) |
| MH20 | `TaskStatusNotificationParams::new` | `{None, task}`. | none | [`…TaskStatusNotificationParams.new`](../proofs/Proofs/Internal/Model.lean) |
| MH24 | `ListSkillsResult::with_all_items` | As MH11 (MHR4, bug H58). | none | [`…ListSkillsResult.with_all_items`](../proofs/Proofs/Internal/Model.lean) |
| MH10 = MH11 | `ListToolsResult::default()` | `= with_all_items(Vec::new())` (MHR11). | none | [`…ListToolsResult.default_eq_with_all_items`](../proofs/Proofs/Internal/Model.lean) |
| MH14 = MH15 | `GetPromptResult::default()` | `= new(Vec::new())` (MHR11). | none | [`…GetPromptResult.default_eq_new`](../proofs/Proofs/Internal/Model.lean) |
| MH22 = MH20 | `TaskStatusNotificationParams::from(task)` | `= new(task)`. | none | [`…TaskStatusNotificationParams.from_eq_new`](../proofs/Proofs/Internal/Model.lean) |
| MH23 = MH24 | `ListSkillsResult::default()` | `= with_all_items(Vec::new())` (MHR11). | none | [`…ListSkillsResult.default_eq_with_all_items`](../proofs/Proofs/Internal/Model.lean) |
| MH37 ∘ MH10 | `ListToolsResult(default())`, then fill | `ttl_ms: Some(0)`, `cache_scope: Some(Private)`, the rest as MH10 (MHR4, bug H58). | none | [`…ServerResult.fill_missing_cache_hints_listToolsResult_default`](../proofs/Proofs/Internal/Model.lean) |

*`Annotations` builders* —
[`Internal/Model/Annotated.lean`](../proofs/Proofs/Internal/Model/Annotated.lean) (`annotated.rs`).
Called by: AN03 `Annotations::with_timestamp` by AN04 `with_timestamp_now` (upstream line 66). With
the two compositions that name it (decision MHD9): 3 theorems. AN03 is `ORIGINAL`. Keys as in
"`Annotations` builders, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| AN03 | `Annotations::with_timestamp` | `last_modified := Some(rfc3339 ts.dtUtc 0)`, every other field unchanged; the text is the opaque `rfc3339`, of which nothing is stated (ANR4, bug H66; ANR5, ANR7). | none | [`Theorems.annotated.Annotations.with_timestamp`](../proofs/Proofs/Internal/Model/Annotated.lean) |
| AN03 ∘ AN03 | `with_timestamp(a).with_timestamp(b)` | `last_modified := Some(rfc3339 b.dtUtc 0)` (ANR5). | none | [`…Annotations.with_timestamp_with_timestamp`](../proofs/Proofs/Internal/Model/Annotated.lean) |
| AN05 then AN03 | `Annotations::default().with_timestamp(ts)` | `{None, None, Some(rfc3339 ts.dtUtc 0)}`. | none | [`…Annotations.with_timestamp_default`](../proofs/Proofs/Internal/Model/Annotated.lean) |

*`handler/server` code* — [`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean)
(`model.rs`). Called by: HS05 `ErrorData::unsupported_protocol_version` by HS04
`negotiate_protocol_version` (patched `service/server.rs` line 489). 1 theorem. HS05 is about the
copy with translation patch 22 (`patch-22`). Signed off with the `handler/server` code on 2026-12-08
(decision HSS1). No-content rule (HSD3, HSD8): the data is the opaque
`unsupportedProtocolVersionData`, unopened, so the echo of the requested version (HSR6, bug H71)
rests on Rust evidence (patch-02 test `hs_unsupported_protocol_version`). Six further intermediate
functions are indexed with the other statements of their files: HS01 `validate_and_warn_tool_name`
(called by TRR03 `ToolRouter::add_route`; intermediate since decision TRRD11) under
"`handler/server` and version negotiation, …" below, TRR02 `Default for ToolRouter`, TRR03
`add_route` and TRR04 `merge` under "`ToolRouter` registration and visibility, intermediate and
private (patch 25)" below, and PRR03 `PromptRouter::add_route` and PRR04 `PromptRouter::merge` under
"`PromptRouter` registration, intermediate (patch 26)" below.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
|---|---|---|---|---|
| HS05 | `ErrorData::unsupported_protocol_version` | `{-32022, "Unsupported protocol version", Some(unsupportedProtocolVersionData requested supported)}` (HSR6, bug H71). `patch-22`. | none | [`Theorems.model.ErrorData.unsupported_protocol_version`](../proofs/Proofs/Internal/Model.lean) |

**Model, crate-internal** — [`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean)
(`model.rs`, `pub(crate)`).

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| M06 | `NumberOrString::numeric_string_value` | `None` for a numeric id; for a string id, the value that `Defs.parseI64` (the `i64::from_str` grammar: optional `+`/`-`, one or more ASCII digits, `i64` range) gives its bytes, `None` if rejected. | none | [`Theorems.model.NumberOrString.numeric_string_value`](../proofs/Proofs/Internal/Model.lean) | matching responses to pending requests in the service loop (`remove_pending_request`) and in the streamable HTTP client |
| M07 | `NumberOrString::matches_response_id` | `true` exactly when the ids are equal, or `self` is `Number(n)` and the response id is a string that `Defs.parseI64` reads as `n`. | none | [`Theorems.model.NumberOrString.matches_response_id`](../proofs/Proofs/Internal/Model.lean) | the client's check of the `initialize` response id |

**Subscription filter, private and patch-only (patch 16)** —
[`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean) (`model.rs`; the private associated
function `SubscriptionFilter::accepted_uris` that hunk S1 of
[`../trusted/patches/16-subscriptions.patch`](../trusted/patches/16-subscriptions.patch) adds,
patched lines 2302–2310; not upstream API; linkage `patch-16`). Signed off with the subscription
filter API on 2026-12-02 (decision ZS1); keys as in "Subscription filter API, top-level public API"
above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| Z03a | `SubscriptionFilter::accepted_uris` | The URIs of `requested` that `accepted` contains, in `requested`'s order and with its duplicates (string equality); never fails. `patch-16`. | none | [`Theorems.model.SubscriptionFilter.accepted_uris`](../proofs/Proofs/Internal/Model.lean) | Z03 `SubscriptionFilter::intersection` (patched copy) |

**Initialization and discovery, private and patch-only (patch 17)** —
[`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean) (`model.rs`; the patch-only private
associated functions `ProtocolVersion::{count_known_up_to, known_at_most}` that hunk K1 of
[`../trusted/patches/17-initialization.patch`](../trusted/patches/17-initialization.patch) adds,
patched lines 274–284, not upstream API; the private upstream `server_info_from_meta` and
`set_server_info_on_meta`, upstream lines 1497–1506, whose serde calls hunks D1 and D2 move into
`prim`; linkage `patch-17`). Signed off with the initialization and discovery API on 2026-12-02
(decision IS1); keys as in "Initialization and discovery API, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| I04a | `ProtocolVersion::count_known_up_to` | The number of known texts whose bytes are `≤` the bytes `max` (any bytes); the loop stops at the first text above `max` or after five. `patch-17`. | none | [`Theorems.model.ProtocolVersion.count_known_up_to`](../proofs/Proofs/Internal/Model.lean) | I04 `ProtocolVersion::known_up_to` (patched copy) |
| I04b | `ProtocolVersion::known_at_most` | `true` exactly when `index < 5` and the `index`-th known text is `≤ max` (the index checked first). `patch-17`. | none | [`…ProtocolVersion.known_at_most`](../proofs/Proofs/Internal/Model.lean) | I04a |
| I16a | `server_info_from_meta` | `None` without the key, else `decodeImplementationOwned` of the stored value, unopened (IR5). `patch-17`. | (K) | [`…server_info_from_meta`](../proofs/Proofs/Internal/Model.lean) | I16, RP26 `SubscriptionsListenResultMeta::server_info` |
| I16a | (a reached key too long, Lean only) | `maximumSizeExceeded`. | negation of (K) | [`…server_info_from_meta_fail`](../proofs/Proofs/Internal/Model.lean) | — |
| I16a | (every key fits) | As I16a. | (KF) | [`…server_info_from_meta_of_keys_fit`](../proofs/Proofs/Internal/Model.lean) | — |
| I17a | `set_server_info_on_meta` | The key set to `encodeImplementation info` (`Inserted`); the `expect` never panics. `patch-17`. | none | [`…set_server_info_on_meta`](../proofs/Proofs/Internal/Model.lean) | I17, RP27 `SubscriptionsListenResultMeta::set_server_info` |

**Sampling, private and patch-only (patch 18)** —
[`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean) (`model.rs`; the private upstream
`CreateMessageRequestParams::validate_tool_use_result_balance`, upstream lines 3350–3380, whose
loops hunk V2 moves into helpers, and the patch-only private associated functions
`validate_messages`, `validate_message` (hunk V1, patched lines 3376–3427) and `collect_pending`,
`push_tool_use_ids`, `take_tool_result_ids` (hunk V2, patched lines 3429–3465) that
[`../trusted/patches/18-sampling.patch`](../trusted/patches/18-sampling.patch) adds, not upstream
API; linkage `patch-18`). Signed off with the sampling API on 2026-12-03 (decision OS1); keys as in
"Sampling API, top-level public API" above, with **(B)** (`Defs.Sampling.BalanceFits`: the
balance part of (V)), **(C)** (O34d: the same from the given pending ids), **(T)** (O34f: the
unmatched text fits) and **(E)** (O34e: the pending ids and the message's ToolUse ids fit in
`usize::MAX` entries); **(B̄)**, **(C̄)**, **(T̄)**, **(Ē)** their violations, one `_fail` companion
per way.

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| O34a | `validate_tool_use_result_balance` | `Defs.Sampling.balanceResult self.messages`: the unmatched error (id verbatim) for the first ToolResult whose id is not pending, else the unbalanced error listing the ids left pending in `Debug` form, else `Ok(())` (OR4, H52). `patch-18`. | (B) | [`Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance`](../proofs/Proofs/Internal/Model.lean) | O34 `validate` |
| O34a | (outside (B)) | As the four `_fail` companions of O34. | (B̄), one case each | [`…validate_tool_use_result_balance_fail_pending`](../proofs/Proofs/Internal/Model.lean), [`…_fail_unmatched_id`](../proofs/Proofs/Internal/Model.lean), [`…_fail_unmatched_message`](../proofs/Proofs/Internal/Model.lean), [`…_fail_unbalanced_message`](../proofs/Proofs/Internal/Model.lean) | — |
| O34b | `validate_messages` | `Defs.Sampling.messagesError`: the first message's error, in order, else `Ok(())`. `patch-18`. | none | [`…CreateMessageRequestParams.validate_messages`](../proofs/Proofs/Internal/Model.lean) | O34 |
| O34c | `validate_message` | `Defs.Sampling.messageError`: the first item's role error, else the mixing error (a ToolResult with any other item), else `Ok(())`. `patch-18`. | none | [`…CreateMessageRequestParams.validate_message`](../proofs/Proofs/Internal/Model.lean) | O34b |
| O34d | `collect_pending` | `Defs.Sampling.collectPending`: the ids left pending, or the first unmatched id with the pending ids at that point; assistant messages push, user messages take (OR6). `patch-18`. | (C) | [`…CreateMessageRequestParams.collect_pending`](../proofs/Proofs/Internal/Model.lean) | O34a |
| O34d | (outside (C)) | `maximumSizeExceeded` (pending vector), `maximumSizeExceeded` (id over `usize::MAX` bytes), `panic` (text over `isize::MAX` bytes). | (C̄), one case each | [`…collect_pending_fail_pending`](../proofs/Proofs/Internal/Model.lean), [`…_fail_unmatched_id`](../proofs/Proofs/Internal/Model.lean), [`…_fail_unmatched_message`](../proofs/Proofs/Internal/Model.lean) | — |
| O34e | `push_tool_use_ids` | The message's ToolUse ids appended in order; `maximumSizeExceeded` past `usize::MAX` entries (`_fail`). `patch-18`. | (E); `_fail`: (Ē) | [`…CreateMessageRequestParams.push_tool_use_ids`](../proofs/Proofs/Internal/Model.lean), [`…_fail`](../proofs/Proofs/Internal/Model.lean) | O34d |
| O34f | `take_tool_result_ids` | `Defs.Sampling.takeToolResults`: each ToolResult id must be pending (else the unmatched error) and removes every pending copy of it (`retain`; OR1, H51). `patch-18`. | (T) | [`…CreateMessageRequestParams.take_tool_result_ids`](../proofs/Proofs/Internal/Model.lean) | O34d |
| O34f | (outside (T)) | `maximumSizeExceeded` (id over `usize::MAX` bytes), `panic` (text over `isize::MAX` bytes). | (T̄), one case each | [`…take_tool_result_ids_fail_unmatched_id`](../proofs/Proofs/Internal/Model.lean), [`…_fail_unmatched_message`](../proofs/Proofs/Internal/Model.lean) | — |

**Second half of `model.rs`, private wire type** —
[`Internal/Model.lean`](../proofs/Proofs/Internal/Model.lean) (`model.rs`; the trait impl
`TryFrom<ElicitRequestParamsWire> for ElicitRequestParams`, upstream lines 3954–3982, whose source
type `ElicitRequestParamsWire` is a private enum, line 3925: outside the module `model` the impl is
not callable; private-function rule, decision MHD10, precedent Q08/Q09; linkage `ORIGINAL`). Signed
off with the second half of `model.rs` on 2026-12-05 (decision MHS1); keys as in "Second half of
`model.rs`, top-level public API" above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| MH06 | `TryFrom<ElicitRequestParamsWire> for ElicitRequestParams` | Always `Ok`: `Form` and the mode-less `LegacyForm` give `FormElicitationParams`, `Url` gives `UrlElicitationParams`, every field moved unchanged (`url`, `elicitation_id` unchecked; MHR6). | none | [`Theorems.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from`](../proofs/Proofs/Internal/Model.lean) | the derived `Deserialize` of `ElicitRequestParams` (`#[serde(try_from = "ElicitRequestParamsWire")]`, line 4016; not a target) |
| MH06 | `LegacyForm` = `Form` | The same computation (MHR6). | none | [`…try_from_legacyForm`](../proofs/Proofs/Internal/Model.lean) | — |

**`handler/server` and version negotiation, intermediate (HS01), private, crate-internal and
patch-only (patch 22)** —
[`Internal/Handler/Server/ToolNameValidation.lean`](../proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean)
(HS03, HS02, HS01), [`Internal/Service/Server.lean`](../proofs/Proofs/Internal/Service/Server.lean)
(in Rust source order of the patched copy: HS04 line 478, HS04a 528, HS04b 544, HS04c 551, HS04d
565),
[`Internal/Handler/Server/Router/Tool.lean`](../proofs/Proofs/Internal/Handler/Server/Router/Tool.lean)
(HS15); rows below in that order. HS01 `validate_and_warn_tool_name` is `pub` and intermediate
(human decision TRRD11, 2026-12-14): TRR03 `ToolRouter::add_route`, a proved target (linkage
`patch-25`), calls it (upstream line 438, patched 488); until 2026-12-14 it was top-level, and its
restatement has moved here, statement and docstring unchanged (the docstring's "Placement:
top-level" is superseded by TRRD11). HS02 `validate_tool_name` and HS03
`ToolNameValidationResult::new` are private, HS04 `negotiate_protocol_version` is `pub(crate)`
(`service/server.rs`), HS15 `into_tool_argument_error` is private (`handler/server/router/tool.rs`),
HS04b `newest_version_with_initialize` is private upstream (lines 511–518), its body rewritten by
hunk S3 of [`../trusted/patches/22-handler.patch`](../trusted/patches/22-handler.patch); HS04a
`fallback_version` (hunk S2), HS04c `newest_index_with_initialize` and HS04d
`is_newer_with_initialize` (hunk S3) are patch-only (HS04c is a `partial_fixpoint` recursion).
Called by: HS01 by TRR03 (and so by TRR04 `merge`, TRR15 `Add::add`, TRR16 `AddAssign::add_assign`),
HS02 by HS01, HS03 by HS02, HS05 by HS04, HS04a by HS04, HS04b by HS04a, HS04c by HS04b and itself,
HS04d by HS04c. HS03 is `ORIGINAL`, the others `patch-22` (HS04a, HS04c, HS04d patch-only). Signed
off with the `handler/server` code on 2026-12-08 (decision HSS1). Definitions used only here, in
[`../proofs/Proofs/Defs/Handler.lean`](../proofs/Proofs/Defs/Handler.lean) (namespace
`Defs.Handler`): `hasHandshake`, `lastGreatest`, `newestWithHandshake`, `bytesAt`, `cowBytes`; and,
in [`Defs/Handler.lean`](Defs/Handler.lean), `isValidToolName` (HS01) and `toolNameChars` (HS01,
HS02), written from the Rust literal and checks and signed off with the statements, which stay in
`specs/Defs/` although since TRRD11 only internal statements use them (decision TRRD11 (1)). No
statement says anything about logging: the `tracing` events of HS01 are `ok ()` in the model (H74).
**Premises**: **(P)** `Defs.Meta.VersionFits` for each version read through `as_str`: HS04 and HS04a
take the exact condition of their path; HS04b (exact), HS04c and HS04d take it for every listed
version (sufficient for HS04c, HS04d); every Rust `String` meets it; **(P̄)** the violation of an
exact (P): `maximumSizeExceeded` (Lean only); **(B)** (sufficient) the indices HS04c, HS04d read are
in bounds; **(B̄)** the Rust panics of HS04d's indexing (`arrayOutOfBounds`; no caller reaches
them); **(M)** HS15: when the code is `INVALID_PARAMS`, an owned message fits in `usize::MAX` bytes
and a borrowed message with the prefix is UTF-8 (`ExtModel.IsUtf8`; the conditional form is an
approved exception to the UTF-8 rule, as G04, decision HSS4); **(M̄)** their violations (Lean only).
Stated exceptions, **not premises**: **(W)** (HS04c; inherited by HS04, HS04a, HS04b) the stack
depth of patch 22's recursion, in the translated copy only (upstream's iterator chain uses constant
stack): in a debug build each element takes a frame (measured on aarch64-apple-darwin: 2 MiB
overflows between 21,210 and 21,987 entries, 8 MiB between 87,284 and 88,062; an 80-byte debug frame
on x86_64-unknown-linux-gnu, so these figures are the conservative ones; callers' frames reduce the
depth), which would abort the patched copy; the model has no stack and the statements hold for every
length (decision HSD5a; [`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md)); **(N)** (HS02;
inherited by HS01) as in the request-state table above, for the `HashSet`s of
`invalid_chars_message`. No-content rule (HSD3, HSD8): `toolNameInvalidCharsMessage` (HS02) and
`unsupportedProtocolVersionData` (HS04, HS05) appear only unopened, as the value returned (H71,
H75). Bugs H67, H68, H69, H70, H72, H76 and H50 are marked in their rows.

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| HS03 | `ToolNameValidationResult::new` | `{is_valid, warnings}`. | none | [`Theorems.tool_name_validation.ToolNameValidationResult.new`](../proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean) | HS02 |
| HS02 | `validate_tool_name` | empty: invalid, `["Tool name cannot be empty"]`; over 128 bytes: invalid, the "exceeds maximum length of 128 characters (current: n)" text with the byte count (HSR1, bug H67); else the space, comma, dash, dot warnings in that order, then invalid with the opaque invalid-characters warning and the "Allowed characters" line if a byte is outside the set (HSR3, bug H69), valid otherwise; the second length check is dead (HSR2, bug H68). `patch-22`. | inherited exception (N) | [`Theorems.tool_name_validation.validate_tool_name`](../proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean) | HS01, so `ToolRouter::add_route` and `merge` (`router/tool.rs` lines 436–447) |
| HS01 | `validate_and_warn_tool_name` | `true` iff the name is not empty, has at most 128 bytes and every byte is one of `A`–`Z`, `a`–`z`, `0`–`9`, `.`, `_`, `-` (`isValidToolName`); a space or comma makes it invalid (HSR3, bug H69); nothing about logging; the result rejects nothing (HSR4, bug H70; the registration is stated by TRR03, TRR04). `patch-22`. | inherited exception (N) | [`Theorems.tool_name_validation.validate_and_warn_tool_name`](../proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean) | TRR03 `ToolRouter::add_route` (`router/tool.rs` line 438), so `merge`, `Add`, `AddAssign` (TRR04, TRR15, TRR16) |
| HS04 | `negotiate_protocol_version` | (1) client version with the handshake and listed (by text): `Ok(client)`; (2) else preferred fallback with the handshake: `Ok(preferred)`, listed or not (bug H50); (3) else the newest listed handshake version; (4) else `Err` of HS05's value. Handshake by byte comparison, list by text (HSR11, bug H76). `patch-22`. | (P); exception (W) | [`Theorems.server.negotiate_protocol_version`](../proofs/Proofs/Internal/Service/Server.lean) | `ServerHandler::negotiate_initialize` (`handler/server.rs` line 432), the handshake of `serve_server` (`service/server.rs` line 699), stateless `handle_request` (`streamable_http_server/tower.rs` line 497) |
| HS04 | `…` (`_fail`) | (P̄): `maximumSizeExceeded`. | (P̄) | [`…negotiate_protocol_version_fail`](../proofs/Proofs/Internal/Service/Server.lean) | — |
| HS04 | every version fits | As HS04. | (P) simplified; exception (W) | [`Theorems.server.negotiate_protocol_version_of_fits`](../proofs/Proofs/Internal/Service/Server.lean) | — |
| HS04 | H50 | Step 1 not taken, preferred with the handshake and not listed: `Ok(v)` with `v` the preferred fallback, whose text no listed version has. | (P); exception (W) | [`…negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem`](../proofs/Proofs/Internal/Service/Server.lean) | — |
| HS04 | the doc's guarantee | Preferred without the handshake (the default `LATEST`): every `Ok(v)` has the handshake and is listed (by text). | (P); exception (W) | [`…negotiate_protocol_version_mem_of_hasHandshake_eq_false`](../proofs/Proofs/Internal/Service/Server.lean) | — |
| HS04a | `fallback_version` (patch-only) | `Some(preferred)` if it has the handshake (not checked against the list, H50), else HS04b. `patch-22`. | (P); exception (W) | [`Theorems.server.fallback_version`](../proofs/Proofs/Internal/Service/Server.lean) | HS04 |
| HS04a | `…` (`_fail`) | (P̄): `maximumSizeExceeded`. | (P̄) | [`…fallback_version_fail`](../proofs/Proofs/Internal/Service/Server.lean) | — |
| HS04b | `newest_version_with_initialize` (private, rewritten by hunk S3) | `newestWithHandshake`: the last listed version with the handshake whose text is greatest, `None` if none (HSR11, bug H76). `patch-22`. | (P); exception (W) | [`Theorems.server.newest_version_with_initialize`](../proofs/Proofs/Internal/Service/Server.lean) | HS04a |
| HS04b | `…` (`_fail`) | A listed version over `usize::MAX` bytes: `maximumSizeExceeded`. | (P̄) | [`…newest_version_with_initialize_fail`](../proofs/Proofs/Internal/Service/Server.lean) | — |
| HS04c | `newest_index_with_initialize` (patch-only, `partial_fixpoint`) | The last index, among the kept one and the visited ones with the handshake, whose text is greatest. `patch-22`. | (B), (P); exception (W) | [`Theorems.server.newest_index_with_initialize`](../proofs/Proofs/Internal/Service/Server.lean) | HS04b |
| HS04d | `is_newer_with_initialize` (patch-only) | The version at `index` has the handshake and (no kept index, or kept text `≤` current text). `patch-22`. | (B), (P) | [`Theorems.server.is_newer_with_initialize`](../proofs/Proofs/Internal/Service/Server.lean) | HS04c |
| HS04d | `…` (`_fail_index`, `_fail_best`) | `index` out of bounds; or the handshake at `index` and the kept index out of bounds: `arrayOutOfBounds`. | (B̄) | [`…is_newer_with_initialize_fail_index`](../proofs/Proofs/Internal/Service/Server.lean), [`…_fail_best`](../proofs/Proofs/Internal/Service/Server.lean) | — |
| HS15 | `into_tool_argument_error` | Code `INVALID_PARAMS` and message starting with `"failed to deserialize parameters:"`: `Ok(Complete(CallToolResult::error([text(message)])))`, `data` dropped (HSR7, bug H72); else `Err(error)`. `patch-22`. | (M) | [`Theorems.tool.into_tool_argument_error`](../proofs/Proofs/Internal/Handler/Server/Router/Tool.lean) | `ToolRouter::call` (`router/tool.rs` line 575) |
| HS15 | `…` (`_fail_fits`, `_fail_utf8`) | (M̄): `maximumSizeExceeded`, `undef` (Lean only). | (M̄) | [`…into_tool_argument_error_fail_fits`](../proofs/Proofs/Internal/Handler/Server/Router/Tool.lean), [`…_fail_utf8`](../proofs/Proofs/Internal/Handler/Server/Router/Tool.lean) | — |

**`Router` helpers, private and patch-only (patch 24)** —
[`Internal/Handler/Server/Router.lean`](../proofs/Proofs/Internal/Handler/Server/Router.lean)
(`handler/server/router.rs`, patched copy; rows in Rust source order of the patched copy: RT01 line
159, RT02 168, RT03 180). The three private synchronous helpers that hunks L1, L2 and G1 of
[`../trusted/patches/24-router.patch`](../trusted/patches/24-router.patch) create (decisions RTD1,
RTD4), each holding, moved unchanged, an expression of the `Router` code at `7caec76` (G1: but for
the closure that replaces the function item `Default::default`): the `tools/list` answer of
`Router::handle_request` (upstream lines 121–124), the `prompts/list` answer (lines 144–147) and the
body of `Router::get_info` after the handler's `get_info` (lines 155–159). All three are `patch-24`
(patch-only). Called by: RT01 and RT02 by the async `Router::handle_request`, RT03 by
`Router::get_info`, neither a target; that these produce the same values is the patch's argument
backed by the patch-02 RT tests, not a Lean theorem. RT01 calls MH10, RT02 calls RP32 (both
intermediate since decision RTD7). Signed off on 2026-12-13 (decision RTD8). No premise, no
definition, no new model. The behaviours recorded for the owner, classified by the spec owner after
sign-off (decision RTD11): **RTSR-1** (candidate finding RPS8; decisions RTD2, RTD5) `Router`
returns these two list answers without `ServerHandler`'s legacy strip and cache-hint fill
(`handler/server.rs` lines 317–320), so `"resultType": "complete"` reaches a peer on a version older
than 2026-07-28 or with no version, and no cache hints a 2026-07-28 peer (the `resultType` half is
part of bug H83, the absent hints are part of bug H58); **RTSR-2** the two arms do not read the
request's cursor (`next_cursor` is `None`); **RTSR-3** (RTD3 item 2, public by decision RTD6)
`Router::get_info` always returns the tools capability with `list_changed: Some(true)`, also when
the handler declares none or `Some(false)` (reach, from reading: no SDK serving path sends this
value to a client for a handler that keeps the default methods). RTSR-2 and RTSR-3 are recorded
behaviours, not bugs; the other observations of RTD3 are bugs H83–H85 or recorded behaviours
(`../docs/FINDINGS.md`).

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| RT01 | `list_tools_result` (patch-only) | `ServerResult::ListToolsResult {Some(COMPLETE), None, None, None, None, tools}`: MH10's value with `tools` (RTSR-1, RTSR-2; bug H58; the `resultType` half of RTSR-1 is H83, not stated). `patch-24`. | none | [`Theorems.router.list_tools_result`](../proofs/Proofs/Internal/Handler/Server/Router.lean) | `Router::handle_request`, `tools/list` arm (upstream lines 119–125) |
| RT02 | `list_prompts_result` (patch-only) | `ServerResult::ListPromptsResult {Some(COMPLETE), None, None, None, None, prompts}`: RP32's value with `prompts` (RTSR-1, RTSR-2; bug H58; the `resultType` half of RTSR-1 is H83, not stated). `patch-24`. | none | [`Theorems.router.list_prompts_result`](../proofs/Proofs/Internal/Handler/Server/Router.lean) | `Router::handle_request`, `prompts/list` arm (upstream lines 142–148) |
| RT03 | `mark_tools_list_changed` (patch-only) | `info` with `capabilities.tools = Some(ToolsCapability { list_changed: Some(true) })`, every other field unchanged (RTSR-3). `patch-24`. | none | [`Theorems.router.mark_tools_list_changed`](../proofs/Proofs/Internal/Handler/Server/Router.lean) | `Router::get_info` (upstream lines 153–160) |

**`ToolRouter` registration and visibility, intermediate and private (patch 25)** —
[`Internal/Handler/Server/Router/Tool.lean`](../proofs/Proofs/Internal/Handler/Server/Router/Tool.lean)
(`handler/server/router/tool.rs`, the copy with translation patches 01–25; after HS15, rows in Rust
source order: TRR02 upstream lines 350–359 (`fn default` 351–358), TRR03 436–440, TRR04 442–447,
TRR07a 552–558; patched lines in the paragraph "Line citations" of
`Specs/Handler/Server/Router/Tool.lean`). Called by: TRR02 `Default::default` by TRR01 `new`
(upstream line 390); TRR03 `add_route` by TRR04 `merge` (line 445); TRR04 `merge` by TRR15
`Add::add` and TRR16 `AddAssign::add_assign` (lines 611, 621); TRR07a `notify_if_visible` by TRR07
`disable_route` and TRR08 `enable_route`. TRR02, TRR03 and TRR04 are intermediate public functions,
whose callers are proved targets (linkage `patch-25`); TRR07a is private (upstream it takes `&self`;
hunk N2 makes it `&mut self`). With the order-free companion of TRR04: 5 theorems, all `patch-25`.
TRR03 calls HS01 (intermediate since decision TRRD11, above). Signed off by the spec owner on
2026-12-14 together with the 16 top-level statements (decision TRRD16) and proved on 2026-12-14.
Definitions: `Defs.ToolRouter` ([`Defs/ToolRouter.lean`](Defs/ToolRouter.lean)) and, used only by
TRR03, `insertRoute`
([`../proofs/Proofs/Defs/ToolRouter.lean`](../proofs/Proofs/Defs/ToolRouter.lean)). The models, the
rules "Notifier counter" and "`HashSet` order", the premise and exception keys, the known gap
(PRRD13) and what is not covered are those of "`ToolRouter` registration and visibility, top-level
public API" above; here (O) is a premise of TRR04, not of its companion; (N) holds for TRR02
directly and for TRR03, TRR04 and its companion through HS01 (TRRD11 (4), TRRD12 (1)); (P), the
`tracing` boundary of HS01 (TRRD13 (2)) and the drop of a replaced route's `Tool` (TRRD15 (1))
concern TRR03, TRR04 and its companion. Bugs H70, H85, H87, H88 and the recorded behaviour O2 are
marked in the rows.

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| TRR02 | `Default for ToolRouter` (intermediate) | No route, no disabled name, flag `transparent_when_not_found` `false`, no notifier; nothing about the `hash_builder`. `patch-25`. | none; inherited exception (N) | [`Theorems.tool.ToolRouter.Insts.CoreDefaultDefault.default`](../proofs/Proofs/Internal/Handler/Server/Router/Tool.lean) | TRR01 `new` |
| TRR03 | `ToolRouter::add_route` (intermediate) | The route under its `attr.name`: up to order `insertRoute` (the route of an equal key replaced, the stored key kept: H70; HS01's result discarded, so any name is stored: H70); everything else unchanged; no notifier call (H85). `patch-25`. | fits (keys, name), distinct (keys); inherited exceptions (P), (N) | [`…ToolRouter.add_route`](../proofs/Proofs/Internal/Handler/Server/Router/Tool.lean) | TRR04 `merge` |
| TRR04 | `ToolRouter::merge` (intermediate) | Up to order `mergeEntries` (the routes of `other` re-keyed by `attr.name`, H87, each replacing the route under self's key of that text, whose `attr.name` may differ: H70) and `unionNames` of the disabled sets; self's flag and notifier (O2); no notifier call (H85). `patch-25`. | fits (self's keys, `other`'s route names), distinct (self's keys, `other`'s disabled names), (O); inherited exceptions (P), (N) | [`…ToolRouter.merge`](../proofs/Proofs/Internal/Handler/Server/Router/Tool.lean) | TRR15 `Add::add`, TRR16 `AddAssign::add_assign` |
| TRR04 | `merge` (order-free) | `IsMergeOf self other result`: the key set, distinct keys, where each entry comes from; disabled names, flag and notifier as TRR04. `patch-25`. | as TRR04 without (O); inherited exceptions (P), (N) | [`…ToolRouter.merge_unordered`](../proofs/Proofs/Internal/Handler/Server/Router/Tool.lean) | — |
| TRR07a | `ToolRouter::notify_if_visible` (private) | One call of the notifier, if one is installed, iff `name` is a key (by key, not `attr.name`: H87; the disabled set is not checked, its callers do); nothing else changes; the model's `notify` always returns (H88). `patch-25`. | fits (keys) | [`…ToolRouter.notify_if_visible`](../proofs/Proofs/Internal/Handler/Server/Router/Tool.lean) | TRR07 `disable_route`, TRR08 `enable_route` |

**`PromptRouter` registration, intermediate (patch 26)** —
[`Internal/Handler/Server/Router/Prompt.lean`](../proofs/Proofs/Internal/Handler/Server/Router/Prompt.lean)
(`handler/server/router/prompt.rs`, the copy with translation patches 01–26; upstream lines: PRR03
158–160, PRR04 162–166; patched lines in the paragraph "Line citations" of
`Specs/Handler/Server/Router/Prompt.lean`). Called by: PRR03 `add_route` by PRR04 `merge` (line 164)
and PRR11 `with_route` (line 154); PRR04 `merge` by PRR08 `Add::add` and PRR09
`AddAssign::add_assign` (lines 205, 215). With the order-free companion of PRR04: 3 theorems, all
`patch-26`. Signed off by the spec owner on 2026-12-16 together with the 12 top-level statements
(decision PRRD8) and proved on 2026-12-16. Definitions: `Defs.PromptRouter`
([`Defs/PromptRouter.lean`](Defs/PromptRouter.lean)). The models, the rule "`HashSet` order", the
premise and exception keys, what is not covered, the known gap of the kept key (PRRD10) and the
marks O1–O6 and O11 are those of "`PromptRouter` registration, top-level public API" above; here (O)
is a premise of PRR04, not of its companion; (P) and the drop of a replaced route's `Prompt` (PRRD9)
concern all three; (N) does not reach them, as `add_route` validates no name.

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| PRR03 | `PromptRouter::add_route` (intermediate) | The route under its `attr.name`: up to order `insertRoute` (the route of an equal key silently replaced, the stored key kept; no name validated or warned about: O1); every other entry unchanged; no change notification (O6, not stated). `patch-26`. | fits (keys, name), distinct (keys); inherited exception (P) | [`Theorems.prompt.PromptRouter.add_route`](../proofs/Proofs/Internal/Handler/Server/Router/Prompt.lean) | PRR04 `merge`, PRR11 `with_route` |
| PRR04 | `PromptRouter::merge` (intermediate) | Up to order `mergeEntries` (the routes of `other` re-keyed by `attr.name`, O2, each replacing the route under self's key of that text, O1, O11, whose key is kept and whose `attr.name` may differ). `patch-26`. | fits (self's keys, `other`'s route names), distinct (self's keys), (O); inherited exception (P) | [`…PromptRouter.merge`](../proofs/Proofs/Internal/Handler/Server/Router/Prompt.lean) | PRR08 `Add::add`, PRR09 `AddAssign::add_assign` |
| PRR04 | `merge` (order-free) | `IsMergeOf self other result`: the key set, distinct keys, where each entry comes from and its stored key; which of several routes of `other` with one name is kept is not stated (O3). `patch-26`. | as PRR04 without (O); inherited exception (P) | [`…PromptRouter.merge_unordered`](../proofs/Proofs/Internal/Handler/Server/Router/Prompt.lean) | — |

**Skill-catalog helpers, private (patch 29)** —
[`Internal/Handler/Server/SkillCatalog.lean`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean)
(`handler/server/skill_catalog.rs`, compiled only with the cargo feature `skills-fs`; upstream lines
at `7caec76`: SC08 404–417, SC07 420–439, SC06 706–708, SC01 710–712, SC02 714–716, SC03 718–728,
SC04 731–742, SC05 745–774; patched lines, of the copy with patches 01–29: SC08 405–418, SC07
422–431, SC06 699–701, SC01 704–709, SC02 712–717, SC03 720–730, SC04 734–745, SC05 749–777). All
eight are private; their callers outside SC01–SC08 (`Snapshot::from_walk`, `read_regular_file`,
`build_skill`, `SkillCatalog::read_resource`) are not translated (SCD1). With the companions
SCC1–SCC5 (kept, SCD12): 13 theorems, all `patch-29` (none translates from the unmodified source).
The translation was signed off on 2026-12-24 (decision SCD9); the statements were signed off by the
spec owner on 2026-12-25 (decision SCD14; the draft `specs/Drafts/SkillCatalog.lean` at `04ec0ca`,
removed at incorporation) and proved on 2026-12-25; the spec theorems `<function>_spec` and the
companions are in
[`Proofs/Handler/Server/SkillCatalog.lean`](../proofs/Proofs/Handler/Server/SkillCatalog.lean).
Definitions: `Defs.SkillCatalog` in `Proofs/Defs/SkillCatalog.lean` (among them `splitAtLastSlash`,
`skillUri`, `isEncodedPath`, `isTextualMimeType`, `mimeTypeOfExtension`, `lowerExtension`,
`isManifestEntry`, `walkCheck` and `directoryChild`), reusing `Defs.Skill` and
`Defs.Sampling.MessageFits` (SCD12). **What the answers are relative to**: SC08 and SCC5 to the
model of `HashMap::get` with `String` keys, the value of the first entry whose key equals the URI;
for a map with pairwise distinct keys, as every Rust map is, that is the value stored under the key,
whatever the order (rule "`HashSet` order", extended to `HashMap`, in the form of F03, SCD11); SCC5
is stated with no order. No statement is relative to an `opaque` constant. SC08 and SCC5 reach
`ExtModel.sipHash13` only in the `BuildHasher` argument that the model of `HashMap::get` does not
use, and, through the type `Resource`, the float carriers `ExtModel.F32Carrier` and
`ExtModel.F64Carrier`, which `directory_child` never creates or inspects (`Resource::new` sets
`meta` and `annotations` to `None`; [`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md), "The float
rule"); SC01–SC07 and SCC1–SCC4 reach no `opaque` constant. **Premises**: **URI fits** (SC03, SCC3,
SC08, SCC5; `SkillUriFits`: the URI has at most `isize::MAX` bytes, the bound of the `String`
models; every path held in memory meets it); **UTF-8** of the path (SC05) and of every MIME text
stored in `files` (SC08, SCC5), in the forms of the UTF-8 rule of
[`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md) (SCD12; every Rust `&str` meets them); **path
fits a slice** (SC06; `Defs.Skill.UsizeFits` of the path of an entry that is not a `Directory`;
SCD12; every Rust `String` meets it); **message fits** (SC07; `Defs.Sampling.MessageFits` of the
unsupported message of the first `Unsupported` entry); **sum within `u64`** (SC07, `h_sum`: with no
`Unsupported` entry, the `File` sizes sum to at most `u64::MAX`; it matches debug-build semantics,
the translated configuration with overflow checks on, where a larger total makes `check_walked`
panic (O9), as SCC4 states; SCD10, SCD13); **two successful calls** (SCC2). Exceptions, **not
premises** (["What you must trust"](#what-you-must-trust)): **allocation** (allocation failure, in
any model, and a "capacity overflow" panic that Rust's amortized growth of a `String` may reach
before the final length does, not modelled): SC03, SC05, SC07, SC08, SCC3 and SCC5; SC01, SC02,
SC04, SC06 and SCC1 allocate nothing, and SCC2 and SCC4 need none; no (N) (`HashMap::get` creates no
`RandomState`). The marks O1–O15 are the observations of patch 29 (evidence file, "Observations for
the owner (patch 29)"; classified by the spec owner, SCD15: O1–O3, O5–O9 and O11 recorded
behaviours, [`../docs/FINDINGS.md`](../docs/FINDINGS.md); O4, O10 and O12–O15 neutral facts outside
the covered targets).

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| SC08 | `directory_child` (404–417) | `directoryChild`: a `Directory` gives the `Resource` with the URI (SC03), the name (SC02) and the MIME type `inode/directory`; a `File` gives `None` when its URI is not a key of `files`, otherwise the `Resource` with the URI, the name, the stored MIME text and the byte length of the stored bytes as size (O11); `Unsupported` gives `None`. `patch-29` (D1). | URI fits; stored MIME texts UTF-8; exception allocation | [`Theorems.skill_catalog.directory_child`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`directory_child_spec`) | `Snapshot::from_walk` (not translated) |
| SC07 | `check_walked` (420–439) | `walkCheck`: the unsupported message naming the first `Unsupported` entry, checked before the count and the sum; otherwise the limit message with the number of `File` entries and the sum of their sizes when the count is above 512 or the sum above 16777216 (both limits inclusive, directories neither counted nor summed); otherwise `Ok(())` (O8, O9). `patch-29` (C1). | message fits; with no `Unsupported` entry, the sum at most `u64::MAX` (`h_sum`, O9; the failure is SCC4); exception allocation | [`Theorems.skill_catalog.check_walked`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`check_walked_spec`) | `Snapshot::from_walk` (not translated) |
| SC06 | `is_manifest` (706–708) | `isManifestEntry`: `true` exactly when the kind is not `Directory` and the file name (SC02) is `SKILL.md` byte for byte (O7). `patch-29` (I1). | path fits a slice when the kind is not `Directory` | [`Theorems.skill_catalog.is_manifest`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`is_manifest_spec`) | `Snapshot::from_walk` (not translated) |
| SC01 | `parent` (710–712) | `(splitAtLastSlash path).1`: the bytes before the last `/`; empty when there is none (O1). `patch-29` (P1). | none | [`Theorems.skill_catalog.parent`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`parent_spec`) | `Snapshot::from_walk`, `read_regular_file` (not translated) |
| SC02 | `file_name` (714–716) | `(splitAtLastSlash path).2` (= `Defs.Skill.lastSegment`): the bytes after the last `/`; the whole path when there is none (O1). `patch-29` (P1). | none | [`Theorems.skill_catalog.file_name`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`file_name_spec`) | SC05, SC06, SC08; `read_regular_file` (not translated) |
| SC03 | `uri_of` (718–728) | `skillUri`: `skill://` followed by the path with every byte outside the ASCII letters and digits and `-`, `.`, `_`, `~`, `/` written as `%` and two upper-case hexadecimal digits (O2, O3). `patch-29` (U1). | URI fits; exception allocation | [`Theorems.skill_catalog.uri_of`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`uri_of_spec`) | SC08; `Snapshot::from_walk`, `build_skill` (not translated) |
| SC04 | `is_textual` (731–742) | `isTextualMimeType`: the text starts with `text/` or equals one of six literals (a restated table) (O6). `patch-29` (T1). | none | [`Theorems.skill_catalog.is_textual`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`is_textual_spec`) | `SkillCatalog::read_resource` (not translated) |
| SC05 | `mime_type_of` (745–774) | The table `mimeTypeOfExtension` (26 rows, restated) at `lowerExtension`, the ASCII-lowered text after the last `.` of the file name; `None` without a `.` or for an extension not in the table (O5). `patch-29` (M1). | UTF-8 of the path; exception allocation | [`Theorems.skill_catalog.mime_type_of`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`mime_type_of_spec`) | `Snapshot::from_walk` (not translated) |
| SCC1 | SC01, SC02 (split) | The file name has no `/`; with a `/` in the path, parent, `/` and file name make up the path; without one, the parent is empty and the file name is the path (O1). `patch-29` (P1). | none | [`Theorems.skill_catalog.parent_append_file_name`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`parent_append_file_name`) | — |
| SCC2 | SC03 (injective) | Two successful calls with the same URI have the same path (O3). `patch-29` (U1). | two successful calls | [`Theorems.skill_catalog.eq_of_uri_of_eq_ok`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`eq_of_uri_of_eq_ok`) | — |
| SCC3 | SC03 (decoding) | The URI is `skill://` followed by a text of kept bytes and well-formed `%XX` escapes with upper-case digits, which percent-decodes to the path (O2, O3). `patch-29` (U1). | URI fits; exception allocation | [`Theorems.skill_catalog.uri_of_isEncodedPath_and_decodePercent`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`uri_of_isEncodedPath_and_decodePercent`) | — |
| SCC4 | SC07 (overflow) | `check_walked` fails with `integerOverflow` exactly when no entry is `Unsupported` and the `File` sizes sum to more than `u64::MAX` (O9; an equivalence, SCD10). `patch-29` (C1). | none | [`Theorems.skill_catalog.check_walked_eq_fail_integerOverflow_iff`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`check_walked_eq_fail_integerOverflow_iff`) | — |
| SCC5 | SC08 (`None`) | `None` exactly for an `Unsupported` entry and for a `File` entry whose URI is no key of `files`, with no order of `files` involved (O11; SCD11). `patch-29` (D1). | as SC08 | [`Theorems.skill_catalog.directory_child_eq_none_iff`](../proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean) (`directory_child_eq_none_iff`) | — |

**SSE event-size limiter** — [`Internal/Transport/Common/ClientSideSse.lean`](../proofs/Proofs/Internal/Transport/Common/ClientSideSse.lean)
(private struct `SseEventSizeLimiter`). `sat(a + b)` is addition saturating at `usize::MAX`;
"the model" is `Defs.Sse` (line ends CR, LF or CR LF; comment lines start with `:`; an empty
line ends the event). What the limit counts (`Defs.Sse`, "What is counted"): each completed
non-comment line of the current event counts its length + 1, the current line its length so
far; completed comment lines and the blank line that ends the event count 0. This is not the raw
byte size of the event (a CR LF counts 1). Used by (all rows): the SSE event-size limit
`max_sse_event_size` of the reqwest streamable HTTP client
(`transport/common/reqwest/streamable_http_client.rs`, lines 205 and 482) and of the Unix-socket
streamable HTTP client (`transport/common/unix_socket.rs`, lines 384 and 589, feature
`transport-streamable-http-client-unix-socket`), both through `bounded_sse_stream` and
`BoundedSseByteStream` (`async`, not translated).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
| --- | --- | --- | --- | --- |
| T03 | `observe` | The result and the new state are those of the model: the bytes of the chunk are processed one by one, stopping at the first byte whose step fails the bound check (an LF completing CR LF is not checked). | none | [`Theorems.client_side_sse.SseEventSizeLimiter.observe`](../proofs/Proofs/Internal/Transport/Common/ClientSideSse.lean) |
| T02 | `finish_line` | The new state is the model's `finishLine` of the old one, and the result is T01's verdict on the new state. | none | [`…SseEventSizeLimiter.finish_line`](../proofs/Proofs/Internal/Transport/Common/ClientSideSse.lean) |
| T01 | `check_limit` | `Err(())` exactly when `sat(retained_size + line_size) > max_size`, `Ok(())` otherwise. | none | [`…SseEventSizeLimiter.check_limit`](../proofs/Proofs/Internal/Transport/Common/ClientSideSse.lean) |
| C01 | `observe` on `a ++ b` | Same computation as `observe` on `a` followed, on `Ok(())`, by `observe` on `b` from the state reached; on `Err(())` the same error and state. | none | [`…SseEventSizeLimiter.observe_append`](../proofs/Proofs/Internal/Transport/Common/ClientSideSse.lean) |
| C01 | `observe` (plan form) | `observe` on `a ++ b` is `observe` on `b` from the state after `a`. | `observe` on `a` returned `Ok(())` | [`…SseEventSizeLimiter.observe_append_of_observe_eq_ok`](../proofs/Proofs/Internal/Transport/Common/ClientSideSse.lean) |
| C02 | `observe` | The bound `sat(retained_size + line_size) ≤ max_size` is kept and `max_size` is unchanged. | bound holds before; the call returned `Ok(())` | [`…SseEventSizeLimiter.max_size_eq_and_satAdd_le_of_observe_eq_ok`](../proofs/Proofs/Internal/Transport/Common/ClientSideSse.lean) |
| C02 | `observe` (prefix form) | `observe` on the prefix `a` returns `Ok(())` with a state that keeps `max_size` and the bound. | bound holds before; `observe` on `a ++ b` returned `Ok(())` | [`…exists_observe_eq_ok_and_max_size_eq_and_satAdd_le_of_observe_append_eq_ok`](../proofs/Proofs/Internal/Transport/Common/ClientSideSse.lean) |

**Line codec** — [`Internal/Transport/AsyncRw.lean`](../proofs/Proofs/Internal/Transport/AsyncRw.lean)
(private `fn`s of `async_rw.rs`). Used by (all rows): `AsyncRwTransport::receive` and the
`Decoder` of `JsonRpcMessageCodec`, i.e. the stdio and child-process transports (T04 on every
line; T05/T06 decide, in `should_ignore_notification`, whether a line that fails to deserialize
is dropped). "Core" names: the request and notification names of the official MCP schemas
(`Defs.Methods`, human decision H6), compared byte for byte.

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
| --- | --- | --- | --- | --- |
| T04 | `without_carriage_return` | Drops exactly one trailing `\r` if there is one; otherwise returns the slice unchanged. | none | [`Theorems.async_rw.without_carriage_return`](../proofs/Proofs/Internal/Transport/AsyncRw.lean) |
| T06 | `is_standard_method` | `true` exactly for the core request and notification names, minus the six names the code omits (bug H7). | none | [`Theorems.async_rw.is_standard_method`](../proofs/Proofs/Internal/Transport/AsyncRw.lean) |
| T05 | `is_standard_notification` | `true` exactly for the core notification names, minus those the code omits (bug H7). | none | [`Theorems.async_rw.is_standard_notification`](../proofs/Proofs/Internal/Transport/AsyncRw.lean) |
| C05 | both | A name that `is_standard_notification` accepts, `is_standard_method` accepts. | the first call returned `true` | [`Theorems.async_rw.is_standard_method_of_is_standard_notification`](../proofs/Proofs/Internal/Transport/AsyncRw.lean) |

**Origin check** — [`Internal/Transport/StreamableHttpServer/Tower.lean`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean)
(private `fn` and enum of `tower.rs`). Used by (all rows): `origin_is_allowed`, the `Origin`
check of the DNS-rebinding protection of `StreamableHttpService` (`allowed_origins` of
`StreamableHttpServerConfig`); `origin_is_allowed` and the origin parsing are TR24–TR26 (patch 23,
below).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
| --- | --- | --- | --- | --- |
| T07 | `default_port` | `Some(80)` for exactly `"http"`, `Some(443)` for exactly `"https"` (case-sensitive bytes), `None` otherwise. | none | [`Theorems.tower.default_port`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) |
| T08 | `AllowedPort::matches` | `Any` and `Unspecified` match everything (an `allowed_origins` entry whose port is not a `u16` parses as `Unspecified`, bug H82); `Exact(p)` matches exactly when the explicit port, or else the scheme's default port (T07), is `p`. | none | [`Theorems.tower.AllowedPort.matches`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) |

**Targeted `transport/` helpers, private, crate-internal and patch-only (patch 23)** —
[`Internal/Transport/Common/HttpHeader.lean`](../proofs/Proofs/Internal/Transport/Common/HttpHeader.lean)
(TR01, TR02),
[`Internal/Transport/StreamableHttpServer/Tower.lean`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean)
(TR12, TR12a, TR12b, TR13, TR13a, TR13b, TR13c, TR11, TR14, TR19, then TR20–TR24, T07 and T08 (rows
above), TR25, TR26),
[`Internal/Transport/StreamableHttpClient.lean`](../proofs/Proofs/Internal/Transport/StreamableHttpClient.lean)
(TR38, TR43); rows below in that order. TR01, TR02 and TR38 are `pub(crate)`, the others private;
TR12a `split_unquoted_ranges`, TR12b `unquoted_step` (hunk S1), TR13a `push_accepted_essences`,
TR13b `accepted_essence_range` and TR13c `parameter_is_acceptable` (hunk S2) are patch-only. TR19,
TR38 and TR43 are `ORIGINAL`, the others `patch-23`. Called by: TR12a by TR12, TR13a and TR13b;
TR12b by TR12a; TR13a by TR13; TR13b by TR13a; TR13c by TR13b; TR11 by TR13c; TR20 by TR21 and TR24;
TR21 by TR22 and HV03; TR22 by TR23; TR23 by HV05; TR24 by TR25 and HV04; TR25 by TR26; TR26 by
HV04; TR14 by PH08; T07 and T08 by TR26; TR12 by tests only. HV03–HV05 and PH08 are stated below
(patch 27); the other callers (the reqwest and Unix-socket clients, the client worker, and the rest
of `tower.rs`: the `handle*` methods, `serve_negotiated_request_directly` (TR19) and
`warn_on_portless_allowed_origins` (TR25)) are not translated. Signed off with the top-level
`transport/` statements on 2026-12-10 (decision TRD16); TR22–TR26 confirmed over the exact
`Authority` model, with reworded docstrings (decision HVD5). Definitions used only here, in
`../proofs/Proofs/Defs/` (signed off with the statements; decisions TRD14, TRD17): `Text.lean`
(`Defs.Text`: `textOf`, `byteLength`, `leadingWhitespace`, `eqIgnoreAsciiCase`), `HttpHeader.lean`
(`Defs.HttpHeader`: `isValidHeaderByte`, `protocolVersionKey`, `isRejectedCustomHeader`,
`extractScope`), `TowerHttp.lean` (`Defs.Tower`: `qualityIsAcceptable`, `unquotedStep`,
`splitUnquoted`, `splitUnquotedRanges`, `parameterIsAcceptable`, `essenceRange`, `acceptedRanges`,
`acceptedMediaTypes`, `acceptTexts`, `AcceptFits`, `protocolVersionRejection`, `badRequestHead`,
`statusOfErrorCode`), `TowerAllowlist.lean` (`Defs.Tower`: `normalizeHost`, `allowedAuthority`,
`authorityAdmits`, `hostIsAllowed`, `originValue?`, `allowedOrigin?`, `originAdmits`,
`originIsAllowed`) and `TransportClient.lean` (`Defs.TransportClient`: `lossyText`, `utf8Prefix`,
`bodyPreview`, `initializeVersion?`). **Premises**: **(U)** `ExtModel.IsUtf8` of a `&str` argument
(rule (ii)(a); TR02, TR12, TR12a, TR13a, TR13b, TR20–TR22); **(F)** a final collection fits: TR12
the `Vec<&str>` of the pieces, TR13 `AcceptFits` (clause (1) the `Vec<&str>` of the essences, (2)
each `Accept` text under `usize::MAX` bytes, (3) at most `usize::MAX` values), TR14 the rejection
body in `isize::MAX` bytes, TR38 the lossy text of a non-UTF-8 body in `isize::MAX` bytes; the
premise of TR12 and clause (1) of TR13 are **patch-induced** (patch 23, unreachable in practice,
decision TRD12; upstream collects nothing), the bound of TR14 is shared with upstream's `format!`;
**(N)** element counts within `usize::MAX` (the Aeneas `Vec::push`; TR12a, TR13a, TR13b); **(R)**
TR13b, `start ≤ end ≤ value.len()` at char boundaries; **fits** (TR23, TR26, TR43) a `String` fits a
slice (`Defs.Skill.UsizeFits`, `Defs.Meta.VersionFits`); **(K)** TR43, the documented invariant
hypothesis that the keys of `base` are pairwise distinct (a Rust `HashMap` invariant the model's
entry list does not carry). The `_fail` companions show (U) of TR02, TR12a, TR20, TR21 and (F) of
TR12, TR13, TR14, TR38 needed for the model; those of TR12, TR12a and TR13 conclude some failure
(decision TRD15). Review rules (`transport/` values, TRD2, TRD3, TRD8, TRD9, TRD13): response bodies
appear only as the value returned (`ExtModel.textBody`, TR14); the opaque URI functions only
unopened, and TR24–TR26 hold for every (joint) outcome, as TR22 and TR23 did when they were signed
off, with `Authority` opaque as well (its model is exact since 2026-12-17, HVD3; the statements are
unchanged and were confirmed over it, HVD5). TR22 and TR23 now rest on the exact models of
`Authority::try_from`, `host` and `port_u16`; TR24–TR26 still depend on the opaque `Uri` functions
and now rest on the exact models of `host` and `port_u16`. Before, only this was assumed of the
three functions: they return without a panic, and their answer depends on their argument alone. TR43
gives the entries of the resulting `HashMap` up to their order and its `hash_builder` and allocator
only as those of `base`. Bugs H78, H79 (TR02) and H80 (TR14), H82 (TR22–TR26) and the recorded
behaviours TRSR-A5–A8, A10, B5–B14 and the trailing-dot behaviour (TRD22, TR23) are marked in their
rows.

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| TR01 | `validate_custom_header` | `Err(name)` exactly for `accept`, `mcp-session-id`, `last-event-id` up to ASCII case, else `Ok(())`; `MCP-Protocol-Version` and the SEP-2243 names pass (TRSR-A5). `patch-23`. | none | [`Theorems.http_header.validate_custom_header`](../proofs/Proofs/Internal/Transport/Common/HttpHeader.lean) | `apply_custom_headers` of the reqwest client (`common/reqwest/streamable_http_client.rs` line 67) and the Unix-socket client (`common/unix_socket.rs` line 159) |
| TR02 | `extract_scope_from_header` | `extractScope`: after the first `scope=` anywhere, any ASCII case (TRSR-A3, bug H78), a quoted value up to the next `"` (`None` without one), not unescaped (TRSR-A4, bug H79), else an unquoted value up to `,`, `;` or white space, `None` if empty or absent. `patch-23`. | (U) | [`Theorems.http_header.extract_scope_from_header`](../proofs/Proofs/Internal/Transport/Common/HttpHeader.lean) | the reqwest and Unix-socket clients (`required_scope`, TR36, TR37) |
| TR02 | `…` (`_fail`) | Off UTF-8: `undef` (Lean only). | not (U) | [`…extract_scope_from_header_fail`](../proofs/Proofs/Internal/Transport/Common/HttpHeader.lean) | — |
| TR12 | `split_unquoted` | The pieces of `splitUnquoted`: split at the delimiter outside double quotes, `\` escaping inside them, at least one piece. `patch-23`. | (U), (F) patch-induced | [`Theorems.tower.split_unquoted`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | tests only |
| TR12 | `…` (`_fail`) | Beyond (F), from `2^59` pieces: some failure. | not (F) | [`…split_unquoted_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| TR12a | `split_unquoted_ranges` (patch-only) | The byte ranges of those pieces (`splitUnquotedRanges`). `patch-23`. | (U), (N) | [`Theorems.tower.split_unquoted_ranges`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR12, TR13a, TR13b |
| TR12a | `…` (`_fail`) | Off UTF-8: some failure. | not (U) | [`…split_unquoted_ranges_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| TR12b | `unquoted_step` (patch-only) | The quoting step `unquotedStep` of the original closure. `patch-23`. | none | [`Theorems.tower.unquoted_step`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR12a |
| TR13 | `accepted_media_types` | The essences `acceptedMediaTypes` of the `Accept` values that are valid header text, in order: empty and non-`type/subtype` essences kept, a value with another byte skipped, an entry with an unacceptable `q` dropped (TRSR-A7). `patch-23`. | (F) `AcceptFits`, clause (1) patch-induced | [`Theorems.tower.accepted_media_types`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | the request handlers of `StreamableHttpService` (`tower.rs` lines 1999, 2137; not translated) |
| TR13 | `…` (`_fail`) | Beyond clause (1), from `2^59` kept essences, with at most `usize::MAX` values: some failure. | not (F) | [`…accepted_media_types_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| TR13a | `push_accepted_essences` (patch-only) | `essences` followed by the ranges of the value's kept essences (`acceptedRanges`). `patch-23`. | (U), (N) | [`Theorems.tower.push_accepted_essences`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR13 |
| TR13b | `accepted_essence_range` (patch-only) | The entry's essence range shifted by `start`, `None` with an unacceptable parameter (`essenceRange`). `patch-23`. | (U), (R), (N) | [`Theorems.tower.accepted_essence_range`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR13a |
| TR13c | `parameter_is_acceptable` (patch-only) | Never fails; for UTF-8, `true` without `=`, `false` exactly for a trimmed name `q`/`Q` with a zero weight. `patch-23`. | none | [`Theorems.tower.parameter_is_acceptable`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR13b |
| TR11 | `quality_is_acceptable` | `false` exactly for `0`, `0.`, `0.0`, `0.00`, `0.000`; any other text acceptable (TRSR-A6). `patch-23`. | none | [`Theorems.tower.quality_is_acceptable`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR13c |
| TR14 | `validate_protocol_version_header` | `Ok(())` without the header, or when its first value is valid header text and `allow_unknown` or a known version byte for byte; else `Err` of a 400 with the default head (no `Content-Type`) and the opaque body of the encoding message or of the unsupported-version message with the value echoed (TRSR-A8; TRSR-A9, bug H80). `patch-23`. | (F) | [`Theorems.tower.validate_protocol_version_header`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | PH08 `is_legacy_request` (`tower.rs` line 536; patch 27) |
| TR14 | `…` (`_fail`) | A rejection body over `isize::MAX` bytes: `panic`. | not (F) | [`…validate_protocol_version_header_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| TR19 | `jsonrpc_http_status` | 200 for a request, response or notification; for an error 400 for -32022, -32021, -32020, 400 for -32602 with malformed `_meta`, 404 for -32601, 200 otherwise (TRSR-A10). `ORIGINAL`. | none | [`Theorems.tower.jsonrpc_http_status`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | `serve_negotiated_request_directly` (`tower.rs` line 1722; not translated) |
| TR20 | `normalize_host` | `normalizeHost`: every leading and trailing `[`, then `]`, removed, ASCII `A`–`Z` lowercased (TRSR-B8). `patch-23`. | (U) | [`Theorems.tower.normalize_host`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR21, TR24 |
| TR20 | `…` (`_fail`) | Off UTF-8: `undef` (Lean only). | not (U) | [`…normalize_host_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| TR21 | `normalize_authority` | Host `normalizeHost`, port unchanged. `patch-23` (through TR20). | (U) | [`Theorems.tower.normalize_authority`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR22, `parse_host_header` (HV03) |
| TR21 | `…` (`_fail`) | Off UTF-8: `undef` (Lean only). | not (U) | [`…normalize_authority_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| TR22 | `parse_allowed_authority` | `allowedAuthority`: `None` if empty after `trim`; the normalized host and port of `Authority::try_from` if it parses; else the whole trimmed entry as a host without port (TRSR-B9); with the parse of the exact `Authority` model (HVD3; opaque when signed off; bug H82: in http 1.6.0 a port that is not a `u16`, such as `localhost:99999`, `localhost:` or `localhost:-1`, parses with no port; TRD25). `patch-23`. | (U) | [`Theorems.tower.parse_allowed_authority`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR23 |
| TR23 | `host_is_allowed` | `hostIsAllowed`: `true` for an empty list (TRSR-B10), else some entry with the host's string and no port or its port; an entry with a port never admits a host without one (TRSR-B13), an entry without port admits every port (bug H82), a host with a trailing dot is refused by an entry without the dot (an empty list admits it, TRSR-B10; TRD22). `patch-23`. | fits | [`Theorems.tower.host_is_allowed`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | `validate_dns_rebinding_headers` (HV05) |
| TR24 | `parse_origin_value` | `originValue?`: `None` if empty after `trim`, `Null` for `null` in any ASCII case, else the lowercased scheme, normalized host and port of a URI with scheme and authority, `None` otherwise; path, query and user information ignored (TRSR-B11); for every outcome of the opaque `Uri` parser (bug H82: an entry such as `http://localhost:99999` parses with no port; TRD25). `patch-23`. | none | [`Theorems.tower.parse_origin_value`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR25, `validate_origin_header` (HV04) |
| TR25 | `parse_allowed_origin` | `allowedOrigin?`: an entry ending in `:*` gives port `Any` for a rest without port (trimmed twice, TRSR-B12), `None` otherwise; else `Null`, a tuple with port `Exact` or `Unspecified`, or `None`, for every outcome of the opaque `Uri` parser (bug H82: in http 1.6.0 an entry such as `http://localhost:99999` parses with no port, so `Unspecified`; TRD25). `patch-23`. | none | [`Theorems.tower.parse_allowed_origin`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | TR26, `warn_on_portless_allowed_origins` (not translated) |
| TR26 | `origin_is_allowed` | `originIsAllowed`: some entry admits the origin (T08 for the port; an `Unspecified` port admits every port, bug H82); an empty list admits nothing (TRSR-B14). `patch-23`. | fits | [`Theorems.tower.origin_is_allowed`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | `validate_origin_header` (HV04) |
| TR38 | `json_rpc_body_preview` | `Borrowed("<empty>")` for an empty body, else `Owned` of the lossy text cut to its longest whole-char prefix of at most 256 bytes (`bodyPreview`; TRSR-B5, TRSR-B6). `ORIGINAL`. | (F) | [`Theorems.streamable_http_client.json_rpc_body_preview`](../proofs/Proofs/Internal/Transport/StreamableHttpClient.lean) | the client transport's error path (`streamable_http_client.rs` line 295; not translated) |
| TR38 | `…` (`_fail`) | A lossy text over `isize::MAX` bytes: `panic` (the model's bound). | not (F) | [`…json_rpc_body_preview_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpClient.lean) | — |
| TR43 | `negotiate_version_headers` | Not an initialization response: the default version and the headers unchanged; else the server's version `pv`, unchecked, and, if its text is a valid header value, the headers with `mcp-protocol-version` set to it, else unchanged (TRSR-B7); entries up to order, `hash_builder` and allocator those of `base` (TRD13). `ORIGINAL`. | fits, (K) | [`Theorems.streamable_http_client.negotiate_version_headers`](../proofs/Proofs/Internal/Transport/StreamableHttpClient.lean) | the client worker (not translated) |

**`Host` and `Origin` checks, private (patch 27)** —
[`Internal/Transport/StreamableHttpServer/Tower.lean`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean)
(`streamable_http_server/tower.rs`, the copy with translation patches 01–27; upstream lines: HV02
1061–1066, HV01 1303–1311, HV03 1313–1338, HV05 1340–1355, HV04 1357–1388; patched lines in the
paragraph "Line citations" of `Proofs/Transport/TowerChecks.lean`). Called by: HV01 by HV03, HV02 by
HV04 and HV05, HV03 and HV04 by HV05, HV05 by the async `handle` (line 1961, not translated). With
the companions C1–C6: 13 theorems, all `patch-27`. Signed off by the spec owner on 2026-12-18
together with the 12 top-level statements (decision HVD8) and proved on 2026-12-18. Definitions:
`Defs.Tower` in `Proofs/Defs/TowerChecks.lean` (12 definitions, among them `requestRejection`,
`requestHost`, `originRejection` and `Rejection.response`), signed off with the statements, over
those of TR20–TR26. **What the answers are relative to**: for a `Host` value the exact `Authority`
model; for the authority of the request URI the opaque `uriAuthority`, for every value of it; for an
`Origin` the opaque `Uri` parser, for every outcome, so no statement says which texts parse as a
URI; the body is the opaque `textBody` of the exact bytes of its text. **Premises**: **fits**, every
allowlist entry has at most `usize::MAX` bytes (met by every Rust `String`); **(U)**, the message is
UTF-8 (every `&str` is); **caller code**, the caller's `message.into()` returns. Exceptions, **not
premises**: the `tracing` event of each refusal; `MaxSizeReached` of `Builder::header` (HVD2);
**(I)** HV02. The marks O1–O13 and the bugs H91–H96 are those of the top-level section above.

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| HV02 | `forbidden_response` | The response `forbidden` of the converted message: 403, no header (O10). `patch-27`. | caller code; exception (I) | [`Theorems.tower.forbidden_response`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | HV04, HV05 |
| HV02 | `…` (`_fail`) | A failing conversion fails the call. `patch-27`. | the failing case | [`Theorems.tower.forbidden_response_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| HV01 | `bad_request_response` | The response `badRequest` of the message: 400 with `content-type: text/plain; charset=utf-8` (O10). `patch-27`. | (U) | [`Theorems.tower.bad_request_response`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | HV03 |
| HV01 | `…` (`_fail`) | Off UTF-8: `undef` (Lean only). `patch-27`. | not (U) | [`Theorems.tower.bad_request_response_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| HV03 | `parse_host_header` | `requestHost`: the normalized host and port of the first `Host` value (O1, bug H92), or without one of the URI's authority (O2, bug H93), user information dropped (O9, bug H94); else the 400 of the first failing check. `patch-27`. | none | [`Theorems.tower.parse_host_header`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | HV05 |
| HV05 | `validate_dns_rebinding_headers` | The one answer for every request head and configuration, `requestRejection`: `Ok(())`, or the response of the first failing check: `Host` not text, not an authority or missing (400), host not in the list (403), then, if the `Origin` is checked, not text, no origin or not in the list (403). `patch-27`. | fits (hosts, origins) | [`Theorems.tower.validate_dns_rebinding_headers`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | `handle` (not translated) |
| HV04 | `validate_origin_header` | `originRejection`: `Ok(())` if the `Origin` is not checked (empty list, flag not set), absent or let pass by the list; else the 403 of the first failing check. `patch-27`. | fits (origins) | [`Theorems.tower.validate_origin_header`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | HV05 |
| C1 | HV05 (`Ok` iff) | A request passes exactly when it has a host that passes the list and its `Origin`, if checked and present, passes too. `patch-27`. | as HV05 | [`Theorems.tower.validate_dns_rebinding_headers_eq_ok_iff`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| C2 | HV04 (enforced empty list) | Every present `Origin` is refused. `patch-27`. | the case | [`Theorems.tower.validate_origin_header_spec_of_enforced_nil`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| C3 | HV04 (no `Origin`) | Passes this check, whatever the configuration (O4). `patch-27`. | the case | [`Theorems.tower.validate_origin_header_spec_of_firstHeaderValue_eq_none`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| C4 | HV06 with HV05 | The default configuration lets pass exactly the requests whose host, as text after normalization (HV03; bugs H94, H95), is `localhost`, `127.0.0.1` or `::1`, on every port and with every `Origin` (O4, bug H91). `patch-27`. | none | [`Theorems.tower.validate_dns_rebinding_headers_spec_of_default`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| C5 | HV11 with HV04 | After `disable_allowed_origins` no request is refused for its `Origin`. `patch-27`. | none | [`Theorems.tower.validate_origin_header_spec_of_disable_allowed_origins`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| C6 | HV06, HV08 with HV05 | The default configuration after `disable_allowed_hosts` lets every request with a usable host pass; the others get their 400. `patch-27`. | none | [`Theorems.tower.validate_dns_rebinding_headers_spec_of_default_disable_allowed_hosts`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |

**Protocol-header checks, private (PH hunks of patch 27)** —
[`Internal/Transport/StreamableHttpServer/Tower.lean`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean)
(`streamable_http_server/tower.rs`, the copy with translation patches 01–27; upstream lines: PH09
469–476, PH08 531–588 (with `uses_legacy_lifecycle`, `service.rs` lines 201–206), PH10 590–596, PH05
613–624, PH06 626–637, PH01 640–669, PH02 671–720, PH03 728–752, PH04 761–785, PH07 968–979, PH11
990–1059; patched lines in the paragraph "Line citations" of `Proofs/Transport/TowerProtocol.lean`).
All eleven are private; called by: PH09, PH01 and PH02 by PH08; PH05 by PH01; PH06 by PH02 and PH04;
PH07 by PH02, PH03 and PH11; all but PH06 and PH07 also by the async handlers (not translated). With
the companions PHC1–PHC6 (PHD17, PHD18): 22 theorems, all `patch-27` (none `ORIGINAL`). The
translation was signed off on 2026-12-19 (decision PHD15); the statements were signed off by the
spec owner on 2026-12-20 (decision PHD24; the draft `specs/Drafts/ProtocolHeaders.lean` at
`a9cb224`, removed at incorporation) and proved on 2026-12-20. Definitions: `Defs.Tower` in
`Proofs/Defs/TowerProtocol.lean` (among them `metaVersionRefusal`, `legacyRequestAnswer`,
`standardHeadersAnswer` and `ProtocolRefusal.response`; the handshake method spelled
`Defs.ModelRest.initializeMethod`, PHD19), with those of `TowerChecks.lean` and `TowerHttp.lean`.
**What the answers are relative to** (rule "Protocol-header values" of
[`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md); PHD8, PHD16, PHD20): the stored `_meta` of a
request, the opaque `ExtModel.extensionsRequestMeta` (PH02, PH04, PH08, PH09), with the decoding of
stored client capabilities (`ExtModel.decodeClientCapabilities`); the body of a JSON-RPC error
response, the opaque `ExtModel.jsonRpcErrorBody` of the exact error value (PH01–PH08, PH11); the
text bodies of TR14 and PH10; the tail of PH11, the opaque `ExtModel.toolsCallName` and
`ExtModel.standardHeadersOutcome`, for every outcome (PHD1: `mcp_headers::validate_request_headers`
is not covered), so PH11 is exact for its version gate and its `initialize` branch only; no
statement says what these values are for a given argument. **Premises**: **(K)** every key of the
stored `_meta` of a request fits a slice, and **(V)** a JSON string under its version key fits a
slice (Lean-side size bounds on the opaque value that every Rust map meets; PHD16, PHD21); **(H)**
the version of a handshake request fits a slice and, if borrowed, is UTF-8; **(U)** the body version
is UTF-8 (every `&str` is); **(F)** the TR14 rejection body fits a Rust `String` (the premise of
TR14); **caller code**, the caller's `message.into()` returns (PH05–PH07), and the schema closure
returns `schema` for the tool name, required only above the version gate, on the tail, when
`ExtModel.toolsCallName` gives a name (PH11; PHD17); **tool name**, the case premise
`ExtModel.toolsCallName message = some toolName` of the failure companion of PH11, which says
nothing about which messages have a name and has a Rust witness only (PHD20, PHD26). Exceptions,
**not premises**: the `tracing` event of PH01 (PH01, PH08); the `join` overflow of the missing-key
message (PH02, PH08; unreachable); a stack overflow in the serialization of a deeply nested message
or in the checks of a deeply nested tool schema (PH11); the abort of `Arc::clone` of a text id;
`MaxSizeReached` of `Builder::header` (HVD2); **(I)** PH05–PH07 (the caller's `message.into()`) and
PH11 (the schema closure `tool_schema`, a caller `Fn`): side effects outside its argument or state,
or a result that depends on anything else (PHD19); **(P)** PH11 (a caller `Drop` of the closure that
panics). Not covered (PHD1): the async handlers, so the order and repetition of the checks (O14,
O17) rest on reading. The marks O1–O22 are the observations of the PH hunks (evidence file,
"Observations for the owner (PH hunks of patch 27)"; classified by the spec owner, PHD13, PHD28:
bugs H97 (O1), H98 (O9 with O10), H99 (O12) and recorded behaviours,
[`../docs/FINDINGS.md`](../docs/FINDINGS.md)).

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| PH09 | `message_has_per_request_protocol_version` | `hasMetaVersion`: `true` exactly for a request whose stored `_meta` holds a JSON string under the version key, the handshake request included (O11); `false` for a notification (O5), a response and an error. `patch-27`. | (K) | [`Theorems.tower.message_has_per_request_protocol_version`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | PH08; the async handlers (not translated) |
| PH08 | `is_legacy_request` | `legacyRequestAnswer`: TR14 with PH09 as `allow_unknown`, PH01 for the handshake request, PH02; then `Ok(true)` for a handshake request (O13); else not legacy if the stored `_meta` misses no key required for 2026-07-28 (a JSON string version and client capabilities that decode; O16), else legacy exactly when the `_meta` version, the first header text or `2025-03-26`, in this order, sorts before `2026-07-28` as text (O1, bug H97; O9, bug H98). `patch-27`. | (F), (K), (V), (H) | [`Theorems.tower.is_legacy_request`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | the async handlers (not translated) |
| PH10 | `method_not_allowed_response` | `methodNotAllowed`: 405, the one header `allow: POST` (O12, bug H99), the text "Method Not Allowed". `patch-27`. | none | [`Theorems.tower.method_not_allowed_response`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | the async `handle_get` and `handle_delete` (not translated) |
| PH05 | `invalid_request_jsonrpc_response` | `jsonRpcBadRequest` of the error -32600 with the id (none: no `id` member, O15) and the converted message: 400, `content-type: application/json`, the opaque body `jsonRpcErrorBody`. `patch-27`. | caller code; exception (I) | [`Theorems.tower.invalid_request_jsonrpc_response`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | PH01; the async handlers (not translated) |
| PH05 | `…` (`_fail`) | A failing conversion fails the call. `patch-27`. | the failing case | [`Theorems.tower.invalid_request_jsonrpc_response_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| PH06 | `invalid_params_jsonrpc_response` | As PH05 with -32602. `patch-27`. | as PH05 | [`Theorems.tower.invalid_params_jsonrpc_response`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | PH02, PH04 |
| PH06 | `…` (`_fail`) | As PH05. `patch-27`. | the failing case | [`Theorems.tower.invalid_params_jsonrpc_response_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| PH01 | `validate_header_matches_init_body` | `handshakeHeaderRefusal`: `Ok` without the header or with a first value (O9, bug H98) that is header text equal to the body version byte for byte (O8; O11); else -32600, "not valid UTF-8" for a value that is not header text (O2, O3), else the mismatch message with both texts (O7). `patch-27`. | (U) | [`Theorems.tower.validate_header_matches_init_body`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | PH08; the async handlers (not translated) |
| PH01 | `…` (`_fail`) | Off UTF-8 and a mismatch: `undef` (Lean only). `patch-27`. | not (U) | [`Theorems.tower.validate_header_matches_init_body_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| PH02 | `validate_request_protocol_version_meta` | `metaVersionRefusal`: `Ok` for a notification, a response, an error or the handshake request (O5, O11); without a `_meta` version, -32602 with the missing keys if the request is `server/discover` (O4) or the first header value is text from 2026-07-28 on as text (O1, bug H97), else `Ok`; with one, -32020 without a header text (O2) or for a text that differs byte for byte (O7, O8). `patch-27`. | (K), (V) | [`Theorems.tower.validate_request_protocol_version_meta`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | PH08; the async handlers (not translated) |
| PH03 | `validate_required_protocol_header` | `requiredHeaderRefusal`: with `stateless_protocol_metadata_required`, a request other than the handshake request with no `MCP-Protocol-Version` value of any kind gets -32020 (O2, O4); else `Ok`. `patch-27`. | none | [`Theorems.tower.validate_required_protocol_header`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | the async handlers (not translated) |
| PH04 | `validate_required_protocol_meta` | `requiredMetaRefusal`: with the flag, a request other than the handshake request and `server/discover` without a `_meta` version gets -32602 (O4, O5); else `Ok`. `patch-27`. | (K) | [`Theorems.tower.validate_required_protocol_meta`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | the async handlers (not translated) |
| PH07 | `header_mismatch_jsonrpc_response` | As PH05 with -32020. `patch-27`. | as PH05 | [`Theorems.tower.header_mismatch_jsonrpc_response`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | PH02, PH03, PH11 |
| PH07 | `…` (`_fail`) | As PH05. `patch-27`. | the failing case | [`Theorems.tower.header_mismatch_jsonrpc_response_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| PH11 | `validate_standard_headers` | `standardHeadersAnswer`: `Ok` unless the first version value is header text from 2026-07-28 on as text (O10, O9, O1; bugs H97, H98); above that gate, for the handshake request the `Mcp-Method` check (no value: `Ok`; two or more, even identical: -32020; one: `Ok` if it is the method name byte for byte, else -32020); for a response or an error `Ok` (O21); for another request or a notification the opaque outcome, with the schema the closure returns for the tool name, if any (O18, O19, O22). `patch-27`. | caller code, only above the gate on the tail with a tool name (PHD17); exceptions (I), (P) | [`Theorems.tower.validate_standard_headers`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | the async handlers (not translated) |
| PH11 | `…` (`_fail`) | Above the gate, on the tail, with a tool name: the closure's failure fails the call. `patch-27`. | the failing case; the tool-name case premise (Rust witness only, PHD20) | [`Theorems.tower.validate_standard_headers_fail`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| PHC1 | PH01 (`Ok` iff) | `Ok` exactly without the header or with a first value that is header text equal to the body version. `patch-27`. | none | [`Theorems.tower.validate_header_matches_init_body_eq_ok_iff`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| PHC2 | PH03 (flag off) | `Ok` for every header map and message. `patch-27`. | the case | [`Theorems.tower.validate_required_protocol_header_spec_of_not_required`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| PHC3 | PH04 (flag off) | `Ok` for every message. `patch-27`. | the case | [`Theorems.tower.validate_required_protocol_meta_spec_of_not_required`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| PHC4 | PH11 (below the gate) | `Ok` for every message, and the closure is not called (O10, O9; bug H98). `patch-27`. | the case | [`Theorems.tower.validate_standard_headers_spec_of_not_required`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| PHC5 | PH08 (handshake request) | Every `Ok` answer is `Ok(true)`, whatever the body, `_meta` or header version (O13). `patch-27`. | (F), (K), (H) | [`Theorems.tower.is_legacy_request_spec_of_handshake`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |
| PHC6 | PH11 (equation) | Above the gate on the tail with a tool name, the closure's call on that name followed by the answer for its schema; otherwise the answer without a schema; for every outcome of the closure. `patch-27`. | none | [`Theorems.tower.validate_standard_headers_eq`](../proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean) | — |

**Enterprise-managed authorization checks, private (patch 28)** —
[`Internal/Transport/Auth/Enterprise.lean`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean)
(`transport/auth/enterprise.rs`; upstream lines at `7caec76`: EM01 562–580, EM04 590–595, EM03
732–736, EM02 738–743; patched lines, of the copy with patches 01–28: EM01 565–585, EM04 595–600,
EM03 738–742, EM02 744–749). All four are private; called by: EM02 by EM03 (through
`prim::all_scope_tokens`) and by `exchange_id_jag`; EM01 by `exchange_id_jag`; EM03 and EM04 by
`IdJagResponse::validate` and `ResourceTokenResponse::validate` (none of these callers translated,
EMD1). With the companions EMC1–EMC6 (EMD15): 10 theorems, EM01, EM03, EMC1–EMC4 and EMC6
`patch-28`, EM02, EM04 and EMC5 `ORIGINAL` (certified by `scripts/check-original-linkage.sh`,
locally and on GitHub CI). The translation was signed off on 2026-12-22 (decision EMD12); the
statements were signed off by the spec owner on 2026-12-23 (decision EMD16; the draft
`specs/Drafts/Enterprise.lean` at `382b783`, removed at incorporation) and proved on 2026-12-23.
Definitions: `Defs.Enterprise` in `Proofs/Defs/Enterprise.lean` (`endpointCheck`,
`isAllowedEndpoint`, `isEndpointLoopback`, `isExactResource`, `isScopeToken`, `scopeParts`,
`isWellFormedScope`), reusing `Defs.Net`, `Defs.MetadataResolver.ipv4LoopbackPrefix` and
`Defs.Text.eqIgnoreAsciiCase` (EMD15). **What the answers are relative to**: EM01 to the opaque
values of `url 2.5.9`, `ExtModel.urlParse`, `urlHost`, `urlScheme`, `urlUsername`, `urlPassword` and
`urlFragment`, unopened (review rule of the seven opaque `url` values of
[`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md), EMD7): which strings parse, and to which
components, is not stated; EM03 to the order of the elements of the set and its hash builder
`ExtModel.randomState` (rules "`randomState`" and "`HashSet` order", EMD8): the `Some` result is
stated up to order (`List.Perm`), and nothing about the hash builder; EM02 and EM04 to nothing
opaque. **Premises**: none for EM01–EM04, EMC3, EMC4 and EMC6; **the case** for EMC1, EMC2 and EMC5,
hypotheses on their own arguments (for EMC1 and EMC2 on the opaque `url` values) that select inputs
and assert no fact of the parser; the cases of EMC1 and EMC2 have Rust witnesses only (values of the
`em_*` tests of patch 02), that of EMC5 also a Lean witness, the empty `Vec` (EMD13, EMD19); EMC1
also a call that returns `Ok(())`. Exceptions, **not premises** (keys of "Request-state codec,
top-level public API" above, and one key defined here; EMD14): **allocation** (EM01, EMC2, EMC6: the
parser builds the serialization of the URL; EM03, EMC3, EMC4: the table of the set); **(N)** EM03,
EMC3, EMC4 (the set of `prim::split_space_set`, whose `RandomState::new` panics if the operating
system's random source fails; accepted on 2026-12-23, EMD14, as for TRR01 and PRR01); **`url`
parser** (defined for this section, EMD14): a panic inside `Url::parse` or the five component
readers that EM01 calls (`host`, `scheme`, `username`, `password`, `fragment`) is not covered (EM01,
EMC2, EMC6; EMC1 covers only calls that return `Ok(())`). EM02, EM04, EMC1 and EMC5 have none. The
marks O1–O25 are the observations of patch 28 (evidence file, "Observations for the owner (patch
28)"; classified by the spec owner, EMD17: O1–O5, O8–O15 and O25 recorded behaviours,
[`../docs/FINDINGS.md`](../docs/FINDINGS.md); O6, O7 and O16–O24 neutral facts outside the covered
targets, EMD9, EMD17).

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| EM01 | `validate_endpoint` | `endpointCheck`: the parse error "invalid endpoint URL" exactly when `Url::parse` refuses the value; else `Ok(())` exactly when the scheme is `https`, or `http` with a loopback host (`localhost` in any ASCII letter case, `127.0.0.0/8`, `::1`), and the username is empty and there is no password and no fragment; else the refusal "endpoint must use HTTPS or HTTP loopback without userinfo or fragments" (O1–O5, O8, O9, O25). `patch-28`. | none; exceptions allocation, `url` parser | [`Theorems.enterprise.validate_endpoint`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean) | `exchange_id_jag` (async, not translated) |
| EM04 | `Resource::is_exact` | `isExactResource`: for `Single v`, `true` exactly when `v` equals the expected text byte for byte; for `Multiple vs`, exactly when `vs` is that one text (O14, O15). `ORIGINAL`. | none | [`Theorems.enterprise.Resource.is_exact`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean) | `IdJagResponse::validate`, `ResourceTokenResponse::validate` (not translated) |
| EM03 | `parse_scope` | `Some` exactly when every part between the spaces is a scope token (EM02) and no part repeats (`isWellFormedScope`); then the elements are the parts, each once, up to order (`List.Perm`; EMD8); so `None` for an empty part, a repeated part or a part with a byte outside `NQCHAR`, such as a tab, a newline or a no-break space (only the space separates) (O11–O13). `patch-28`. | none; exceptions allocation, (N) | [`Theorems.enterprise.parse_scope`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean) | `IdJagResponse::validate`, `ResourceTokenResponse::validate` (not translated) |
| EM02 | `is_scope_token` | `isScopeToken`: `true` exactly for a non-empty text whose every byte is 0x21, in 0x23–0x5B or in 0x5D–0x7E (`NQCHAR` of RFC 6749 section 3.3; O10). `ORIGINAL`. | none | [`Theorems.enterprise.is_scope_token`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean) | EM03 (through `prim::all_scope_tokens`); `exchange_id_jag` (async, not translated) |
| EMC1 | EM01 (`http` accepted) | If the value parses to `u` with the scheme `http` and EM01 returns `Ok(())`, the host of `u` is loopback (O2–O4). `patch-28`. | the case; a call that returns `Ok(())` | [`Theorems.enterprise.validate_endpoint_isEndpointLoopback_of_eq_ok`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean) | — |
| EMC2 | EM01 (`https`) | A value that parses to an `https` URL with an empty username, no password and no fragment gets `Ok(())`, whatever its host (O25). `patch-28`. | the case; exceptions as EM01 | [`Theorems.enterprise.validate_endpoint_eq_ok_of_https`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean) | — |
| EMC3 | EM03 (membership) | On `Some`, a text is an element exactly when it is a part, no two elements are equal, and each is a scope token. `patch-28`. | none; exceptions as EM03 | [`Theorems.enterprise.parse_scope_mem_iff`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean) | — |
| EMC4 | EM03 (empty text) | The empty text gives `None` (O11). `patch-28`. | none; exceptions as EM03 | [`Theorems.enterprise.parse_scope_empty`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean) | — |
| EMC5 | EM04 (empty `Multiple`) | An empty `Multiple` is never exact (O14). `ORIGINAL`. | the case | [`Theorems.enterprise.Resource.is_exact_multiple_nil`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean) | — |
| EMC6 | EM01 (three equivalences) | `Ok(())` exactly when the value parses to a URL that `isAllowedEndpoint` accepts; the parse error exactly when it does not parse; the refusal exactly when it parses to a URL that is not accepted. `patch-28`. | none; exceptions as EM01 | [`Theorems.enterprise.validate_endpoint_eq_ok_iff`](../proofs/Proofs/Internal/Transport/Auth/Enterprise.lean) | — |

**SSRF address guard** — [`Internal/Transport/Auth.lean`](../proofs/Proofs/Internal/Transport/Auth.lean)
(private associated functions of `AuthorizationManager`). Used by (all rows): the OAuth
metadata-URL SSRF check `is_allowed_metadata_url` (A06 below) and the resolved-address filter
`AddressClass::of` (`auth/metadata_resolver.rs`, N01).

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
| --- | --- | --- | --- | --- |
| A02 | `is_disallowed_metadata_ipv4` | `true` exactly for addresses in `10/8`, `172.16/12`, `192.168/16`, `127/8`, `169.254/16`, `255.255.255.255`, `0.0.0.0`, `224/4`, `0/8`, `100.64/10`, `198.18/15`; `240.0.0.0/4` is not blocked (bug H8). | none | [`Theorems.auth.AuthorizationManager.is_disallowed_metadata_ipv4`](../proofs/Proofs/Internal/Transport/Auth.lean) |
| A01 | `embedded_ipv4` | `Some` of the IPv4 address carried in IPv4-mapped `::ffff:0:0/96`, NAT64 `64:ff9b::/96`, IPv4-compatible `::/96` (except `::`, `::1`) or 6to4 `2002::/16` form; `None` otherwise. | none | [`…AuthorizationManager.embedded_ipv4`](../proofs/Proofs/Internal/Transport/Auth.lean) |
| A03 | `is_disallowed_metadata_ipv6` | A02's verdict on the carried IPv4 address if A01 finds one; otherwise `true` exactly for `::1`, `::`, `ff00::/8`, `fe80::/10`, `fc00::/7`, `2001::/32`, `64:ff9b:1::/48`. | none | [`…AuthorizationManager.is_disallowed_metadata_ipv6`](../proofs/Proofs/Internal/Transport/Auth.lean) |
| C04 | A01, A03, A02 | `is_disallowed_metadata_ipv6(a)` is the same computation as `is_disallowed_metadata_ipv4(v)`. | `embedded_ipv4(a)` returned `Some(v)` | [`…is_disallowed_metadata_ipv6_eq_of_embedded_ipv4_eq_ok_some`](../proofs/Proofs/Internal/Transport/Auth.lean) |
| C04 | A03 (corollary) | An IPv6 address that writes a blocked IPv4 address in mapped, NAT64, compatible or 6to4 form is blocked. | the IPv4 address is blocked (A02 list); the form | [`…is_disallowed_metadata_ipv6_of_ipv4Disallowed`](../proofs/Proofs/Internal/Transport/Auth.lean) |

**OAuth metadata-URL and issuer checks (patch 06)** —
[`Internal/Transport/Auth/AuthMetadata.lean`](../proofs/Proofs/Internal/Transport/Auth/AuthMetadata.lean)
(private functions of `AuthorizationManager`; 79 statements, signed off and proved 2026-11-27;
readable model `Defs.AuthMetadata`). The main guarantee per target is below; the file also has the
failure companions (showing where each premise is needed), the laws of the model and the compositions
(e.g. every URL `resolve_resource_metadata_url` returns is HTTP(S) and same-origin or allowed by
A06, and never an `https` downgrade). Assumption keys as in the file: **(U)** string arguments are
UTF-8, **(B)/(T)/(C)** URL hosts are UTF-8, **(S)/(D)** strings fit in memory, **(R)** a received issuer is UTF-8 when one was recorded, **(H)** an
`http`/`https` base URL (decision AD8, no-failure statements only), **(AD7)** a discovery URL of
at most `u32::MAX` bytes (no-failure statements only). Bugs H9–H16: formal/docs/FINDINGS.md "Bugs
found".

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
| --- | --- | --- | --- | --- |
| A04 | `is_http_url` | `true` exactly for an `http`/`https` URL with a host. | none | [`…AuthorizationManager.is_http_url`](../proofs/Proofs/Internal/Transport/Auth/AuthMetadata.lean) |
| A05 | `is_disallowed_metadata_host` | `true` exactly for a cloud-metadata name (three names, H16), a `localhost` name, or an IP literal whose class (N01) is not `Public` (H11). | (U) | [`…AuthorizationManager.is_disallowed_metadata_host`](../proofs/Proofs/Internal/Transport/Auth/AuthMetadata.lean) |
| A06 | `is_allowed_metadata_url` | `false` unless HTTP(S) with a host; a disallowed host (A05) is allowed only if it is a `Private` literal with `allow_private` (H10) or a loopback host from a loopback base; any other host is allowed (H12: refuses some IP-literal targets, and a `localhost` name from an IPv6-embedded `127/8` base, that the resolver accepts; never looser for IP literals). | (T), (B) | [`…AuthorizationManager.is_allowed_metadata_url`](../proofs/Proofs/Internal/Transport/Auth/AuthMetadata.lean) |
| A07 | `resolve_resource_metadata_url` | `Some u` exactly for the trimmed value parsed (or joined to the base) to an HTTP(S) URL that is same-origin, or not an `https` downgrade and allowed by A06; else `None`. | (H), (B), (C) | [`…AuthorizationManager.resolve_resource_metadata_url`](../proofs/Proofs/Internal/Transport/Auth/AuthMetadata.lean) |
| A08 | `check_authorization_response_issuer` | The RFC 9207 check: `AuthorizationFailed` if no issuer was recorded but one is required or received; `MissingIssuer` if required and absent; `Mismatch` with both strings unless byte-identical. | (S), (R) | [`…AuthorizationManager.check_authorization_response_issuer`](../proofs/Proofs/Internal/Transport/Auth/AuthMetadata.lean) |
| A09 | `check_authorization_metadata_issuer` | Compares the metadata issuer with the explicit or derived (RFC 8414 / OIDC form) expected issuer up to a root `/` (H15): `MissingIssuer` if the metadata has none (unless `allow_missing_issuer`), `Mismatch` with both strings if they differ (H9: recorded issue under private disclosure). | (U), (S), (D), (AD7) | [`…AuthorizationManager.check_authorization_metadata_issuer`](../proofs/Proofs/Internal/Transport/Auth/AuthMetadata.lean) |
| A10 | `check_resource_metadata_resource` | `MissingResource`, `ResourceNotAUrl`, `ResourceHasFragment`, `ResourceMismatch` in that order; `Ok` iff it parses as a URL without fragment that is valid for the base (H13). | (S) | [`…AuthorizationManager.check_resource_metadata_resource`](../proofs/Proofs/Internal/Transport/Auth/AuthMetadata.lean) |

**SEP-2243 header-value encoding (patch 07)** —
[`Internal/Transport/Common/McpHeaders.lean`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean)
(private functions of `transport/common/mcp_headers.rs`; 39 statements, signed off and proved
2026-11-28; readable model `Defs.McpHeaders`). The file also has the failure companions, the laws
of the model and the compositions (round trip, header safety, unchanged exactly when not wrapped,
the 77 `tchar`s, exactly which header values decode). Assumption keys as in the file: **(E)** the
wrapped value fits in `isize::MAX` bytes (corollary (E'): length at most `isize::MAX / 2`),
**(U)** a value that is not a Base64 sentinel is UTF-8 (approved conditional form; corollary
(U*): UTF-8), **(D)** the decode buffer fits (corollary (D'): length at most `isize::MAX`). Bugs
H17–H18: formal/docs/FINDINGS.md "Bugs found".

| ID | Rust function | Guarantee | Assumptions | Lean theorem |
| --- | --- | --- | --- | --- |
| G01 | `requires_base64` | `true` exactly for a non-empty value with a leading or trailing SP/HTAB, a byte outside printable ASCII, or the sentinel shape `=?base64?`…`?=`. | none | [`Theorems.mcp_headers.requires_base64`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) |
| G02 | `is_tchar` | `true` exactly for the 77 RFC 9110 `tchar`s (VCHAR minus the 17 delimiters). | none | [`Theorems.mcp_headers.is_tchar`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) |
| G03 | `encode_header_value` | the value unchanged if G01 is `false`, else `=?base64?` + padded standard Base64 + `?=`; never rejected by `HeaderValue::from_str`; injective; panics exactly when the wrapped value exceeds `isize::MAX` bytes. | (E) | [`Theorems.mcp_headers.encode_header_value`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) |
| G04 | `decode_header_value` | for a sentinel, `Some` of the decoded value if it is strict padded standard Base64 of UTF-8, else `None`; any other value unchanged; decoding an encoded value gives it back (H17: accepts more than the encoder produces). | (U), (D) | [`Theorems.mcp_headers.decode_header_value`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) |

**x-mcp-header annotation checks and request helpers, private and crate-internal (patch 30)** —
[`Internal/Transport/Common/McpHeaders.lean`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean)
(`transport/common/mcp_headers.rs`, the second section of the file; PA01 and PA05–PA07 are compiled
only with the cargo feature `client-side-sse`; upstream lines at `7caec76`: PA08 34–46, PA09 49–56,
PA02 112–116, PA03 118–138, PA04 141–149, PA10 152–154, PA01 163–200, PA05 207–218, PA06 222–227,
PA07 230–238; patched lines, of the copy with patches 01–30: PA08 34–53, PA09 65–77, PA02 131–135,
PA03 137–151, PA04 187–194, PA10 213–216, PA01 237–251, PA05 288–292, PA06 319–326, PA07 345–355).
All ten are private but PA01 (`pub(crate)`); their callers outside PA01–PA10
(`standard_request_headers`, `validate_request_headers` and `cache_tools_from_response` of
`streamable_http_client.rs`) are not translated (PAD1). With the companions PAC1–PAC5 (PAC3 kept,
PAD15; PAC5 added, PAD16, in the form of PAD17): 15 theorems, all `patch-30` but PAC5, which is
about the definitions alone; none of the ten functions translates from the unmodified source. The
translation was signed off on 2026-12-28 (decision PAD12); the statements were signed off by the
spec owner on 2026-12-28 (decision PAD18; the draft `specs/Drafts/ParamHeaders.lean` at `c186c76`,
removed at incorporation) and proved on 2026-12-28; the spec theorems `<function>_spec` and the
companions are in
[`Proofs/Transport/McpHeaders/ParamHeaders.lean`](../proofs/Proofs/Transport/McpHeaders/ParamHeaders.lean).
Definitions: `Defs.ParamHeaders` in `Proofs/Defs/ParamHeaders.lean` (among them `extractName`,
`primitiveText`, `annotations`, `annotationsUnder`, `headerAnnotations`, `valueAt`,
`validationResult`, `ValidAnnotations`, `offChainInSchema`, `offChainInMap`, `offChainInValue`,
`ScanReaches` and `keyClass`), reusing `Defs.utf8Bytes`, `Defs.Skill.UsizeFits`,
`Defs.Meta.KeysFit`, `Defs.Sampling.MessageFits`, the G02 definition `Defs.McpHeaders.isTchar` and
`Defs.MetadataResolver.asciiToLower` (PAD15). **What the answers are relative to**: the model of
`serde_json::Map`, whose `entries` are, for every Rust map, in ascending byte order of the keys,
with distinct keys (PA02–PA04 give their lists, and PA01 checks its annotations, in that order; a
lookup gives the value of the first entry with the key); PA09 to `ExtModel.jsonNumberText` for a
number, which writes a float through the opaque `ExtModel.f64JsonText`
([`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md), "The float rule"; integers are exact); PA01
and PAC4 to `ExtModel.strDebug` in the type message, whose non-ASCII escapes depend on the opaque
`ExtModel.nonAsciiDebugEscaped` (every ASCII character is exact). PA01 and PAC4 also reach
`ExtModel.randomState`, the hash builder of the set `seen`, which they drop unread, and
`ExtModel.sipHash13` only in the `BuildHasher` that the model of `HashSet::insert` does not use; no
statement depends on the order of `seen` (rule "`HashSet` order"); through `Value` every statement
reaches the float carrier `ExtModel.F64Carrier`, which none inspects. **Premises** (Lean-only size
bounds that every Rust value meets; none is about the callers): **(K)** keys fit (`KeysFitIn`: every
key of every object inside the value has at most `usize::MAX` bytes; sufficient); **(T)** texts fit
(`TextsFitIn`: (K), and every string inside the value has at most `usize::MAX` bytes; sufficient);
**(K1)** and **(S1)** (PA08: the keys of `params` fit, sufficient; the returned name fits, exact)
and **(S2)** (PA09: a string value fits, exact); **(C)** the chain fits (`ChainFits`,
`AnnotationsFit`: every path at most `usize::MAX` names, at most `usize::MAX` annotations; the bound
of the Aeneas `Vec::push`, PAD13); **(J)** path texts fit (`PathTextsFit`, PA01: the path of every
annotation, joined with `.`, has at most `isize::MAX` bytes; sufficient) and **(M)** the message
fits (`FaultFits`, PA01: the message of the first failing annotation has at most `isize::MAX` bytes;
exact). Exceptions, **not premises** (["What you must trust"](#what-you-must-trust)): **(W)** stack
depth (PAD3, PAD4): PA01–PA07, PA10 and PAC2–PAC4; **allocation** (allocation failure, in any model,
and a "capacity overflow" panic that Rust's amortized growth may reach before the final length does,
not modelled): PA01–PA04, PA08, PA09 and PAC4 (PA05–PA07, PA10 and PAC1–PAC3 allocate nothing);
**(N)** the panic of `RandomState::new` when the random source fails, for the set `seen` (PA01,
PAC4; PAD14); PAC5, about the definitions alone, has none. The marks O1–O15 are the observations of
patch 30 (evidence file, "Observations (patch 30)"; classified by the spec owner, PAD19: O1–O9, O12
and O15 recorded behaviours, [`../docs/FINDINGS.md`](../docs/FINDINGS.md); O10, O11, O13 and O14
neutral facts outside the covered targets; O4 with the sentence of PAD20).

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| PA08 | `extract_name` (34–46) | `extractName`: `None` without `params`; otherwise the member chosen by the method, compared byte for byte with the three tables (`name` for `tools/call` and `prompts/get`, `uri` for `resources/read`, `resources/subscribe` and `resources/unsubscribe`, `taskId` for `tasks/get`, `tasks/update` and `tasks/cancel`; `nameKey`): `Some` of its string as it is (letter case and spaces kept, the empty string included); `None` for every other method, and when `params` is not an object, has no such member or the member is not a string (O8). `patch-30` (N, G). | (K1); (S1); exception allocation | [`Theorems.mcp_headers.extract_name`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`extract_name_spec`) | `standard_request_headers`, `validate_request_headers` (not translated) |
| PA09 | `primitive_to_string` (49–56) | `primitiveText`: `Some` of a string as it is, of `true` or `false` for a boolean, of `ExtModel.jsonNumberText n` for a number (integers in decimal, a float as the opaque `ExtModel.f64JsonText`; the translated configuration, without `arbitrary_precision`, O9); `None` for `null`, an array and an object. `patch-30` (P). | (S2); exception allocation | [`Theorems.mcp_headers.primitive_to_string`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`primitive_to_string_spec`) | `standard_request_headers`, `validate_request_headers` (not translated) |
| PA02 | `property_annotations` (112–116) | `annotations`: from the value of the root's `properties`, every property reached through `properties` members alone whose schema has the key `x-mcp-header`, with its path, its schema and its header (any JSON value, O3), in pre-order, each map in the order of the `Map` model (O5); not a key `x-mcp-header` of the root, nor annotations inside a `properties` value that is not an object (O1) or reached through any other key. `patch-30` (through PA03). | (K); (C); exceptions (W), allocation | [`Theorems.mcp_headers.property_annotations`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`property_annotations_spec`) | PA01, PA04 |
| PA03 | `collect_property_annotations` (118–138) | The path returned as it was; `out` extended by `annotationsUnder path properties`, its earlier elements unchanged: the annotations under `properties` (an object; none for any other value or `None`, O1), each with the names of `path` followed by those of its own path, whatever its header's JSON value (O3), in pre-order (O5). `patch-30` (C, G). | (K) for `properties`; (C) with the prefix and `out`; exceptions (W), allocation | [`Theorems.mcp_headers.collect_property_annotations`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`collect_property_annotations_spec`) | PA02; itself |
| PA04 | `param_header_annotations` (141–149) | `headerAnnotations`: of the annotations of PA02, in the same order, exactly those whose header is a non-empty string, each as its path and its header, read as bytes; no token, duplicate or type check, nothing trimmed (O1, O3, O5). `patch-30` (H). | (T); (C); exceptions (W), allocation | [`Theorems.mcp_headers.param_header_annotations`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`param_header_annotations_spec`) | `standard_request_headers`, `validate_request_headers` (not translated) |
| PA10 | `value_at` (152–154) | `valueAt`: the member lookup of each key of the path in turn, by its exact bytes (letter case and spaces at the ends count); `None` at the first missing key or at a value that is not an object (an array, also with a key that reads as an index, or a scalar); the empty path gives `Some(arguments)` (O15). `patch-30` (V, G). | (K); exception (W) | [`Theorems.mcp_headers.value_at`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`value_at_spec`) | `standard_request_headers`, `validate_request_headers` (not translated) |
| PA01 | `validate_param_header_annotations` (163–200) | `validationResult`, in the Rust order of the checks (O7): the root message when the root has the key `x-mcp-header`; else the off-chain message when the scan of PA05 finds an annotation off the chain (O1, O2); else the message of the first annotation of PA02 whose header is not a string, is empty, has a character that is not an RFC 9110 `tchar` (G02; nothing trimmed, O3), equals an earlier one after ASCII lower-casing (one set `seen`, O4, O5) or whose schema's `type` is not `string`, `integer` or `boolean` (O6); else `Ok(())`; the seven messages restated, the path joined with `.` as written; no bound on the number or length of annotations, names or paths (O12). `patch-30` (A; through PA02 and PA05). | (T); (C); (J); (M); exceptions (W), allocation, (N) | [`Theorems.mcp_headers.validate_param_header_annotations`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`validate_param_header_annotations_spec`) | `cache_tools_from_response` of `streamable_http_client.rs` (not translated) |
| PA05 | `has_off_chain_annotation` (207–218) | `offChainInSchema`: `true` exactly when an entry, in the order of `entries`, is `x-mcp-header` with the chain flag cleared, or holds an annotation off the chain: through the member values of `properties`, keeping the flag (PA06), and with the flag cleared through those of `$defs`, `definitions`, `dependencies`, `dependentSchemas` and `patternProperties` (member names not tested, O2) and the value of any other key but `default`, `const`, `enum`, `examples` and `dependentRequired` (PA07); unknown keys and keys that differ from `x-mcp-header` only in letter case are scanned (O1). `patch-30` (O). | (K); exception (W) | [`Theorems.mcp_headers.has_off_chain_annotation`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`has_off_chain_annotation_spec`) | PA01, PA07 |
| PA06 | `schema_map_has_off_chain_annotation` (222–227) | `offChainInMap`: for an object, `true` exactly when one of its member values, in the order of `entries`, holds an annotation off the chain as a subschema with the given flag (PA07); the member names are not tested; `false` for a value that is not an object (O1). `patch-30` (O). | (K); exception (W) | [`Theorems.mcp_headers.schema_map_has_off_chain_annotation`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`schema_map_has_off_chain_annotation_spec`) | PA05 |
| PA07 | `subschema_has_off_chain_annotation` (230–238) | `offChainInValue`: an object is scanned as a schema with the given flag (PA05); an array is `true` exactly when one of its items, in order, holds an annotation off the chain with the flag cleared (nested arrays included); `null`, a boolean, a number and a string give `false` (O1). `patch-30` (O). | (K); exception (W) | [`Theorems.mcp_headers.subschema_has_off_chain_annotation`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`subschema_has_off_chain_annotation_spec`) | PA05, PA06; itself |
| PAC1 | PA10 (empty path) | The empty path gives `Some(arguments)` (O15). `patch-30` (V). | none | [`Theorems.mcp_headers.value_at_eq_ok_some_of_val_eq_nil`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`value_at_eq_ok_some_of_val_eq_nil`) | — |
| PAC2 | PA10 (a path `p ++ q`) | `value_at` on the keys of `p` followed by those of `q` is the call on `p`, then, if it gives `Some(w)`, the call on `q` from `w`, and `None` if it gives `None`: an equation of two computations, failure included (O15). `patch-30` (V). | none; exception (W) | [`Theorems.mcp_headers.value_at_append`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`value_at_append`) | — |
| PAC3 | PA05 (what the scan finds) | `true` exactly when the scan, started on the schema with the given flag, reaches with the flag cleared an object that has the key `x-mcp-header` (`ScanReaches`, with the key table `keyClass`); started with the flag set, as PA01 does, an annotation is off the chain exactly when the way to it is not made only of `properties` members (O1, O2). `patch-30` (O). | (K); exception (W) | [`Theorems.mcp_headers.has_off_chain_annotation_eq_true_iff_scanReaches`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`has_off_chain_annotation_eq_true_iff_scanReaches`) | — |
| PAC4 | PA01 (accepted schemas) | `Ok(())` exactly when `ValidAnnotations`: the root has no key `x-mcp-header`, no annotation is off the chain, every annotation of PA02 is a non-empty string of RFC 9110 `tchar`s (G02) on a property whose `type` is `string`, `integer` or `boolean`, and the ASCII-lower-cased headers are pairwise distinct (O1–O6, O12; O7 for context). `patch-30` (A). | as PA01 | [`Theorems.mcp_headers.validate_param_header_annotations_eq_ok_iff`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`validate_param_header_annotations_eq_ok_iff`) | — |
| PAC5 | PA04, PA01 (definitions only) | For a schema that PA01 accepts (`ValidAnnotations`, PAC4), `headerAnnotations` (PA04) is every annotation of PA02, in order, each as its path and the bytes of its header as written (none skipped, nothing trimmed), and these headers are pairwise distinct up to ASCII case (O1, O3, O4, O5; PAD16, PAD17). No linkage: about the definitions alone; that the header names built from these headers compare case-insensitively is recorded from reading in O4 (PAD20), not stated here. | none beyond `ValidAnnotations` | [`Theorems.mcp_headers.headerAnnotations_eq_map_and_nodup_of_validAnnotations`](../proofs/Proofs/Internal/Transport/Common/McpHeaders.lean) (`headerAnnotations_eq_map_and_nodup_of_validAnnotations`) | — |

**Request-state codec, Phase 1 (patched copy)** —
[`Internal/Model/RequestState.lean`](../proofs/Proofs/Internal/Model/RequestState.lean)
(private associated functions of `RequestStateCodec`; E09a `rs1_fallbacks_verify` exists only in
the patched copy: patch 01 moves the rs1 fallback loop of `open_rs1_at` into it). The callers in
"Used by" are the public wrappers `open`/`open_with` (through `open_at`; verified as R07, R08),
`try_new` (verified as R06), `seal`/`seal_with` (through the private `seal_at`, translated with
patch 03; verified as R09, R10 through R10a) and `new_with_keyring` (verified as R15).
Assumption keys (the same in the file's docstring): **(T)** the MAC transcript fits in
`usize::MAX` bytes; **(C)** the `with_capacity` sum of the token (version, dots, Base64 lengths)
is at most `isize::MAX` bytes, the largest Rust `String` (`ExtModel.maxStringBytes`); **(D)** the
token has fewer than `usize::MAX` dots; **(F)** every rs1 fallback id is a key id: of the codec
(`CodecFallbacksKnown`, a keyring invariant that the keyring constructors establish: R15, R11,
R12 preserve `CodecValid`) for E09 and
E11, of the arguments (`FallbacksKnown`) for E09a; **(R1)**, **(R2)** the round-trip premises in
the S15 rows. `ad` is the associated data. HMAC means HMAC-SHA256 under `key` (opaque model).

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| E11 | `open_at` | Exactly `Defs.CodecState.openAt`: a token whose first `.`-component is `rs1` goes to E09, `rs2` to E10, anything else gives `MalformedFormat`. | (T); (F) for `rs1` tokens | [`Theorems.request_state.RequestStateCodec.open_at`](../proofs/Proofs/Internal/Model/RequestState.lean) | `open`, `open_with` |
| E07 | `seal_rs1` | Returns `"rs1." + b64(body) + "." + b64(tag)`, `tag` the HMAC of `transcriptV1(ad, body)`. | (T), (C) | [`…RequestStateCodec.seal_rs1`](../proofs/Proofs/Internal/Model/RequestState.lean) | `seal`, `seal_with` |
| E08 | `seal_rs2` | Returns `"rs2." + b64(kid) + "." + b64(body) + "." + b64(tag)`, `tag` the HMAC of `transcriptV2(kid, ad, body)`; any kid is accepted. | (T), (C) | [`…RequestStateCodec.seal_rs2`](../proofs/Proofs/Internal/Model/RequestState.lean) | `seal`, `seal_with` |
| E09 | `open_rs1_at` | Exactly `openRs1`: `MalformedFormat`, `UnknownKeyId` (keyring without rs1 fallback), `InvalidEncoding`, `IntegrityCheckFailed`, in the error order of plan Section 3, then E01 on the body. | (D), (T), (F) | [`…RequestStateCodec.open_rs1_at`](../proofs/Proofs/Internal/Model/RequestState.lean) | `open`, `open_with` |
| E09a | `rs1_fallbacks_verify` (patch-only, no upstream counterpart) | `true` exactly when some rs1 fallback key verifies the tag over the transcript. | (F) (else the code's `expect` panics; not proved) | [`…RequestStateCodec.rs1_fallbacks_verify`](../proofs/Proofs/Internal/Model/RequestState.lean) | `open_rs1_at` (E09) in the patched copy, hence `open`, `open_with` |
| E10 | `open_rs2_at` | Exactly `openRs2` (malformed token, kid checks, unknown kid, encoding, integrity, in the error order of plan Section 3, then E01), for every codec. | (D), (T) | [`…RequestStateCodec.open_rs2_at`](../proofs/Proofs/Internal/Model/RequestState.lean) | `open`, `open_with` |
| E01 | `open_authenticated_body` | `MalformedFormat` below 8 bytes; otherwise `Expired` if the expiry (first 8 bytes, signed big-endian) is non-zero and `now_ms` is later; otherwise `Ok` of the bytes after the first 8. | none | [`…RequestStateCodec.open_authenticated_body`](../proofs/Proofs/Internal/Model/RequestState.lean) | `open`, `open_with` |
| E03 | `validate_key_length` | `Ok(())` exactly when the key has at least 32 bytes, otherwise `KeyTooShort { minimum: 32, actual: key.len() }`. | none | [`…RequestStateCodec.validate_key_length`](../proofs/Proofs/Internal/Model/RequestState.lean) | `try_new`, `new_with_keyring` |
| E04 | `validate_config_kid` | `Ok(())` exactly when the kid has 1 to 255 UTF-8 bytes; `InvalidKeyring` with `KID_EMPTY_MSG` for 0 bytes, with `KID_TOO_LONG_MSG` above 255. | none | [`…RequestStateCodec.validate_config_kid`](../proofs/Proofs/Internal/Model/RequestState.lean) | `new_with_keyring` |
| E02 | `b64_len` | Returns `4 * ((len + 2) / 3)`. | that value fits in `usize` | [`…RequestStateCodec.b64_len`](../proofs/Proofs/Internal/Model/RequestState.lean) | `seal`, `seal_with` |
| S15 | `rs1_roundtrip` | `seal_rs1(key, ad, body)` does not panic, and opening its token (any `str` with its bytes) with `open_rs1_at(self, ·, ad, now_ms)`, with the same associated data `ad`, gives `Ok(body[8..])`. | (R1): (T), (C), body ≥ 8 bytes and not expired at `now_ms`, `key` is the codec's single key or the key of one of its rs1 fallback ids, (F) | [`…RequestStateCodec.rs1_roundtrip`](../proofs/Proofs/Internal/Model/RequestState.lean) | `seal` then `open` |
| S15 | `rs2_roundtrip` | `seal_rs2(kid, key, ad, body)` does not panic, and opening its token (any `str` with its bytes) with `open_rs2_at(self, ·, ad, now_ms)`, with the same associated data `ad`, gives `Ok(body[8..])`. | (R2): (T), (C), body ≥ 8 bytes and not expired at `now_ms`, `kid` is UTF-8 of 1–255 bytes and the codec is a keyring that maps it to `key` | [`…RequestStateCodec.rs2_roundtrip`](../proofs/Proofs/Internal/Model/RequestState.lean) | `seal` then `open` |
| S15 | `open_at_roundtrip_rs1` | As `rs1_roundtrip`, opening with `open_at(self, ·, ad, now_ms)`, with the same associated data `ad`. | (R1) | [`…RequestStateCodec.open_at_roundtrip_rs1`](../proofs/Proofs/Internal/Model/RequestState.lean) | `seal` then `open` |
| S15 | `open_at_roundtrip_rs2` | As `rs2_roundtrip`, opening with `open_at(self, ·, ad, now_ms)`, with the same associated data `ad`. | (R2) | [`…RequestStateCodec.open_at_roundtrip_rs2`](../proofs/Proofs/Internal/Model/RequestState.lean) | `seal` then `open` |
| R10a | `seal_at` (private; translated with patch 03) | At an explicit time `now_ms`, the token's UTF-8 bytes are `Defs.CodecState.sealAt` of the payload, associated data and time-to-live (expiry `now_ms` plus the TTL in whole milliseconds, clamped to `i64`; `rs1` for a single key or an rs1 seal mode, `rs2` otherwise). | the seal-mode key id is a key id; `SealFits` (transcript within `usize::MAX`, capacity within `isize::MAX`); inherited exceptions (H), (V) | [`…RequestStateCodec.seal_at`](../proofs/Proofs/Internal/Model/RequestState.lean) | `seal`, `seal_with` |
| R10b | `seal_at_roundtrip` | `seal_at(self, payload, options, now)` does not panic, and opening its token (any `str` with its bytes) with `open_at(self, ·, ad, now')`, with the same associated data, gives `Ok(payload)`. | `CodecValid`; an rs1 seal-mode id is an rs1 fallback; `SealFits`; not expired at `now'`; inherited exceptions (H), (V) | [`…RequestStateCodec.seal_at_roundtrip`](../proofs/Proofs/Internal/Model/RequestState.lean) | `seal` then `open` |
| — | `openAt_eq_ok_of_sealAt_eq_some` (model round trip, no translated function) | `openAt` of a `sealAt` token with the same associated data at a time where it has not expired is `Ok(payload)`. | `CodecValid`; an rs1 seal-mode id is an rs1 fallback; not expired | [`Theorems.request_state.openAt_eq_ok_of_sealAt_eq_some`](../proofs/Proofs/Internal/Model/RequestState.lean) | — |

**Wire functions, Phase 1 (patch-only)** —
[`Internal/Model/RequestStateWire.lean`](../proofs/Proofs/Internal/Model/RequestStateWire.lean)
(`pub` only in the module `request_state_wire` that patch 01 adds; not upstream API). "Used by"
names the callers in the patched copy (patch 01); through them the wire functions serve seal and
open of request-state tokens. Theorem names are `Theorems.request_state_wire.<function>`.

| ID | Rust function | Guarantee | Assumptions | Lean theorem | Used by |
| --- | --- | --- | --- | --- | --- |
| W01 | `b64_len` | Returns `4 * ((len + 2) / 3)`. | that value fits in `usize` | [`Theorems.request_state_wire.b64_len`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `b64_len` (E02): `seal_rs1`, `seal_rs2` (patched copy) |
| W02 | `key_length_ok` | `true` exactly when `len ≥ 32`. | none | [`Theorems.request_state_wire.key_length_ok`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `validate_key_length` (E03): `try_new`, `new_with_keyring` (patched copy) |
| W03 | `check_kid_len` | `Err(Empty)` exactly for 0, `Err(TooLong)` exactly above 255, `Ok(())` otherwise. | none | [`Theorems.request_state_wire.check_kid_len`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `open_rs2_at`, `validate_config_kid` (patched copy) |
| W04 | `bytes_eq` | `true` exactly when the two slices are equal byte lists. | none | [`Theorems.request_state_wire.bytes_eq`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `version_of`, `parse_rs1`, `parse_rs2` (W07–W09) |
| W05 | `next_dot` | The least index `≥ start` holding `.`, or `s.len()` if there is none. | none | [`Theorems.request_state_wire.next_dot`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `version_of`, `parse_rs1`, `parse_rs2` (W07–W09) |
| W06 | `component_count` | The number of `.`-separated components, one more than the number of `.` bytes. | fewer than `usize::MAX` dots | [`Theorems.request_state_wire.component_count`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `parse_rs1`, `parse_rs2` (W08, W09) |
| W07 | `version_of` | `Some(V1)` exactly when the first component is `rs1`, `Some(V2)` when it is `rs2`, `None` otherwise. | none | [`Theorems.request_state_wire.version_of`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `open_at` (E11, patched copy) |
| W08 | `parse_rs1` | `Some {body, tag}` exactly when the token splits on `.` into `["rs1", body, tag]`. | fewer than `usize::MAX` dots | [`Theorems.request_state_wire.parse_rs1`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `open_rs1_at` (E09, patched copy) |
| W09 | `parse_rs2` | `Some {kid, body, tag}` exactly when the token splits on `.` into `["rs2", kid, body, tag]`. | fewer than `usize::MAX` dots | [`Theorems.request_state_wire.parse_rs2`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `open_rs2_at` (E10, patched copy) |
| W10 | `transcript_v1` | Returns `DOMAIN_V1 ++ be64(len ad) ++ ad ++ body`. | result fits in `usize::MAX` bytes | [`Theorems.request_state_wire.transcript_v1`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `seal_rs1`, `open_rs1_at` (E07, E09, patched copy) |
| W11 | `transcript_v2` | Returns `DOMAIN_V2 ++ be64(len kid) ++ kid ++ be64(len ad) ++ ad ++ body`. | result fits in `usize::MAX` bytes | [`Theorems.request_state_wire.transcript_v2`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `seal_rs2`, `open_rs2_at` (E08, E10, patched copy) |
| W12 | `decode_expiry` | The signed (two's-complement) big-endian value of the 8 bytes. | none | [`Theorems.request_state_wire.decode_expiry`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `open_frame` (W14) |
| W13 | `is_expired` | `true` exactly when `expiry ≠ 0` and `now_ms > expiry`. | none | [`Theorems.request_state_wire.is_expired`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `open_frame` (W14) |
| W14 | `open_frame` | `TooShort` below 8 bytes; otherwise `Expired` if W13 holds for the first 8 bytes' value; otherwise `Ok(body[8..])`. | none | [`Theorems.request_state_wire.open_frame`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `open_authenticated_body` (E01, patched copy) |
| W15 | `frame` | Returns `be64(expiry as u64) ++ payload`. | result fits in `usize::MAX` bytes | [`Theorems.request_state_wire.frame`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `seal_at` (R10a; patched copy): `seal`, `seal_with` |
| — | `frame_roundtrip` | `open_frame(frame(expiry, payload), now_ms)` is `Ok(payload)`. | frame fits in `usize::MAX` bytes; `expiry` is 0 or `now_ms ≤ expiry` | [`Theorems.request_state_wire.frame_roundtrip`](../proofs/Proofs/Internal/Model/RequestStateWire.lean) | `seal_at` then `open_authenticated_body` (patched copy) |

**Laws of the trusted models** — [`Internal/External.lean`](../proofs/Proofs/Internal/External.lean)
(121 theorems `Theorems.External.*`). They state what the models in `formal/trusted/` compute
(Base64url round trip and canonicity, UTF-8, the HMAC/Base64 `prim` functions, `Option`, `Result`,
`str`, `String`, `HashMap`, `zeroize`, slices and ranges, `i64::from_str` equal to `Defs.parseI64`,
`Ipv4Addr`/`Ipv6Addr` predicates, `http`'s `Authority::try_from` on UTF-8 text and that an accepted
text has a host, that the translated `is_scope_token` (EM02) is the predicate
`ExtModel.isScopeToken` of the model of `prim::all_scope_tokens`, EMD6, signed off with the
translation, EMD12, and that the model of `prim::all_tchar` of patch 30 is the G02 predicate
`Defs.McpHeaders.isTchar` on the characters of a UTF-8 text, PAD5, signed off with the translation,
PAD12), so that a reviewer can compare them with the Rust documentation. Used by: the proofs of all
statements above.

## What you must trust

> Summary; the full list is in
> [`../docs/TRUSTED_BASE.md`, "Trust items by area"](../docs/TRUSTED_BASE.md#trust-items-by-area)
> and the trusted base itself in [`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md).
>
> - **Tools:** Charon `0.1.343`, Aeneas `nightly-2026.12.24-e70d34e` and the Lean `v4.36.0` kernel
>   (since 2026-12-29, human decision AU11, on GitHub CI on BAIF `main` since the merge of BAIF PR
>   #65 (`e1a7207`, 2026-12-30); until 2026-12-29 Charon `0.1.338` and Aeneas
>   `nightly-2026.12.08-0a8562f`, since 2026-12-11, human decision AU5, on GitHub CI on BAIF `main`
>   since the merge of BAIF PR #50 (`6135bab`, 2026-12-12)); the prebuilt Aeneas Lean library
>   (archive digest checked) and Mathlib oleans (not digest-checked).
> - **The translated configuration:** target `x86_64-unknown-linux-gnu`, the features of human
>   decision H1 (with `auth-enterprise-managed` since decision EMD2, 2026-12-21, signed off with the
>   translation, EMD12; `skills-fs` since decision SCD2, 2026-12-23, signed off with the
>   translation, SCD9), overflow checks and debug assertions on, Rust `nightly-2026-11-25`, the
>   Charon settings in `crates/rmcp/Cargo.toml`.
> - **Translation patches** 01 and 03–30 (24 signed off on 2026-12-13, decision RTD4; 25 signed off
>   on 2026-12-14, decision TRRD9; 26, `PromptRouter` PRR01–PRR12, signed off on 2026-12-16,
>   decision PRRD4; 27, the HTTP `Host`/`Origin` checks HV01–HV11, signed off on 2026-12-17,
>   decision HVD6; its PH hunks for the protocol-header checks PH01–PH11, decisions PHD1–PHD5 and
>   PHD7, signed off on 2026-12-19, decision PHD15; 28, EM01 and EM03 of
>   `transport/auth/enterprise.rs`, decisions EMD1–EMD5, signed off on 2026-12-22, decision EMD12;
>   29, SC01–SC08 of `handler/server/skill_catalog.rs`, decisions SCD1–SCD6, signed off on
>   2026-12-24, decision SCD9; 30, PA01–PA10 of `transport/common/mcp_headers.rs`, decisions
>   PAD1–PAD12, signed off on 2026-12-28, decision PAD12) (registry:
>   [`../trusted/patches/README.md`](../trusted/patches/README.md)); each is tested, not proved, to
>   preserve behaviour; hunk S3 of patch 16 and hunks S1 and S2 of patch 27 agree with upstream only
>   under the Rust-level iterator condition of Z09 (decisions ZD5–ZD5c; HV07, HV09; a stated
>   exception), and the recursion of hunk S3 of patch 22 needs a stack frame per element, where
>   upstream uses constant stack: a stated exception ((W)), with no length premise in the HS04
>   statements and those of HS04a–HS04c (decision HSD5a); patch 23 adds two patch-induced premises
>   from one bound, (F) of TR12 and clause (1) of `AcceptFits` of TR13, unreachable in practice
>   (decision TRD12); patch 25 adds no patch-induced premise, but its notifier is a ghost call
>   counter, so the `ToolRouter` statements hold for that model only (rule "Notifier counter",
>   decisions TRRD3, TRRD14); patch 26 adds no patch-induced premise; its models are exact up to the
>   order of the `HashMap` entries and the clone of each `Prompt`; patch 27 adds no patch-induced
>   premise (nor do its PH hunks: the statements PH01–PH11 and PHC1–PHC6, PHD24, have none); its
>   hunks S1 and S2 are under the iterator condition named above; patch 28 adds no patch-induced
>   premise (the statements EM01–EM04 and EMC1–EMC6, EMD16, have none; the case hypotheses of EMC1,
>   EMC2 and EMC5 select inputs, EMD13), and its models are exact up to the order of the elements of
>   the set and its hash builder (EMD8); patch 29 adds no patch-induced premise (the statements
>   SC01–SC08 and SCC1–SCC5, SCD14, have none), and its nine models are exact; patch 30 adds no
>   patch-induced premise (the statements PA01–PA10 and PAC1–PAC5, PAD18, take only Lean-only size
>   premises that every Rust value meets, among them (C), PAD13), its recursions are under the
>   stated exception (W) (PAD3, PAD4), and its models are exact. Phase 2 and every other `ORIGINAL`
>   target use none (checked by `scripts/check-original-linkage.sh`: passes locally and in CI, in
>   the translation workflow, on `main` at the merge of BAIF PR #41, 2026-12-05; for EM02 and EM04
>   on BAIF `main` at the merge of BAIF PR #61 (`a0e03db`, 2026-12-23)). The second half of
>   `model.rs` (its translation, patch 21 and the `Extensions` opaque entry, the Lean build and
>   guards of its 82 statements, the 14 `mh21_*`, its linkage of 37 `ORIGINAL`, MH33 `patch-18`,
>   MH36 `patch-21`), `model/annotated.rs` (AN01–AN05: translation, build and guards, the 6 `an_*`,
>   5 `ORIGINAL`) and the `handler/server` targets HS01–HS15 (translation patch 22, the Lean build
>   and guards of its 32 statements, the 15 `hs_*`, 10 `ORIGINAL`, 5 `patch-22`) ran on GitHub CI on
>   BAIF `main`, the workflows "Lean build", "Aeneas translation" (with the linkage check) and
>   "Patched tests" passing at the merges of BAIF PR #43 (`704db6c`, 2026-12-05), BAIF PR #44
>   (`12d9dc2`, 2026-12-06) and BAIF PR #46 (`e9415e5`, 2026-12-08). The `transport/` targets
>   TR01–TR44 (their translation with patch 23, the Lean build and guards of their 48 statements,
>   the 51 `tr_*` tests, 18 `ORIGINAL` and 15 `patch-23` linkages) ran on GitHub CI on BAIF `main`
>   at the merge of BAIF PR #48 (`ea6468a`, 2026-12-11), with Aeneas `nightly-2026.11.28-b434e6e`.
>   With Aeneas `nightly-2026.12.08-0a8562f` (AU5), the `Router` helpers RT01–RT03 (translation
>   patch 24, the Lean build and guards of their 3 statements, the 4 `rt_*` tests, the `patch-24`
>   linkages) and the `ToolRouter` targets TRR01–TRR17, TRR07a (translation patch 25, the Lean build
>   and guards of their 21 statements, the 21 `trr_*` tests, the `patch-25` linkages) ran on GitHub
>   CI on BAIF `main` at the merges of BAIF PR #52 (`3b2bddd`, 2026-12-13) and BAIF PR #55
>   (`2acda29`, 2026-12-15). The `PromptRouter` targets PRR01–PRR12 (translation patch 26, their 15
>   statements, the 19 `prr_*` tests, 5 `ORIGINAL` and 7 `patch-26` linkages) ran on GitHub CI on
>   BAIF `main` at the merge of BAIF PR
>   #57 (`56aa015`, 2026-12-16). The `Host` and `Origin` checks HV01–HV11 (translation patch 27,
>   their 25 statements and 2 laws, the 13 `hv_*` tests, 11 `patch-27` linkages) ran on GitHub CI on
>   BAIF `main` at the merge of BAIF PR #59 (`bb4681b`, 2026-12-18). The protocol-header checks
>   PH01–PH11 (the PH hunks of translation patch 27, their 22 statements, the 7 `ph_*` tests, 11
>   `patch-27` linkages) ran on GitHub CI on BAIF `main` at the merge of BAIF PR #60 (`9dd877f`,
>   2026-12-21). The enterprise-managed checks EM01–EM04 (translation patch 28 and the feature
>   `auth-enterprise-managed`, their 10 statements and 1 law, the 7 `em_*` tests, 2 `patch-28` and 2
>   `ORIGINAL` linkages) ran on GitHub CI on BAIF `main` at the merge of BAIF PR #61 (`a0e03db`,
>   2026-12-23). The skill-catalog helpers SC01–SC08 (translation patch 29 and the feature
>   `skills-fs`, their 13 statements, the 9 `sc_*` tests, 8 `patch-29` linkages) ran on GitHub CI on
>   BAIF `main` at the merge of BAIF PR #62 (`f11f4c8`, 2026-12-25). The x-mcp-header annotation
>   checks PA01–PA10 (translation patch 30 and the linkage-check changes, PAD3, PAD6; their 15
>   statements, the 13 `pa_*` tests, 10 `patch-30` linkages) ran on GitHub CI on BAIF `main` at the
>   merge of BAIF PR #63 (`420b895`, 2026-12-29); the 111 controls of `scripts/linkage/controls.py`,
>   which no workflow runs, passed locally.
> - **The models in [`formal/trusted/`](../trusted/):** definitions, structures and 62 `opaque`
>   constants (two from patch 25, signed off with it, TRRD9; two from patch 26, `PromptRouteCarrier`
>   and `promptAttr`, signed off with it, PRRD4, PRRD5; three from patch 27, signed off with it,
>   HVD2, HVD6; four fewer since the exact `Authority` model, HVD3, HVD6; four from the PH hunks of
>   patch 27, signed off with them, PHD2, PHD15; two from patch 28, `urlUsername` and `urlPassword`,
>   signed off with it, EMD4, EMD12), no trusted axiom (`axioms.lock` is empty); they do not appear
>   in `#print axioms`, and their fidelity rests on review, their cited sources and the stated
>   exceptions.
> - **The clock:** one opaque reading `ExtModel.nowMs` (with its sub-millisecond part
>   `ExtModel.nowSubmilliNanos` for `Annotations::with_timestamp_now`,
>   decisions AND4, AND7–AND7c); no statement constrains its value or relates two readings.
> - **No native-code assumption** since the Aeneas upgrade of 2026-11-24
>   (`native-axioms.lock` is empty).
> - **The translation pin** `trusted/translation-pins.txt`.
> - **The statements themselves** (this directory, `../proofs/Proofs/Internal/`) and the
>   definitions they use; `Specs` imports `Proofs`, so a reviewer also checks `proofs/` for
>   instances or notation that change a statement's meaning.

## Not covered

- The callers of the verified functions: the service loop, the client handshake, the SSE stream
  wrapper `bounded_sse_stream`, `AsyncRwTransport` and `JsonRpcMessageCodec`, the async `handle*`
  methods of the HTTP server, `is_allowed_metadata_url`, `AddressClass::of`,
  `MetadataAddressResolver::is_allowed`.
- URL parsing (`http::Uri`, so which `Origin` texts parse; `url::Url`) and HTTP parsing, `async`
  code, DNS resolution.
- 2 of the 17 public functions of `request_state.rs` (status in
  [`../README.md`](../README.md), "Not covered"):
  `seal_json`, `seal_json_with` (R16–R17, excluded, blocked upstream: Aeneas does not support the
  mutually recursive `serde_core::ser` traits; once that is fixed they would additionally need the
  variant-constructor workaround of patch 03 hunk 2, since
  `.map_err(RequestStateError::Serialization)` hits "Arrow types are not supported yet" at
  `request_state.rs` 133:4-133:46 / 461:4-468:5 of the patched copy).
- Statements relating two clock readings (for example `seal` then `open` at a later time: R10b
  and the model round trip state it at explicit times only). The codec-state premises (F) and
  `CodecValid` are derived for the codecs the verified constructors build (R04–R06, R15, and
  R11/R12 preserve them), but stay premises of the internal statements.
- Cryptographic security (HMAC unforgeability), constant-time behaviour, the correctness of the
  `hmac`, `sha2`, `base64` and `zeroize` crates; negative round trips (a tampered token is
  rejected).
- For `skill.rs`: the serialisation impls (`Serialize`/`Deserialize`, `JsonSchema`), the
  `Display`/`Error` impls of its error types, and the correctness of the `sha2`,
  `unicode-normalization`, `unicode-general-category` and `percent-encoding` crates (SHA-256, NFKC
  and General_Category are opaque; no statement assumes collision freedom); the "not covered"
  cases of the skills table (caller side effects, SHA-256 at `2^61` bytes, the `HashSet` random
  source, the `serde_json` feature `preserve_order`).
- For `elicitation_schema.rs`: the `NumberSchema` methods and the `number` builder helpers (floats,
  decision XD3), the small constructors `ConstTitle::new`, `LegacyEnumSchema::new`,
  `TitledSingleSelectEnumSchema::new`, `UntitledItems::new`, `TitledItems::new` and the
  `TitledMultiSelectEnumSchema` setters (not targets), `from_json_schema`, `from_type`, the `serde`
  impls and the wire conversion; the "not covered" cases of the elicitation table (caller side
  effects, allocation, unsorted map, capacity, panic message).
- For the `handler/server` code (decision HSD1): `Router` (registration, routing and its call paths;
  only the three expressions patch 24 moves into the helpers RT01–RT03 are stated, about the patched
  copy, RTD1; so the bug H83 has no statement), everything in `router/prompt.rs` outside PRR01–PRR12
  (decision PRRD1: the async `get_prompt`, `IntoIterator`, `Clone` and `Debug` of `PromptRouter`,
  `PromptRoute::new`, `PromptRoute::new_dyn`, `Debug` and `Clone` of `PromptRoute`, the
  `IntoPromptRoute` impls of `(P, H)` and of the `#[prompt]` adapter; so the `get_prompt` and
  `prompts/get` part of H89 rests on reading), the routing of `ToolRouter` and the rest of
  `router/tool.rs` outside TRR01–TRR17, TRR07a and HS15 (decision TRRD1: `call`,
  `bind_peer_notifier`, `deferred_peer_notifier`, the `WithToolAttr` builders, `with_route`,
  `with_sync_tool`, `with_async_tool`, `IntoIterator`, `Clone` and `Debug` of `ToolRouter`,
  `ToolRoute::new`, `ToolRoute::new_dyn`, `Debug` and `Clone` of `ToolRoute`, `IntoToolRoute` and
  its impls, `CallToolHandlerExt`; so the `call` part of H87 rests on reading and a reviewer's
  probe), what a notifier callback does and a callback that panics or does not return (so H88 has no
  statement; TRRD14), the async blanket `handle_request` of `impl<H: ServerHandler>
  Service<RoleServer> for H` (`handler/server.rs` lines 81–334; some of its steps are stated, among
  them MH36, MH37, Y22 and HS05, but not the function, so H86 has no statement, nor H84, which also
  needs the default `initialize` handler, `set_peer_info` and the service loop, none of them a
  target), the request contexts, the schema caches, the generic `IntoCallToolResult` for `T:
  IntoContents`, the callers of `negotiate_protocol_version` and `into_tool_argument_error`, the
  logging side effects (the `tracing` events are `ok ()`, H74) and the texts of the opaque
  invalid-characters warning and unsupported-protocol-version data (H71, H75). H70 and H85 are
  stated since 2026-12-14 (TRRD16), about the copy with translation patch 25: H70 by HS01 (validity)
  and TRR03, TRR04 (registration and replacement), H85 by TRR03–TRR05, TRR15 and TRR16 (no notifier
  call). H89 and H90 are stated since 2026-12-16 (PRRD8): H89 by PRR05 and PRR06 (`ORIGINAL`) and by
  PRR04 and PRR07–PRR09, H90 by PRR03, PRR04, PRR08, PRR09 and PRR11, those other than PRR05 and
  PRR06 about the copy with translation patch 26.
- For the targeted `transport/` helpers (decision TRD1, scope M): the other `transport/` functions,
  among them the client worker (so the routes of the cross-reference of TRSR-A5 and TRSR-B7 and the
  session recovery rest on reading the source), the `tower` service and its validators other than
  TR14, HV04, HV05 and PH01–PH11 (of PH11, `mcp_headers::validate_request_headers` behind an opaque
  outcome, PHD1), further `mcp_headers` functions, the SSE reconnect and replay logic and request
  `_meta` through `Extensions` (opaque: the protocol-header statements hold for every stored
  `_meta`, PHD2, PHD16); within the targets the bytes of response bodies and the URI parser (opaque,
  TRD2, TRD3; the authority parser is exact since 2026-12-17, HVD3, HVD6), the freshness and
  unpredictability of session ids (one opaque value; tested in Rust only) and the panic of
  `Uuid::new_v4` on a failing random source.
- For the enterprise-managed checks (decision EMD1): the rest of `transport/auth/enterprise.rs`
  (`EmaClientAuthentication::validate`, `IdJagResponse::validate`,
  `ResourceTokenResponse::validate`, `unix_time`, the builders, accessors and derived impls, and all
  async code, among them the callers of EM01–EM04; so O6, O7 and O16–O24 rest on reading); within
  the targets, which strings the `url` parser accepts and to which components (opaque, EMD7: O1–O5
  and O8 join a fact of EM01 to facts of the parser from the tests; the case hypotheses of EMC1 and
  EMC2 have Rust witnesses only, EMD13), the order of the set of EM03 and its hash builder (EMD8),
  and the stated exceptions (N) and "`url` parser" (EMD14).
- For the skill-catalog helpers (decision SCD1): the rest of `handler/server/skill_catalog.rs`
  (every method of `SkillCatalog`, `Snapshot::{load, from_walk}`, `walk` and `visit`,
  `read_within_limit`, `read_regular_file`, `entry_changed`, `build_skill`, `parse_frontmatter`, the
  derived impls and the `Display` and `std::error::Error` impls of `SkillCatalogError`) and the file
  system itself, among them the callers of SC01–SC08, the walk of the skill directory and the file
  reads; so O4, O10, O12, O14, O15 and the walk part of O13 rest on reading (SC07 states the clause
  of O13 about `check_walked`: its message names the first `Unsupported` entry, lines 421–426;
  SCD18); within the targets, which entry of `files` SC08 uses when two have equal keys, which no
  Rust map has (the model of `HashMap::get` takes the first, SCD11).
- For the x-mcp-header annotation checks (decision PAD1): the rest of the request-header code of
  `transport/common/mcp_headers.rs` (`standard_request_headers`, `validate_request_headers` and
  `header_str`; the outcome of PH11 stays the opaque `standardHeadersOutcome`, PHD1, PHD2), their
  callers in `streamable_http_client.rs` and `tower.rs`, and the `http` types; so O10, O11, O13, O14
  and the header-name parts of O4 rest on reading; within the targets, the text of a float in PA09
  (the opaque `ExtModel.f64JsonText`, float rule), the non-ASCII `Debug` escapes of a `type` text in
  the type message of PA01 (the opaque `ExtModel.nonAsciiDebugEscaped`), the `serde_json` features
  `preserve_order` (O5) and `arbitrary_precision` (O9), and the stated exceptions (W), allocation
  and (N) (PAD3, PAD4, PAD14).
- Allocation failure, and inputs covered by the stated exceptions above (for those a statement
  may promise a result where Rust panics).
- The full MCP protocol: the method lists are core protocol only (extensions are out of scope),
  and the other functions of the touched files, including those measured and not taken (plan
  Section 16.5).

**Bugs found** (recorded in [`../docs/FINDINGS.md`, "Bugs found"](../docs/FINDINGS.md#bugs-found);
the statements describe the code as it is):

- **H7:** `is_standard_method` / `is_standard_notification` (`async_rw.rs`) miss six core MCP
  names (`tasks/get`, `tasks/result`, `tasks/cancel`, `tasks/list`,
  `notifications/tasks/status`, `notifications/elicitation/complete`): when such a line fails
  to deserialize but parses as JSON with a string `method`, it is dropped instead of reported:
  always for the two notifications, and for the four `tasks/*` requests when the line has no
  `id`.
- **H8:** `is_disallowed_metadata_ipv4` (`auth.rs`) does not block the reserved range
  `240.0.0.0/4` (except `255.255.255.255`), so such an address passes the metadata-URL SSRF
  check and the resolved-address filter.
- **H9–H20, H22–H99:** recorded in [`../docs/FINDINGS.md`, "Bugs
  found"](../docs/FINDINGS.md#bugs-found): H9–H16 in the OAuth metadata checks (`auth.rs`,
  `auth/metadata_resolver.rs`), H17–H18 in the SEP-2243 header-value encoding (`mcp_headers.rs`),
  H19, H20, H22, H23 in the elicitation schema builders (`elicitation_schema.rs`: `build` accepts an
  empty schema; duplicate and not-yet-existing required names; multi-select `min_items` above the
  number of values and duplicate defaults; `string_property` not required), H24, H25 in the task
  model (`task.rs`: a `DetailedTask`'s public fields let status and payload disagree; the result
  types serialize a `resultType` their decoders reject), H26 in the tool model (`tool.rs`:
  `is_destructive` ignores `read_only_hint`, so a read-only tool with no destructive hint reports
  destructive), H27–H31 in the resource model (`resource.rs`: `text` always presets `text/plain`,
  `blob` no MIME type; no `size` on `ResourceTemplate`; content before URI in `text`/`blob`; nothing
  validated; `with_meta` and `with_icons` replace instead of merging), H32–H37 in the content model
  (`content.rs`: `get_text` gives `""` for a blob, no blob getter; `embedded_text` presets
  `text/plain` and takes `(uri, content)`, the reverse of `ResourceContents::text`; `with_meta` and
  `with_annotations` replace instead of merging; nothing validated; the deprecated
  `ToolResultContent::{new, error}` leave `is_error` `None` or set `Some(true)` and set no
  `structured_content` or `_meta`; `into_contents` of `""` gives one block, of `()` none), H38, H39
  in the prompt model (`prompt.rs`: `Prompt::new` and `from_raw` have identical bodies, `from_raw`
  accepts no turbofish and a `None` description needs a type annotation; `PromptArgument::new`
  leaves `required` `None`, not `Some(false)`), H40–H42 in the MRTR model (`mrtr.rs`:
  `InputRequiredResult::new(None, None)` violates the type's documented invariant and is read on the
  wire as `ServerResult::CustomResult`; the doc of `new` says "both" although both fields are
  optional; `from_input_requests` with an empty map gives a value the crate's own client refuses),
  H43–H45 in the capability builders (`capabilities.rs`: the sub-capability setters silently do
  nothing when the sub-capability is `None`, which the typestate does not prevent; `enable_tasks`
  replaces existing tasks settings with `{}`; `enable_tasks` does not set the `EXTENSIONS` flag, so
  a later `enable_extensions*` drops the tasks declaration), H46, H47 in the completion API
  (`model.rs`: `CompletionInfo::with_pagination` stores `total` and `has_more` unchecked;
  `CompletionInfo::validate` checks only the number of values, not the consistency of `total` and
  `has_more`), H48–H50 with the initialization and discovery API (`model.rs`: the defaults report
  the SDK's own name and version `rmcp 3.10.0` through `Implementation::from_build_env`; the default
  protocol version `2026-07-28` has no initialize handshake, yet the initialize types' defaults
  carry it; H50, in `service/server.rs` (HS04 since the `handler/server` cycle):
  `negotiate_protocol_version` falls back to the server's own version without checking it against
  its supported list), H51–H53 with the sampling API (`model.rs`: one ToolResult answers every
  pending copy of its id in `CreateMessageRequestParams::validate`; its unmatched-id error inserts
  the id verbatim while the unbalanced error uses `Debug` form; H53, in the SDK callers, not
  targets: no SDK code calls `CreateMessageResult::validate`, and a client does not validate the
  received `CreateMessageRequestParams`), H54–H57 in the tool-call API (`model.rs`:
  `CallToolResult::into_typed` reads only the first content block; it ignores `is_error`, so error
  results decode like successes; with nothing to decode it decodes `null`, so `Option`/`()` targets
  silently get `Ok`; its doc says it converts the `structured_content` part, but it falls back to
  the first text block or `null`), H58–H61 in the request/notification parameter builders
  (`model.rs`: `with_all_items` and `ReadResourceResult::new` leave `ttl_ms` and `cache_scope`
  `None`, while the field docs say "Required by spec version 2026-07-28, but optional here to
  maintain compatibility with older spec versions", and the `ServerHandler` dispatch fills missing
  hints before answering a 2026-07-28 peer (`fill_missing_cache_hints`), but a custom `Service`,
  direct serialization and the `prompts/list` and `tools/list` answers of the SDK's own `Router`
  bypass it (the `tools/list` case, and H58's extension to `ListToolsResult` and `ListSkillsResult`,
  found with the second half of `model.rs`, MHR4), and a client that applies the model's wire
  default for an absent `cacheScope` (`Public`) and a positive default TTL may share such a result
  across users, while the compensated answer (`ttlMs: 0`, `private`) is never shared;
  `SubscriptionsListenResultMeta::subscription_id` gives `None` both for an absent key and for a
  value that does not decode, both states reachable only after mutation through the public
  `DerefMut` (H61); `SubscriptionsListenResult::complete` omits the server information, of which the
  meta's schema says "Identifies the server software producing the response. Servers SHOULD include
  this field on every response unless specifically configured not to do so."; every SDK path adds it
  right after `complete`, so only a custom `Service` returning `complete(id)` directly lacks it;
  H61, without a statement: the public `DerefMut` of `SubscriptionsListenResultMeta` lets a caller
  remove the subscription-id key or overwrite it with an undecodable value, after which the value no
  longer deserializes), H62–H64 in the second half of `model.rs` (`model.rs`:
  `ElicitResult::with_content` stores the content whatever the action, although the field doc says
  it is only present when the action is `Accept`; `ClientRequest::method` returns a custom request's
  method verbatim (control characters and newlines included); by the untagged `Deserialize` (not
  covered, read from the source, lines 4875–4876), a `tools/call` request whose params do not
  deserialize becomes `CustomRequest` and still reports `"tools/call"`, so a policy or log keyed on
  `method()` cannot tell it from the typed request; `UpdateTaskParams::new` does not check that the
  `input_responses` keys correspond to outstanding input requests, as the field doc requires), H65,
  H66 in the `Annotations` builders (`annotated.rs`: `with_priority` stores any `f32` unchecked, and
  a received priority is not range-checked either (a huge wire number becomes `inf`); outside the
  years `0..=9999` (e.g. `+10000-…`, `-0001-…`, `MIN_UTC`/`MAX_UTC`) `with_timestamp` writes a
  signed year that is not RFC 3339, although its docs say "serialized as RFC 3339"; its offset
  `+00:00`, never `Z`, is valid RFC 3339), H67–H76 in the `handler/server` code and the version
  negotiation (`tool_name_validation.rs`: the length message says "characters" for a byte count; the
  second length check is dead code; spaces and commas make a name invalid although the comment calls
  them warnings; invalid and look-alike names are registered and listed, and a later route replaces
  an earlier one of the same name, valid or not, with no log line about the replacement; the
  invalid-characters warning varies between calls; `model.rs`: the unsupported-protocol-version
  error echoes the requested version verbatim; `router/tool.rs`: an argument deserialization error
  comes back as tool output quoting the argument; `tool.rs`: the error branch of `IntoCallToolResult
  for Result<T, E>` marks a result as an error and turns an input request or a task into an internal
  error; `service/server.rs` and `tool_name_validation.rs`: client-chosen version strings and tool
  names reach the log without escaping by rmcp; `service/server.rs`: the handshake test of the
  negotiation is a byte comparison and the list is matched by text), H77–H82 in the targeted
  `transport/` helpers (`session/local.rs`: every `EventId` parse error is `InvalidIndex`;
  `http_header.rs`: `extract_scope_from_header` takes the first `scope=` substring anywhere in the
  header and does not unescape a quoted scope; `tower.rs`: the unsupported-version 400 response
  echoes the client's header text verbatim with no `Content-Type`; `client_side_sse.rs`: the
  exponential backoff resets to the base after `2^32` attempts; `tower.rs`: an allowlist entry, of
  `allowed_hosts` or `allowed_origins`, whose port is not a `u16` admits its host or origin on every
  port), H83–H85 found with the `Router` helpers (`router.rs`: the `Router` answers routed
  `tools/call` and `prompts/get` and its own list requests without `ServerHandler`'s request and
  response steps; `handler/server.rs` and `service.rs`: a repeated `initialize` stores the client's
  requested protocol version as peer info, unnegotiated and unchecked; `router/tool.rs`: adding or
  removing a tool sends no `notifications/tools/list_changed`), H86, a reviewer finding of the
  records of RTD11 (`handler/server.rs`: an error returned early inside `handle_request` skips the
  `RESOURCE_NOT_FOUND` mapping for 2026-07-28 peers), H87, H88 in the `ToolRouter` registration code
  (`router/tool.rs`: a route's map key and its `attr.name` can differ, and the router lists by the
  name but looks up, removes and notifies by the key; `disable_route` leaves a tool enabled when the
  SDK's notifier panics outside a Tokio runtime), H89, H90 in the `PromptRouter` registration code
  (`router/prompt.rs`: a prompt route's map key and its `attr.name` can differ, and the router lists
  by the name but looks up and removes by the key; a later prompt silently replaces an earlier one
  of the same name, and no name is validated), H91–H96 in the `Host` and `Origin` checks of the HTTP
  server (`tower.rs`: the default configuration checks no `Origin`; of several `Host` headers only
  the first is checked; the `Host` header is used although the request target names another
  authority; user information in a `Host` value is dropped, not refused; brackets in a host are not
  held to the form of an IP literal; an `Origin` whose port is not a `u16` is read as one without a
  port), H97–H99 in the protocol-header checks of the HTTP server (`tower.rs`: protocol versions are
  compared as text; of `MCP-Protocol-Version` only the first value is read, and
  `validate_standard_headers` skips all its checks unless that value is header text from 2026-07-28
  on in text order; the 405 of `method_not_allowed_response` says `Allow: POST` where more methods
  are supported). H21 (unchecked single bounds and defaults) is a recorded behaviour, not a bug
  (decision XS7).
