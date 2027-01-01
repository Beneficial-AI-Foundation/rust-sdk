# Formal verification of selected rmcp SDK functions

## What this is

This directory is a Lean 4 project that proves functional correctness of selected functions of
the Rust MCP SDK `rmcp` (`crates/rmcp/`). The Rust code is translated to Lean with
[Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas);
each guarantee is a Lean theorem about the translated function: under the premises it states, the
call returns without panicking (no failure, overflow or out-of-bounds access) and its result is
exactly what the specification says. For many functions a companion statement (`f x = fail …`)
also states inputs on which the code fails or panics (e.g. `build_unchecked`, bug H20). Other
failing inputs are only excluded by a premise, and inputs where Rust panics or aborts while a
statement promises a result are stated exceptions (`specs/README.md`, "Not covered";
`docs/TRUSTED_BASE.md`). The proofs hold for one pinned upstream commit, one translated
configuration and the trusted base listed in
[`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md).
Every SDK `*.rs` file stays byte-identical to upstream `7caec76`; Rust changes needed for the
translation live only in translation patches applied to a copy.

Start with [`specs/README.md`](specs/README.md), the plain-English index of every guarantee. To
contribute (workflow, style, PR format), read [`CONTRIBUTING.md`](CONTRIBUTING.md); every review
uses [`docs/REVIEW_CHECKLIST.md`](docs/REVIEW_CHECKLIST.md).

## Headline guarantees

Lean proves, for thirty-four areas of `rmcp` (the request-state codec, the JSON-RPC model,
transports and SSRF address checks, the `request_state.rs` and `skill.rs` APIs, the OAuth metadata
resolver and issuer checks, the SEP-2243 header encoding, the elicitation schema builders, the
`_meta` helpers, the task model, the tool model, the resource model, the content model, the prompt
model, the MRTR model, the capability builders, the completion API, the subscription filter API, the
initialization and discovery API, the sampling API, the tool-call API, the request/notification
parameter builders, the second half of `model.rs` (MH01–MH39), the `Annotations` builders of
`model/annotated.rs` (AN01–AN05), the synchronous `handler/server` code with the version negotiation
of `service/server.rs` (HS01–HS15), the values of the `Router` list answers and tools capability, as
three private helpers that translation patch 24 extracts from `handler/server/router.rs` (RT01–RT03;
proved about the patched copy; not the `Router` methods that call them: that they return these
values is the patch's argument and the patch-02 RT tests, not a Lean theorem), the registration and
visibility API of `ToolRouter` with `ToolRoute::name` in `handler/server/router/tool.rs`
(TRR01–TRR17, TRR07a; all eighteen proved about the copy with translation patch 25, with the
notifier modelled as a ghost call counter; results that depend on the order of a `HashMap` stated up
to order), the registration API of `PromptRouter` with `PromptRoute::name` and the identity
`IntoPromptRoute` in `handler/server/router/prompt.rs` (PRR01–PRR12; PRR03, PRR04 and PRR07–PRR11
proved about the copy with translation patch 26, the other five about the unmodified source; entries
stated up to order), the targeted `transport/` helpers (TR01–TR44, 33 targets: header checks,
session and event ids, SSE messages and retry policies, the `Accept` parsing, the protocol-version
check, and the `Host` and `Origin` allowlist matching of the HTTP server, client error values and
version headers), the `Host` and `Origin` checks of the Streamable HTTP server with the default
configuration and its setters (HV01–HV11; proved about the copy with translation patch 27; relative
to the opaque URI parser; not the async `handle` that calls them), the protocol-header checks of the
same file (PH01–PH11, with the companions PHC1–PHC6; proved about the copy with translation patch
27; relative to the opaque stored `_meta` of a request, the opaque error bodies and, for the tail of
`validate_standard_headers`, the opaque tool-name reader and the opaque outcome of the `mcp_headers`
checks, so that function is exact only for its version gate and its `initialize` branch; not the
async handlers that call them), four synchronous helper checks of `transport/auth/enterprise.rs`
(EM01–EM04, with the companions EMC1–EMC6: the endpoint check, scope tokens, the scope text and
exact resource claims; EM01 and EM03 proved about the copy with translation patch 28; EM01 relative
to the opaque `url` parser, EM03 up to the order of the set; not their callers, among them the
validation of the token responses, none of them translated), eight synchronous helpers of
`handler/server/skill_catalog.rs` (SC01–SC08, with the companions SCC1–SCC5: the parent and file
name of a path, the resource URI, the textual and manifest checks, the MIME type of a file name, the
limits of a walked skill and the resource of a directory entry; all eight proved about the copy with
translation patch 29; not their callers, among them the walk of the skill directory and the file
reads, none of them translated) and the x-mcp-header annotation checks and request helpers of
`transport/common/mcp_headers.rs` (PA01–PA10, with the companions PAC1–PAC5: the check of the
`x-mcp-header` annotations of a tool's input schema, the annotations with their paths, the (path,
header) pairs, the off-chain scan, the name of a request and the text and path lookup of an
argument; all ten proved about the copy with translation patch 30; PA09 relative to the opaque text
of a float, PA01 to the opaque `Debug` escapes of a non-ASCII `type` text; not their callers, among
them `standard_request_headers` and `validate_request_headers`)), that under the premises its
statement states each translated call returns without panicking and with exactly the result the
statement gives; for many functions a companion statement (`f x = fail …`) also states inputs on
which the code fails or panics (e.g. `build_unchecked`, bug H20), and the other failing inputs are
excluded by premises or listed as stated exceptions. In all: 1491 restated theorems. The project
declares no trusted axiom and no native-code axiom; what it trusts is listed in
[`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md). Ninety-two upstream bugs were found on the way
(below).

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
| OAuth metadata-URL and issuer checks | A04–A10 | 79 | `patch-06` | [internal](specs/README.md#internal-guarantees) |
| SEP-2243 header-value encoding (`mcp_headers.rs`) | G01–G04 | 39 | `patch-07` | [internal](specs/README.md#internal-guarantees) |
| Elicitation schema builders | X01–X75 | 109 | 65 `ORIGINAL`; 10 `patch-08` | [public](specs/README.md#public-guarantees) |
| `_meta` helpers (`meta.rs`) | Y01–Y27 | 44 | Y01, Y09, Y24 `ORIGINAL`; 24 `patch-09` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Task model (`task.rs`) | Q01–Q16 | 28 | Q09 `patch-10`; 15 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Tool model (`tool.rs`) | L01–L18 | 34 | L18 `patch-11`; 17 `ORIGINAL` | [public](specs/README.md#public-guarantees) |
| Resource model (`resource.rs`) | U01–U19 | 36 | 19 `ORIGINAL` | [public](specs/README.md#public-guarantees) |
| Content model (`content.rs`) | B01–B30 | 49 | B21 `patch-12`; 29 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Prompt model (`prompt.rs`) | P01–P14 | 28 | P01, P02 `patch-13`; 12 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| MRTR model (`mrtr.rs`) | V01–V14 | 24 | 14 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Capability builders (`capabilities.rs`) | J01–J47 | 59 | J30, J44 `patch-14`; 45 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Completion API (`model.rs`) | F01–F21 | 48 | F07–F09, F12 `patch-15`; 17 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Subscription filter API (`model.rs`) | Z01–Z13 (internal Z03a) | 27 | Z03, Z04, Z09 `patch-16` (Z03a patch-only); 10 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Initialization and discovery API (`model.rs`) | I01–I35 (internal I04a, I04b, I16a, I17a) | 67 | I04, I16–I19, I22 `patch-17` (I04a, I04b patch-only); 29 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Sampling API (`model.rs`) | O01–O45 (internal O34a–O34f) | 100 | O05, O34, O42–O45 `patch-18` (O34b–O34f patch-only); 39 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Tool-call API (`model.rs`) | D01–D11 | 26 | D04, D05, D07 `patch-19`; 8 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Request/notification parameter builders (`model.rs`) | RP01–RP43 | 71 | RP23–RP25, RP29 `patch-20`; RP26, RP27 `patch-17`; 37 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Second half of `model.rs` | MH01–MH39 | 82 | MH36 `patch-21`; MH33 `patch-18`; 37 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| `Annotations` builders (`model/annotated.rs`) | AN01–AN05 | 12 | 5 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| `handler/server` tool names, version negotiation and result conversions | HS01–HS15 (internal HS04a–HS04d) | 32 | HS01, HS02, HS04, HS05, HS15 `patch-22` (with HS04a–HS04d; HS04a, HS04c, HS04d patch-only); 10 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Values of the `Router` list answers and tools capability, as three private helpers that patch 24 extracts from `handler/server/router.rs` (proved about the patched copy; not the `Router` methods that call them) | RT01–RT03 | 3 | `patch-24` (all three patch-only) | [internal](specs/README.md#internal-guarantees) |
| `ToolRouter` registration and visibility (`handler/server/router/tool.rs`; proved about the copy with translation patch 25, with the notifier modelled as a ghost call counter) | TRR01–TRR17 (internal TRR07a) | 21 | `patch-25` (all eighteen) | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| `PromptRouter` registration (`handler/server/router/prompt.rs`; the `patch-26` targets proved about the copy with translation patch 26) | PRR01–PRR12 | 15 | PRR03, PRR04, PRR07–PRR11 `patch-26`; PRR01, PRR02, PRR05, PRR06, PRR12 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Targeted `transport/` helpers (`http_header.rs`, `server_side_http.rs`, `session/`, `tower.rs`, `client_side_sse.rs`, `streamable_http_client.rs`) | TR01–TR14, TR19–TR26, TR30–TR38, TR43, TR44 (internal TR12a, TR12b, TR13a–TR13c) | 48 | TR01–TR03, TR08, TR11–TR14, TR20–TR26 `patch-23` (with TR12a, TR12b, TR13a–TR13c, patch-only); 18 `ORIGINAL` | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| `Host` and `Origin` checks of the Streamable HTTP server, with the default configuration and its setters (`streamable_http_server/tower.rs`; proved about the copy with translation patch 27; not the async `handle`) | HV01–HV11 (companions C1–C6) | 25 | `patch-27` (all eleven) | [public](specs/README.md#public-guarantees), [internal](specs/README.md#internal-guarantees) |
| Protocol-header checks of the Streamable HTTP server (`streamable_http_server/tower.rs`; proved about the copy with translation patch 27; `validate_standard_headers` exact for its version gate and `initialize` branch, its tail relative to an opaque tool-name reader and outcome; not the async handlers) | PH01–PH11 (companions PHC1–PHC6) | 22 | `patch-27` (all eleven) | [internal](specs/README.md#internal-guarantees) |
| Four synchronous helper checks of the enterprise-managed authorization (`transport/auth/enterprise.rs`; EM01 and EM03 proved about the copy with translation patch 28; EM01 relative to the opaque `url` parser, EM03 up to the order of the set; not their callers, among them the validation of the token responses) | EM01–EM04 (companions EMC1–EMC6) | 10 | EM01, EM03 `patch-28`; EM02, EM04 `ORIGINAL` | [internal](specs/README.md#internal-guarantees) |
| Eight synchronous helpers of the skill catalog (`handler/server/skill_catalog.rs`; proved about the copy with translation patch 29; SC08 relative to the model of `HashMap::get`, its first entry with an equal key; not their callers, among them the walk of the skill directory and the file reads) | SC01–SC08 (companions SCC1–SCC5) | 13 | `patch-29` (all eight) | [internal](specs/README.md#internal-guarantees) |
| x-mcp-header annotation checks and request helpers (`transport/common/mcp_headers.rs`; PA01–PA10 and PAC1–PAC4 proved about the copy with translation patch 30, PAC5 about the definitions alone; PA09 relative to the opaque text of a float, PA01 to the opaque `Debug` escapes of a non-ASCII `type` text; not their callers, among them `standard_request_headers` and `validate_request_headers`) | PA01–PA10 (companions PAC1–PAC5) | 15 | `patch-30` (all ten) | [internal](specs/README.md#internal-guarantees) |
| Laws of the trusted models | `Theorems.External.*` | 121 | — | [internal](specs/README.md#internal-guarantees) |

The statement counts are restated theorems (1491 in all: 785 about the top-level public API, 195
about intermediate public functions and the skills and elicitation models, 390 about private,
crate-internal or patch-only functions, 121 laws of the trusted models; `specs/README.md`, "At a
glance"). The Rust functions of each group, and which statements are in `specs/Specs/` and which in
`proofs/Proofs/Internal/`: [`specs/README.md`, "Functions by
group"](specs/README.md#functions-by-group).

## Bugs found

Ninety-two bugs (H7–H20, H22–H99), all in upstream `7caec76`, none **reported upstream yet**
(reporting needs the project owner's go-ahead; H9 is to be reported privately first). The statements
describe the code as it is. Each bug, its source lines, the statements that show it and the cycle
that found it: [`docs/FINDINGS.md`](docs/FINDINGS.md).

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
- **H26:** `ToolAnnotations::is_destructive` reports a read-only tool with no destructive hint as
  destructive.
- **H27:** `ResourceContents::text` always sets the MIME type `text/plain`; `blob` sets none.
- **H28:** `ResourceTemplate` has no `size` field and no `with_size`, unlike `Resource`.
- **H29:** `ResourceContents::{text, blob}` take the content before the URI, unlike the other
  constructors.
- **H30:** the resource builders validate nothing (URI, URI template, MIME type, size, Base64).
- **H31:** `with_meta` replaces the whole `_meta` map instead of merging; `with_icons` replaces the
  icon list.
- **H32:** `EmbeddedResource::get_text` returns `""` for a blob resource, as for an empty text;
  there is no blob getter.
- **H33:** `ContentBlock::embedded_text` presets the MIME type `text/plain`, and its argument order
  `(uri, content)` is the reverse of `ResourceContents::text(text, uri)`.
- **H34:** the content `with_meta`/`with_annotations` setters replace the old value instead of
  merging.
- **H35:** the content builders validate nothing (Base64 data, MIME type, URI; empty strings
  accepted).
- **H36:** the deprecated `ToolResultContent::new` leaves `is_error` `None`, `error` accepts empty
  content, and neither sets `structured_content` or `_meta`.
- **H37:** `IntoContents` for `String` gives one `Text` block even for `""`, while `()` gives none.
- **H38:** `Prompt::new` and `Prompt::from_raw` have identical bodies; `from_raw` accepts no
  turbofish, and a `None` description needs a type annotation.
- **H39:** `PromptArgument::new` leaves `required` `None`, not `Some(false)`.
- **H40:** `InputRequiredResult::new(None, None)` builds a value that violates the type's
  documented invariant (at least one of `input_requests`, `request_state`); the crate's
  `Deserialize` rejects it, and on the wire the untagged `ServerResult` reads it as `CustomResult`,
  so the rmcp client reports `UnexpectedResponse`.
- **H41:** the doc of `InputRequiredResult::new` says "with both input requests and request state",
  while both are `Option`s stored unchecked.
- **H42:** `InputRequiredResult::from_input_requests` with an empty map gives a value the crate's
  `Deserialize` accepts but its own client refuses (`UnexpectedResponse`).
- **H43:** the seven sub-capability setters (`enable_tool_list_changed`, …,
  `enable_sampling_context`) silently do nothing when the sub-capability is `None`, which the
  typestate does not prevent (the builder fields are `pub`, the builders derive `Default`).
- **H44:** `enable_tasks` replaces settings already declared for the tasks extension by `{}`.
- **H45:** `enable_tasks` does not set the `EXTENSIONS` flag, so a later `enable_extensions` or
  `enable_extensions_with` replaces the map and silently drops the tasks declaration.
- **H46:** `CompletionInfo::with_pagination` stores `total` and `has_more` unchecked: e.g.
  `total = Some(0)` with 5 values, or `has_more = false` with `total` above the number of values.
- **H47:** `CompletionInfo::validate` checks only `values.len() ≤ 100`, not the consistency of
  `total` and `has_more`; the fields are `pub`, so `Default` and mutation, or `Deserialize`, can
  produce inconsistent values that pass it.
- **H48:** the defaults identify every application as the SDK itself:
  `Implementation::from_build_env` expands `env!` when rmcp is compiled, so
  `Implementation::default()`, `InitializeResult::new` and `default()` and
  `InitializeRequestParams::default()` report `rmcp 3.10.0`.
- **H49:** the default protocol version `2026-07-28` has no initialize handshake, yet the defaults
  of the initialize types (`InitializeRequestParams::new`, `InitializeResult::new`, both
  `default()`) carry it.
- **H50:** when the client's requested version is not supported, `negotiate_protocol_version`
  (`service/server.rs`) falls back to the server's own version whenever that version has the
  `initialize` handshake, without checking it against the supported list, contradicting its doc
  (HS04 since the `handler/server` cycle: spec `REVIEWED`, proof `CHECKED`, linkage `patch-22`).
- **H51:** one ToolResult answers every pending copy of its id: the balance check of
  `CreateMessageRequestParams::validate` removes all of them (`retain`), so
  `[use a, use a, result a]` validates.
- **H52:** the two balance errors of `CreateMessageRequestParams::validate` quote ids differently:
  the unbalanced error lists the remaining ids in `Debug` form, quoted and escaped, while the
  unmatched-id error inserts the id verbatim between single quotes, so an id containing `'`, a
  newline or a NUL cannot be delimited (`'it's'`).
- **H53:** no SDK code calls `CreateMessageResult::validate` (`Peer::create_message` returns the
  client's result unchecked), and a client does not validate the `CreateMessageRequestParams` it
  receives (not verified targets).
- **H54:** `CallToolResult::into_typed` reads only the first content block: a text block after a
  non-text first block is never read, and of several text blocks only the first is decoded.
- **H55:** `CallToolResult::into_typed` ignores `is_error`: an error result decodes exactly like a
  success result, and the error flag is not reported.
- **H56:** with no structured content and no text first block, `CallToolResult::into_typed` decodes
  `null` instead of returning an error, so an `Option`/`()` target silently gets `Ok(None)`/`Ok(())`
  for an empty or image-only result.
- **H57:** the doc of `CallToolResult::into_typed` says it converts the `structured_content` part,
  but without structured content it decodes the first text block or `null`.
- **H58:** the result constructors `with_all_items` (of `ListResourcesResult`,
  `ListResourceTemplatesResult`, `ListPromptsResult`, and, found with the second half of `model.rs`,
  `ListToolsResult` and `ListSkillsResult`, and so their `Default`s) and `ReadResourceResult::new`
  leave `ttl_ms` and `cache_scope` `None`; the field docs say "Required by spec version 2026-07-28,
  but optional here to maintain compatibility with older spec versions". The `ServerHandler`
  dispatch fills missing hints of all these result types before answering a 2026-07-28 peer
  (`fill_missing_cache_hints`); a result that does not pass through it lacks them when sent to a
  2026-07-28 peer: one from a custom `Service`, one serialized directly, or the `prompts/list` and
  `tools/list` answers of the SDK's own `Router`. By default the rmcp client does not cache such a
  result, and it treats an absent `cacheScope` as private; a client that applies the model's wire
  default for an absent `cacheScope` (`Public`, `model.rs` lines 1845–1847) and a positive default
  TTL may share such a result across users, while the compensated answer (`ttlMs: 0`, `private`) is
  never shared.
- **H59:** `SubscriptionsListenResultMeta::subscription_id` returns `None` both for an absent key
  and for a value that does not decode as a `RequestId`; both states arise only after mutation
  through the public `DerefMut` (H61).
- **H60:** `SubscriptionsListenResult::complete` omits the server information, of which the meta's
  schema says "Identifies the server software producing the response. Servers SHOULD include this
  field on every response unless specifically configured not to do so." Every SDK path adds it right
  after `complete` (in the server handler; the SDK's `Router` passes `subscriptions/listen` on to
  it), so only a custom `Service` returning `complete(id)` directly lacks it.
- **H61:** the public `DerefMut` of `SubscriptionsListenResultMeta` lets a caller remove the
  subscription-id key or overwrite it with an undecodable value, after which the value no longer
  deserializes through its own `Deserialize` (no Lean statement; `DerefMut` is not a target).
- **H62:** `ElicitResult::with_content` stores the content whatever the action, so a declined or
  cancelled result can carry content, although the field doc says "Only present when action is
  Accept."
- **H63:** `ClientRequest::method` returns a custom request's method verbatim (control characters
  and newlines included); by the untagged `Deserialize` (not covered, read from the source, lines
  4875–4876), a `tools/call` request whose params do not deserialize becomes `CustomRequest` and
  still reports `"tools/call"`, so a policy or log keyed on `method()` cannot tell it from the typed
  request.
- **H64:** `UpdateTaskParams::new` does not check that the `input_responses` keys correspond to
  outstanding input requests, though the field doc says each key MUST.
- **H65:** `Annotations::with_priority` stores any `f32` unchecked (NaN, `±inf`, outside
  `0.0..=1.0`), which `for_resource` rejects with a panic, and a received priority is not
  range-checked either (a huge wire number such as `1e39` becomes `inf`).
- **H66:** outside the years `0..=9999` (e.g. `+10000-…`, `-0001-…`, chrono's `MIN_UTC`/`MAX_UTC`)
  `Annotations::with_timestamp` writes `lastModified` with a signed year that is not RFC 3339,
  although its doc says "serialized as RFC 3339" (its offset `+00:00`, never `Z`, is valid RFC
  3339).
- **H67:** the length message of `validate_tool_name` says "characters" but counts bytes: 65 `é` (65
  characters, 130 bytes) give "exceeds maximum length of 128 characters (current: 130)".
- **H68:** the second length check of `validate_tool_name` is dead code: it is reached only for a
  name of at most 128 bytes.
- **H69:** the comment of `validate_tool_name` calls spaces and commas warnings, not validation
  failures, but both are outside the allowed set, so a name with one is invalid.
- **H70:** `ToolRouter::add_route` and `merge` ignore the validation result, so invalid names
  (empty, with spaces, 200 bytes, the look-alike `"t\u{43e}\u{43e}l"`) are registered and listed,
  with only a `WARN` log line, and a later route with the same name, valid or not, replaces an
  earlier one with no log line about the replacement, so a trusted tool can be shadowed silently
  (HS01 states validity; since TRRD16 TRR03 and TRR04 state the registration and the replacement,
  about the copy with translation patch 25).
- **H71:** `ErrorData::unsupported_protocol_version` echoes the requested version string verbatim in
  its data; through `negotiate_protocol_version` that is the client's `protocolVersion`, any string
  (Rust evidence; the data is opaque in Lean).
- **H72:** `into_tool_argument_error` turns an argument deserialization error into an `isError:
  true` tool result whose text is serde's message, which quotes the offending argument (e.g.
  `invalid type: string "<instruction-like text>", expected u32`), and drops the error's `data`.
- **H73:** in the `Err` branch of `IntoCallToolResult for Result<T, E>` a complete result gets
  `is_error = Some(true)`, and an input-required or task response becomes an internal error with the
  payload dropped.
- **H74:** rmcp hands the client-chosen version string (in `negotiate_protocol_version`) to
  `tracing` as a `Display` field and formats tool names (in `issue_tool_name_warning`) with `{}`
  into its `WARN` messages, without escaping them, at `DEBUG` on every fallback and at `WARN` on
  rejection or on a tool-name warning; what the log shows depends on the subscriber: the default
  `fmt` formatter of `tracing-subscriber` 0.3.23 writes ANSI escape sequences in the version field
  unescaped (upstream pull request tokio-rs/tracing#3619, open on 2026-12-08). No statement: the
  events are `ok ()` in the model.
- **H75:** the invalid-characters warning lists the characters in `HashSet` order with a fresh
  `RandomState`, so its text varies between calls (no statement).
- **H76:** in `negotiate_protocol_version` "has the handshake" is a byte comparison with
  `"2026-07-28"` (so `""` and `"1.0"` are echoed when listed, `"2026-07-28-draft"` never), list
  membership is by text, and of equal newest texts the later in the list is returned.
- **H77:** `EventId::from_str` reports every parse error as `InvalidIndex`, also a request id that
  does not parse; `InvalidNumericRequestId`, `InvalidRequestIdType` and `MissingRequestId` are never
  built.
- **H78:** `extract_scope_from_header` takes the first `scope=` substring anywhere in the lowercased
  `WWW-Authenticate` header (`Bearer xscope=evil, scope=read` gives `evil`; a `realm="no scope=x"`
  before the real parameter gives `x"`), not RFC 6750 auth-param parsing; the server still decides
  what to grant.
- **H79:** a quoted scope is not unescaped: `scope="a\"b"` gives `a\` (RFC 9110 quoted-string).
- **H80:** the 400 response of `validate_protocol_version_header` echoes the client's
  `MCP-Protocol-Version` text verbatim and sets no `Content-Type` (as H71).
- **H81:** `ExponentialBackoff::retry` truncates `current_times as u32`, so after `2^32` attempts
  the delay resets to the base, contrary to the comment "the delay stays monotonic".
- **H82:** an allowlist entry whose port is not a `u16` (out of range, empty or not decimal:
  `localhost:99999`, `localhost:`, `localhost:-1`) parses in http 1.6.0 with no port, so an
  `allowed_hosts` entry admits that host on every port, and an `allowed_origins` entry
  (`http://localhost:99999`) that origin on every port, although the `allowed_origins` documentation
  says that an explicit port matches only that port (`tower.rs` lines 260–266; TRD25).
- **H83:** the `Router` answers routed `tools/call` and `prompts/get`, and its own `tools/list` and
  `prompts/list`, without `ServerHandler`'s `handle_request`, so none of its steps runs: the `_meta`
  protocol-version and required-metadata checks (the handler answers -32022 or -32602), the SEP-2663
  task gate (a task result reaches a peer that declared no tasks capability; the handler: -32021),
  the `InputRequiredResult` gate (it reaches a 2025-11-25 peer; the handler: -32600), the legacy
  strip (`resultType: "complete"` kept for 2025-11-25 and older peers and peers with no version)
  and, for `prompts/get`, the `RESOURCE_NOT_FOUND` mapping (for `tools/call` the handler returns an
  error of `call_tool` before the mapping too; H86); no statement: from reading and reviewers'
  scratch sessions, the list answers also pinned by patch-02 tests; medium severity (RTD11).
- **H84:** in a `serve_server` session a repeated `initialize` stores the client's requested
  protocol version as peer info, unnegotiated and unchecked (any string; versions compare as
  strings, so `zzz-not-a-version` counts as 2026-07-28 or later), while the client was answered with
  the negotiated version; later requests and the server's own requests to the client are gated by
  it; not specific to `Router`; no statement: from reading and a reviewer's scratch session; medium
  severity (RTD11).
- **H85:** `ToolRouter::add_route`, `merge` and `remove_route` send no
  `notifications/tools/list_changed` (only `disable_route` and `enable_route` do), so a client keeps
  a stale tool list after tools are added, removed, replaced or hidden at runtime; found from
  reading, stated since TRRD16 by TRR03–TRR05, TRR15 and TRR16 (no notifier call), about the copy
  with translation patch 25; low severity (RTD11).
- **H86:** an error that `ServerHandler`'s `handle_request` returns early (a user handler's
  `call_tool`, `list_skills` or `get_skill` error, passed on with `?`) skips the mapping of
  `RESOURCE_NOT_FOUND` to `INVALID_PARAMS`, so a 2026-07-28 peer receives the legacy -32002,
  contrary to the comment of `handler/server.rs` lines 326–327 and to the documentation of
  `ErrorData::resource_not_found`; no statement: from reading, confirmed in reviewers' scratch
  probes; low severity (RTD12).
- **H87:** a route's map key and its `attr.name` can differ (through the public field `map`):
  `list_all` filters and lists by `attr.name`, while `has_route`, `is_disabled`, `get`, `call`,
  `remove_route` and the notification check use the key, and `merge`, `Add` and `AddAssign` re-key
  the other router's routes by `attr.name`; for such a route, a tool disabled by its listed name
  stays callable by its key, removing a listed name leaves its tool and removes whatever is stored
  under that name, a `tools/list` answer can carry a name twice, in an order that follows the hash
  table and may differ between runs (TRRSR-2, TRRD17), and a `tools/call` of an advertised name can
  run another route's handler; stated about the copy with translation patch 25 by TRR13 (by
  `attr.name`), TRR05–TRR09, TRR14 and TRR07a (by key) and TRR04, TRR15, TRR16 (re-keying); `call`
  from reading and a reviewer's probe; low severity (TRRD10, observation O1; TRRD17).
- **H88:** `disable_route` calls the notifier before it inserts the name into the disabled set, and
  the SDK's own notifiers call `tokio::spawn`, which panics outside a Tokio runtime, so a
  `disable_route` of a visible tool, on a router with an SDK notifier bound (`bind_peer_notifier`,
  or the deferred one of `Router::new` once a peer is bound), called from a thread outside a Tokio
  runtime panics and leaves the tool enabled (fails open); no statement: the model's notifier always
  returns (a stated exception); from the patch-02 tests and reading; low severity (TRRD10,
  observation O5).
- **H89:** a prompt route's map key and its `attr.name` can differ (through the public field `map`),
  as H87: `PromptRouter::list_all` lists by `attr.name`, while `has_route`, `remove_route` and
  `get_prompt` (from reading) use the key, so a listed prompt may not be reachable by its name, a
  name can be listed twice, and removing a listed name leaves its prompt and removes whatever is
  stored under that name; `merge`, `Add` and `AddAssign` re-key by `attr.name`; stated by PRR05 and
  PRR06 (by key, `ORIGINAL`) and, about the copy with translation patch 26, by PRR07 (listing) and
  PRR04, PRR08, PRR09 (re-keying); low severity (PRRD12, observations O2, O3).
- **H90:** `PromptRouter::add_route` silently replaces an earlier prompt of the same name, and on
  `merge`, `+` and `+=` the other router's prompt wins; no name is validated, and, unlike H70, not
  even a `WARN` line is logged (from reading); stated about the copy with translation patch 26 by
  PRR03, PRR04, PRR08, PRR09 and PRR11; low severity (PRRD12, observations O1, O11).
- **H91:** the default configuration of the Streamable HTTP server checks no `Origin`, which the MCP
  specification requires; the default `Host` allowlist still applies; stated by HV06 (the default
  values), HV04 and HV05 (what they decide) and the companions C4 and C6; medium severity (HVD7,
  observation O4).
- **H92:** of several `Host` headers only the first is checked, where RFC 9112 requires a 400;
  stated by HV03 and HV05; low severity (HVD7, observation O1).
- **H93:** the `Host` header decides although the request target names another authority, against
  RFC 9112 and RFC 9113; stated by HV03 and HV05; low severity (HVD7, observation O2).
- **H94:** user information in a `Host` value is dropped, not refused; stated by HV03 and HV05; low
  severity (HVD7, observation O9).
- **H95:** brackets in a host are not held to the form of an IP literal: what follows the closing
  bracket, other than a final port, is ignored and a plain name in brackets is compared as the name;
  for `Host` by HV03 and HV05 through the exact `Authority` model, for `Origin` from the sources;
  low severity (HVD4, HVD7).
- **H96:** an `Origin` whose port is not a `u16` is read as one without a port, so the scheme's
  default port is supplied; stated by TR24, TR26 and HV04 for every outcome of the opaque URI
  parser; low severity (HVD4, HVD7, HVD11).
- **H97:** protocol versions are compared as text, so a version text that sorts from `2026-07-28` on
  counts as a version from 2026-07-28 on and an unknown one that sorts before it as a legacy one;
  stated by PH02, PH08, PH11 and PHC4; low severity (PHD13, observation O1).
- **H98:** of `MCP-Protocol-Version` only the first value is read (O9), and
  `validate_standard_headers` skips all its checks unless that value is header text from 2026-07-28
  on in text order (O10); stated by PH11 and PHC4, the first value also by PH01, PH02 and PH08; low
  severity (PHD13, PHD14).
- **H99:** the 405 of `method_not_allowed_response` says `Allow: POST` on the `GET` and `DELETE`
  paths of servers that support those methods; the response stated by PH10, the paths from reading;
  low severity (PHD13, observation O12).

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
  although its doc says `None` means unlimited retention;
- `tool.rs` (decision LS2): `is_idempotent` does not read `read_only_hint` either and falls back to
  `false`; `ToolAnnotations::with_title` is a constructor with every hint `None`;
  `Tool::new_with_raw` stores the given description although its doc says "(no description)";
- `prompt.rs` (decision PS2): the setters replace whole, and `Prompt`'s `description` and
  `arguments` have no setter; nothing is validated; `PromptMessage::new_resource` with text `None`
  gives a blob with `""` and takes no blob data, has two adjacent `Option<MetaObject>` parameters
  and takes `String`, not `impl Into<String>`; the text constructors set annotations to `None`;
- `mrtr.rs` (decision VS2): the continuation fields are not validated (an empty `request_state` is
  stored and retried); `with_meta` replaces the `_meta` map whole; `with_meta` keeps a changed
  `result_type`; in `ServerResult` the request kind of an `InputRequired` response is lost; the
  `From` wrappers do not check the payload's `result_type`;
- `capabilities.rs` (decision JS2): `enable_<field>` and `enable_<field>_with` replace a value
  already in the field (set through the `pub` fields); `supports_tasks` tests only the presence of
  the exact tasks key in `extensions`, whatever its settings;
- completion API of `model.rs` (decision FS2): `has_more_results` reads an absent `has_more` as
  "no more results"; `Reference::for_prompt` sets no title; `get_argument` gives `None` both without
  a map and for a missing name; `with_arguments` of an empty map differs from `new()` but has no
  arguments; `CompleteResult::default()` sets `result_type` to `complete`; the `as u32` cast of
  `with_all_values` never truncates; `with_context` and `with_title` replace; no builder validates
  its strings; nothing in the SDK calls `validate`;
- subscription filter API of `model.rs` (decision ZS2): `intersection` filters `self`'s URI list
  (order, duplicates) and turns an empty result into `None`, `supported_by` keeps `Some(vec![])`; an
  empty iterator gives `Some(vec![])`, unlike `new()`; `is_subset_of` treats `Some(vec![])` like
  `None` and ignores order and multiplicity; `Some(false)` flags are not kept; `supported_by` keeps
  the URIs exactly when `resources.subscribe` is `Some(true)`; `resource_subscriptions` replaces,
  `resource_subscription` appends; `SubscriptionsListenRequestParams::new` leaves the required
  `_meta` unset (the SDK send path fills it); no builder setter clears a flag or the list;
- initialization and discovery API of `model.rs` (decision IS2): `has_initialize` and `known_up_to`
  compare the UTF-8 bytes, not dates; `DiscoverResult::server_info` gives `None` for an absent
  `_meta`, an absent key and a value that does not decode alike; `from_server_info` drops the
  configured version and overwrites the server-info key; `from_discover_result` does not check the
  version and keeps the server info twice; the discovery path round-trips the server info through
  serde; the setters validate and normalise nothing;
- sampling API of `model.rs` (decision OS2): `CreateMessageRequestParams::validate` matches in
  order and once (a ToolResult before its ToolUse, or a second one for an answered id, is
  unmatched); every role check of a message runs before its mixing check, and the role and mixing
  pass runs before the balance pass; it accepts no messages, empty content and any ids, and does not
  read `tools`, `tool_choice` or the other fields; a ToolResult may answer any earlier ToolUse; the
  setters store any `f32`, an empty vector as `Some([])` and any stop reason;
  `CreateMessageResult::validate` checks only the role; `TryFrom<ContentBlock>` rejects resources
  and resource links; `ToolChoice::none()` is `Some(None)`, not the default `None`;
  `SamplingContent::default()` is empty;
- tool-call API of `model.rs` (decision DS2): `into_typed` with structured content present decodes
  it whatever the content, never falling back to the text; `Default` sets `is_error` to `None`,
  `success`/`structured` to `Some(false)`, `error`/`structured_error` to `Some(true)`;
  `structured`/`structured_error` duplicate the value as one block of compact JSON text (keys in
  byte order, no whitespace); the setters store without checks and replace (any tool name, any
  arguments, `input_responses` and `request_state` not paired); on the wire (not stated, the custom
  `Deserialize` is not a target) `"structuredContent": null` counts as present while
  `"content": null` and `"isError": null` count as absent;
- request/notification parameter builders of `model.rs` (decision RPS2): `with_cursor(None)` clears
  the cursor; the progress values are stored unchecked (`F64` only moved); the `Default` of a
  paginated result is `with_all_items` of an empty vector, so `result_type: Some(COMPLETE)`; the
  setters replace without checks (`with_meta` cannot clear, `input_responses` and `request_state`
  not paired); URIs and names are not validated; the subscription id is stored as its JSON value and
  `set_subscription_id` replaces that key only; `server_info` of the listen-result meta is `None`
  for an absent key and for a value that does not decode (as IR5); the logging builders store the
  level, the data and the logger name as given;
- second half of `model.rs` (decision MHS2): `strip_result_type_for_legacy_peer` strips only exactly
  `"complete"` and only on ten result variants (the task results keep theirs, so a strict legacy
  peer may report a completed `tasks/update` or `tasks/cancel` as failed);
  `fill_missing_cache_hints` fills seven variants, only complete results, keeps hints already set
  and fills a missing scope with `Private`, although an absent scope reads as `Public` on the wire;
  the `TryInto<CancelledNotification>` impls convert only the typed variant, not a custom
  notification named `notifications/cancelled`; the elicitation wire conversion never fails and
  checks no URL; URIs and task ids are stored unchecked; the setters replace without checks or merge
  (`with_meta` drops earlier keys); the `Default`s of `ListToolsResult`, `ListSkillsResult` and
  `GetPromptResult` carry `result_type: Some(COMPLETE)`; the empty results ignore their argument and
  `task_ack` is `TaskAckResult::new()`; stripping and filling are idempotent, and a non-complete
  result gets no hints;
- `model/annotated.rs` (decision ANS2): a non-finite priority serializes as `null` and reads back as
  `None`, so `Some(NaN)` and `Some(±inf)` do not round-trip (a huge wire number read as `inf` is
  part of H65); `with_audience(vec![])` stores `Some([])`, not `None`, and keeps duplicates;
  `with_timestamp` overwrites any earlier `last_modified`, including a verbatim string kept by
  `Deserialize`, and writes second `60` for chrono's leap-second representation also at an instant
  that is not a leap second (not part of H66); `with_timestamp_now` reads the wall clock (not
  monotonic) and panics before 1970 or outside chrono's range; no setter can clear its field;
- targeted `transport/` code (decision TRD20): `EventId::from_str` accepts non-canonical texts
  (`+5`, `007`, `1/02`); `validate_custom_header` lets `MCP-Protocol-Version` and the SEP-2243
  headers through (with the client worker, read from untranslated code: a custom
  `MCP-Protocol-Version` header is sent on the initialization requests and kept unless the server's
  version is a valid header value); any `q` weight other than the five zero forms is acceptable;
  `accepted_media_types` keeps empty and non-`type/subtype` essences and skips a value that is not
  valid header text; `validate_protocol_version_header` checks the encoding first, reads the first
  value only and compares exactly; every other JSON-RPC error is sent with status 200; the default
  retry policies retry forever, the exponential delay uncapped up to about 136 years; any
  `Retry-After` text of at most 128 bytes is kept; an empty body and the body `<empty>` give the
  same preview, a preview has at most 256 bytes; `normalize_host` trims brackets at both ends; an
  allowlist entry that `Authority::try_from` refuses is a host without port; an empty `Host` list
  admits every host, an empty `Origin` list nothing (its caller, HV04, accepts every request then
  unless the enforcement flag is set), and an entry with a port never admits a host without one; a
  `Host` with a trailing dot (`localhost.`) is refused by an entry without the dot (an empty list
  admits it, TRSR-B10; TRD22, fails closed); the origin's path, query and user information are not
  looked at; `parse_allowed_origin` trims twice;
- `Router` code (decision RTD11): the `tools/list` and `prompts/list` arms ignore the request's
  cursor and return the whole list (`next_cursor` `None`); `Router`'s `get_info` always sets
  `tools.list_changed = Some(true)`; no SDK serving path shows that `get_info` to a client
  (`initialize` and `discover` read the handler's own `get_info`, and `StreamableHttpService` cannot
  serve a `Router`);
- `ToolRouter` code (decisions TRRD10, TRRD17): `merge`, `Add` and `AddAssign` keep self's notifier
  and `transparent_when_not_found` (O2); `disable_route` calls the notifier before its insert and
  `enable_route` after its removal (O3); `with_disabled` hides a tool but never calls the notifier
  (O4); `a + b` keeps the left operand's notifier, so `other + router.tool_router`, or assigning to
  the public field `router.tool_router` a router without its notifier, drops the deferred notifier
  of `Router::new`, while `router.tool_router += other` and `router.tool_router + other` keep it
  (TRRSR-1, from reading; cross-reference H85);
- `PromptRouter` code (decision PRRD12): `list_all` sorts by bytes, case-sensitive (O4); lookups are
  exact, and removing an absent name reports nothing (O5); no change of the prompt list sends
  `notifications/prompts/list_changed`, and by default none is promised; a handler that declares
  `prompts.list_changed` must send it itself (O6, from reading; cross-reference H85); and, from
  reading, about functions that are not targets: the not-found error of `get_prompt` echoes the
  requested name and lists all prompt names (O7), `Debug` prints three fields of a route (O8),
  clones share handlers (O9), and the iteration order is unspecified (O10).
- `Host` and `Origin` checks (decisions HVD7, HVD10): of several `Origin` headers the first is read
  (O1); an empty `Host` list lets every well-formed host pass (O3); `null` is an origin like another
  (O5); a request without an `Origin` passes also when the check is on (the second half of O4,
  HVD10); the port rules (O6); names and addresses compared as text (O7, O8); a comma is part of a
  host name (O9); the form of the refusals (O10); an `Origin` naming the request's own host is not
  excused (O11); the "encoding" refusals cover valid UTF-8 outside ASCII (O12); the setters accept
  every text (O13).
- Protocol-header checks (decisions PHD13, PHD28): a header value that is not visible ASCII is
  absent for PH02 and PH11, present for PH03 and refused by PH01 and TR14 (O2, O3); the rules for
  `server/discover` (O4); notifications, responses and errors exempt from PH02 and PH04,
  notifications checked by PH11 (O5); no batch variant (O6); `_meta` versions compared with the
  header whatever the version, messages that repeat the header text (O7); header values compared
  byte for byte (O8); the version of an `initialize` request checked only against its header (O11);
  every admitted `initialize` request legacy (O13); the order and repetition of the checks in the
  async handlers (O14, O17); no `id` member for a `None` id (O15); the discover lifecycle before the
  `_meta` version (O16); a `tools/call` notification checked like a request (O18); a request of a
  known method whose `params` deserialize only as a `CustomRequest` is not that request for the
  checks (O19, O20); above the gate of PH11 a response or error passes unchecked (O21), and so does
  a message whose serialization fails, probably unreachable (O22).
- Enterprise-managed checks (decision EMD17): the scheme compared after the parser lowercased it
  (O1); `localhost` the only loopback domain, in any letter case (O2); all of 127.0.0.0/8 loopback,
  also in the parser's other notations (O3); `::1` the only loopback IPv6 address (O4); some of the
  parser's repairs accepted (O5); any username, password or fragment refused, an empty userinfo
  dropped by the parser (O8); any query and port accepted (O9); scope tokens are the non-empty
  strings of `NQCHAR` bytes (O10); `parse_scope` gives `None` for an empty part (O11), a repeated
  part (O12) or a part with a byte outside `NQCHAR`, such as a tab, a newline or a no-break space
  (only the space separates) (O13); `Resource::is_exact` holds only for exactly one value equal to
  the expected text (O14), compared byte for byte (O15); the host of an `https` endpoint not
  restricted (O25).
- Skill-catalog helpers (decision SCD15): `parent` and `file_name` split at the last `/` only (O1);
  `uri_of` keeps the ASCII letters and digits and `-`, `.`, `_`, `~`, `/` and writes every other
  byte as `%` and two upper-case hexadecimal digits (O2), and is injective (O3); `mime_type_of` uses
  only the text after the last `.` of the file name, lowered in ASCII only (O5); `is_textual`
  compares case-sensitively and without parameters, so `application/json;charset=utf-8` is not
  textual (O6); `is_manifest` holds for any entry that is not a directory, also an `Unsupported`
  one, whose file name is exactly `SKILL.md` (O7); both limits of `check_walked` are inclusive,
  directories are neither counted nor summed, and an `Unsupported` entry is refused before the
  limits (O8); the byte total of `check_walked` is a `u64` sum, and in the translated configuration
  (overflow checks on) sizes whose total exceeds `u64::MAX` make it panic (O9); `directory_child`
  gives a file the size of the bytes held in the snapshot, not the size the walk recorded (O11).
- x-mcp-header annotation checks (decision PAD19): the off-chain scan keeps the chain only through
  `properties`, scans the member values of `$defs`, `definitions`, `dependencies`,
  `dependentSchemas` and `patternProperties` and the values of every other key but `default`,
  `const`, `enum`, `examples` and `dependentRequired` as subschemas off the chain, and does not scan
  a `properties` value that is not an object (O1); `$ref` is not followed (O2); no annotation is
  trimmed, and PA04 keeps every non-empty string annotation without the token, duplicate and type
  checks of PA01 (O3); duplicates are compared after ASCII lower-casing, and the header name
  `Mcp-Param-` followed by the annotation compares case-insensitively (O4, PAD20); one `seen` set in
  the order of PA02, the later of two equal annotations reported, paths joined with `.` as written
  (O5); the `type` must be exactly `string`, `integer` or `boolean` (O6); the first failure wins, in
  a fixed check order (O7); `extract_name` compares the method exactly and returns the name as it is
  (O8); `primitive_to_string` writes a string as it is and a number by `Display` of
  `serde_json::Number` (O9); no bound on the number or length of annotations (O12); `value_at`
  follows object members only, by exact keys (O15).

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

Each guarantee (see "What this is") holds under the stated premises of its statement. The Rust code
is translated by Charon and Aeneas from a patched copy of the crate (`scripts/aeneas-translate.sh`);
the translation is committed and regenerated byte for byte by CI; proofs are checked by Lean's
kernel, and `scripts/lean-guard.sh` audits the sources, the build log and every constant's axioms.
The second half of `model.rs` (MH01–MH39: translation patch 21, the `Extensions` opaque entry, the
Lean build and guards of its 82 statements, the 14 `mh21_*`, its linkage of 37 `ORIGINAL`, MH33
`patch-18`, MH36 `patch-21`), `model/annotated.rs` (AN01–AN05: translation, the Lean build and
guards of its 12 statements, the 6 `an_*`, 5 `ORIGINAL`) and the `handler/server` targets HS01–HS15
(translation patch 22, the Lean build and guards of its 32 statements, the 15 `hs_*`, 10 `ORIGINAL`
and 5 `patch-22`) have run on GitHub CI on BAIF `main`: the workflows "Lean build", "Aeneas
translation" (with `scripts/check-original-linkage.sh`) and "Patched tests" passed at the merges of
BAIF PR #43 (`704db6c`, 2026-12-05), BAIF PR #44 (`12d9dc2`, 2026-12-06) and BAIF PR #46 (`e9415e5`,
2026-12-08). The `transport/` targets TR01–TR44 (translation patch 23, the Lean build and guards of
its 48 statements, the 51 `tr_*`, 18 `ORIGINAL` and 15 `patch-23`) ran on GitHub CI on BAIF `main`
at the merge of BAIF PR #48 (`ea6468a`, 2026-12-11), with Aeneas `nightly-2026.11.28-b434e6e`. The
CI runs named above used Aeneas `nightly-2026.11.28-b434e6e`; every result merged on BAIF `main` has
been checked with the toolchain of 2026-12-11 (Aeneas `nightly-2026.12.08-0a8562f`, human decision
AU5) locally and on GitHub CI on BAIF `main` since the merge of BAIF PR #50 (`6135bab`, 2026-12-12).
With that toolchain, the `Router` helpers RT01–RT03 (translation patch 24, the Lean build and guards
of their 3 statements, the 4 `rt_*`) and the `ToolRouter` targets TRR01–TRR17, TRR07a (translation
patch 25, the Lean build and guards of their 21 statements, the 21 `trr_*`) ran on GitHub CI on BAIF
`main` at the merges of BAIF PR #52 (`3b2bddd`, 2026-12-13) and BAIF PR #55 (`2acda29`, 2026-12-15).
The `PromptRouter` targets PRR01–PRR12 (translation patch 26, their 15 statements, the 19 `prr_*`, 5
`ORIGINAL` and 7 `patch-26` linkages) ran on GitHub CI on BAIF `main` at the merge of BAIF PR #57
(`56aa015`, 2026-12-16). The `Host` and `Origin` checks HV01–HV11 (translation patch 27, their 25
statements and the 2 laws of the `Authority` model, the 13 `hv_*`, 11 `patch-27` linkages) ran on
GitHub CI on BAIF `main` at the merge of BAIF PR #59 (`bb4681b`, 2026-12-18). The protocol-header
checks PH01–PH11 (the PH hunks of translation patch 27, their 22 statements, the 7 `ph_*`, 11
`patch-27` linkages) ran on GitHub CI on BAIF `main` at the merge of BAIF PR #60 (`9dd877f`,
2026-12-21). The enterprise-managed checks EM01–EM04 (translation patch 28 and the feature
`auth-enterprise-managed`, their 10 statements and 1 law, the 7 `em_*`, 2 `patch-28` and 2
`ORIGINAL` linkages) ran on GitHub CI on BAIF `main` at the merge of BAIF PR #61 (`a0e03db`,
2026-12-23). The skill-catalog helpers SC01–SC08 (translation patch 29 and the feature `skills-fs`,
their 13 statements, the 9 `sc_*`, 8 `patch-29` linkages) ran on GitHub CI on BAIF `main` at the
merge of BAIF PR #62 (`f11f4c8`, 2026-12-25). The x-mcp-header annotation checks PA01–PA10
(translation patch 30 and the linkage-check changes, PAD3, PAD6; their 15 statements, the 13 `pa_*`,
10 `patch-30` linkages) ran on GitHub CI on BAIF `main` at the merge of BAIF PR #63 (`420b895`,
2026-12-29); the 111 controls of `scripts/linkage/controls.py`, which no workflow runs, passed
locally. With the toolchain of 2026-12-29 (Aeneas `nightly-2026.12.24-e70d34e`, human decision AU11)
the three workflows passed on BAIF `main` at the merge of BAIF PR #65 (`e1a7207`, 2026-12-30), with
every result then on `main`.

**What `patch-0N` means for the claim.** The `patch-01` results are about upstream plus the
`request_state_wire` refactor of translation patch 01 (rule **D2**, the "D2 fallback": the refactor
did not land in the SDK source, so it is a translation patch applied only to the translated copy).
The link between the patched and the unpatched code is tested, not proved: the patch's byte-identity
regression tests run on the patched copy (`patched-tests.yml`), and a differential run of upstream
against the patched copy found no difference. If the refactor lands upstream, patch 01 can be
deleted and these targets can become `ORIGINAL`. Patches 03, 04, 05, 06, 07, 08, 09, 10, 11, 12, 13,
14, 15, 16, 17, 18, 19, 20, 21, 22 and 23 are small behaviour-preserving rewrites (each hunk is
explained in the patch header; for patch 16 hunk S3, under the Rust-level iterator condition of
decisions ZD5–ZD5c; for patch 22 hunk S3, whose recursion takes a stack frame per element where
upstream uses constant stack, with the stack depth as a stated exception, (W) of `specs/README.md`,
decision HSD5a, `docs/TRUSTED_BASE.md`; for patch 23, with two patch-induced premises from one
bound, premise (F) of TR12 and clause (1) of `AcceptFits` of TR13, unreachable in practice, decision
TRD12). Patch 24 is an extraction: it moves three expressions of `Router` (upstream `router.rs`
lines 121–124, 144–147 and 155–159) into private synchronous helpers (hunk G1 with a closure for the
function item `Default::default`), so RT01–RT03 are about functions that exist only in the patched
copy; that `Router::handle_request` and `Router::get_info` return their values is the patch's
argument ("Why the behaviour is unchanged"), backed by the four patch-02 `rt_*` tests, not a Lean
theorem (decisions RTD1, RTD4). Patch 25 (hunks N1, N2, A, L, M; decisions TRRD1–TRRD9) moves the
notifier trait object of `ToolRouter` behind the newtype `prim::Notifier`, makes `notify_if_visible`
take `&mut self`, reads the field `attr` of the opaque `ToolRoute` through `prim::tool_attr` and
moves two expressions unchanged into `prim`; in the model the notifier is a ghost call counter
(`calls`), so TRR01–TRR17 and TRR07a hold for that model only: the model's `notify` always returns,
and what the callback does, or a callback that panics or does not return, is not modelled (rule
"Notifier counter" of `docs/TRUSTED_BASE.md`; bug H88); it adds no patch-induced premise and is
backed by the 21 `trr_*` patch-02 tests, 12 of which count the notifier's calls (TRRD3). Patch 26
(hunks A, L; decisions PRRD1–PRRD4) reads the field `attr` of the opaque `PromptRoute` through
`prim::prompt_attr` and moves the iterator chain of `list_all` unchanged into `prim::all_prompts`;
it adds no patch-induced premise, its models are exact up to the order of the `HashMap` entries and
the clone of each `Prompt`, and it is backed by the 19 `prr_*` patch-02 tests. Patch 27 (hunks D,
B1, B2, H1, V1, V2, S1, S2; decisions HVD1, HVD2, HVD6) puts the trait object of the public field
`session_store` behind the newtype `prim::SharedSessionStore` (a changed public type, in the
translated copy only), builds the two response bodies and reads the `Host` and `Origin` values
through the `prim` functions of patch 23, moves the seven `tracing` events into `prim::warn_*` (not
modelled) and writes the `collect` of `with_allowed_hosts` and `with_allowed_origins` as `next`
loops, which agree with upstream only under the Rust-level iterator condition of decisions ZD5–ZD5c
(as hunk S3 of patch 16; stated in HV07 and HV09); it adds no patch-induced premise and is backed by
the 13 `hv_*` patch-02 tests. Its PH hunks (J, T, W, F, M, H, K, A, N, L1 of `tower.rs`, L2 of
`service.rs`; decisions PHD1–PHD4, PHD7 and PHD9; signed off on 2026-12-19, PHD15) translate the
protocol-header checks PH01–PH11: they move the error bodies, the tail of
`validate_standard_headers`, the `tracing` event of PH01, the message texts, the `_meta` read
through `Extensions` and the header reads into `prim` functions, replace the `matches!` tests and
the analysis of the message in `is_legacy_request` and `validate_standard_headers` by private
helpers, and pass two function items as closures; hunk G (PHD5) writes two `!=` as `!a.eq(b)`; they
add no patch-induced premise (the statements PH01–PH11 and PHC1–PHC6, signed off on 2026-12-20,
PHD24, have none), and they are backed by the 7 `ph_*` patch-02 tests and 136 mutants (133 killed, 3
equivalent). Patch 28 (hunks E1 and S1; decisions EMD1–EMD5, signed off on 2026-12-22, EMD12) writes
the nested patterns of the `match` on `url.host()` in `validate_endpoint` (EM01) as a nested `match`
and its `!=` as `!a.eq(b)`, and moves the `split` and `all` expressions of `parse_scope` (EM03)
unchanged into the new opaque module `prim`; it adds no patch-induced premise (the statements
EM01–EM04 and EMC1–EMC6, signed off on 2026-12-23, EMD16, have none; the case hypotheses of EMC1,
EMC2 and EMC5 select inputs, EMD13), its models are exact up to the order of the elements of the set
and its hash builder (EMD8), and it is backed by the 7 `em_*` patch-02 tests and 70 mutants (64
killed, 6 equivalent). Patch 29 (hunks P1, U1, T1, M1, I1, C1 and D1; decisions SCD1–SCD6, signed
off on 2026-12-24, SCD9) moves the `str` pattern calls, `String::from(URI_SCHEME)`, the `format!`
calls and the iterator chains of `check_walked` unchanged into the new opaque module `prim` of nine
functions, writes the byte loop of `uri_of` as `for &byte in path.as_bytes()` with `char::from`, the
`!=` of `is_manifest` as `!a.eq(b)` and the function item `Into::into` of `directory_child` as a
closure; it adds no patch-induced premise (the statements SC01–SC08 and SCC1–SCC5, signed off on
2026-12-25, SCD14, have none), its nine models are exact, and it is backed by the 9 `sc_*` patch-02
tests and 53 mutants (52 killed, 1 equivalent). Patch 30 (hunks N, G, P, C, H, V, A and O; decisions
PAD1–PAD12, signed off on 2026-12-28, PAD12) moves `ToString`, `[&str]::join`, `str::chars().all`
and five `format!` of `mcp_headers.rs` unchanged into nine new functions of the opaque module `prim`
of patch 07, reads the variants of the opaque `Value` through its accessors, writes the method
tables of `extract_name` as `matches!` patterns, `Value::get` as a private helper and the loops and
iterator adaptors as recursions over the same iterators (ten `partial_fixpoint` definitions, whose
stack depth is a stated exception, PAD3, PAD4); it adds no patch-induced premise (the statements
PA01–PA10 and PAC1–PAC5, signed off on 2026-12-28, PAD18, take only Lean-only size premises that
every Rust value meets, among them (C), the bound of the Aeneas `Vec::push`, PAD13), its models are
exact, and it is backed by the 13 `pa_*` patch-02 tests, 92 mutants (all killed) and a differential
test. Since patch 18 (hunk R1, `#![feature(register_tool)]`, decision OD1) the patched copy builds
only on a nightly toolchain (`nightly-2026-11-25`).

**Toolchain.** Aeneas `nightly-2026.12.24-e70d34e`, Charon `0.1.343`, Rust `nightly-2026-11-25`,
Lean `v4.36.0` (since 2026-12-29, human decisions AU11–AU14, on GitHub CI on BAIF `main` since the
merge of BAIF PR #65 (`e1a7207`, 2026-12-30); until 2026-12-29 Aeneas `nightly-2026.12.08-0a8562f`
and Charon `0.1.338`, since 2026-12-11, human decisions AU5–AU8, on GitHub CI on BAIF `main` since
the merge of BAIF PR #50 (`6135bab`, 2026-12-12); until 2026-12-11 Aeneas
`nightly-2026.11.28-b434e6e` and Charon `0.1.329`, human decisions AU1–AU3); the history of the
toolchain and what the upgrades of 2026-11-29, 2026-12-11 and 2026-12-29 changed are in
[`docs/TOOLCHAIN.md`, "Toolchain"](docs/TOOLCHAIN.md#toolchain).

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
| `trusted/` | `RmcpExternal` | `patches/` (translation patches 01, 03–30 (24 signed off on 2026-12-13, RTD4; 25 signed off on 2026-12-14, TRRD9; 26 signed off on 2026-12-16, PRRD4; 27 signed off on 2026-12-17, HVD6; its PH hunks for PH01–PH11 signed off on 2026-12-19, PHD15; 28 signed off on 2026-12-22, EMD12; 29 signed off on 2026-12-24, SCD9; 30 signed off on 2026-12-28, PAD12) and the test-only patch 02; `README.md`: rules, registry, lifecycle); `issues/` (the drafted Aeneas/Charon issues with their standalone reproducers, run by `scripts/aeneas-issues.sh`); `Rmcp/` (hand-written external models: definitions, structures and `opaque` constants, no axiom); `evidence/README.md` (justification of each external model, its Rust sources and tests, and the map of upstream tests); `aeneas-bundle.sha256` (expected digests of the Aeneas release assets); `axioms.lock`, `native-axioms.lock` (both empty); `translation-pins.txt` |
| `specs/` | `Defs`, `Specs` | the top-level public API only (public functions called by no other verified function): `README.md` (index of every guarantee), the definitions used by public statements (`Defs/`), the public spec files (`Specs/`); `Drafts/` is in no library |
| `SPEC/` | — | the claims for a VeriLib certificate, with descriptions for users ([`SPEC/README.md`](SPEC/README.md)) |
| `proofs/` | `Proofs` | proofs; laws of the external models (`Proofs/External/`); internal spec files for intermediate public functions (called by another verified function), private, crate-internal and patch-only functions and the model laws (`Proofs/Internal/`, same format as `specs/Specs/`); definitions used only by them (`Proofs/Defs/`) |

`formal/specs/` holds only specifications of top-level public functions: `pub` in upstream rmcp
(human decision 2026-11-24) and called by no other verified function (human decision 2026-11-28).
Everything else, including the public functions that another verified function calls, is specified
in `proofs/Proofs/Internal/`.

`Rmcp` and `RmcpExternal` are declared in `lakefile.toml` but are not default targets
(`lake build Rmcp RmcpExternal` builds them); `lake build` builds `Defs`, `Proofs` and `Specs`.
The proof modules import `Rmcp.Funs` (and so `Rmcp.FunsExternal`), so `lake build` builds both
and the `axioms` check audits both through that import. Making them default targets is a change
of `lakefile.toml` by the lead; nothing blocks it.

## Not covered

- In `transport/` (decision TRD1, scope M: only the 33 targets TR01–TR14, TR19–TR26, TR30–TR38, TR43
  and TR44, with the helpers TR12a, TR12b, TR13a–TR13c that patch 23 creates): request `_meta`
  through `Extensions` (opaque; the protocol-header statements hold for every stored `_meta`, PHD2),
  of `tower.rs` the protocol header checks other than TR14 and PH01–PH11 (PHD1:
  `mcp_headers::validate_request_headers`, the tail of PH11), `warn_on_portless_allowed_origins`,
  the async `handle*` methods and the other setters (HVD1; the `Host` and `Origin` checks are
  HV01–HV11), further `mcp_headers` functions (of the request-header code only the x-mcp-header
  annotation checks and the request name and argument helpers PA01–PA10 are targets, PAD1; not
  `standard_request_headers`, `validate_request_headers`, `header_str` or their callers in
  `streamable_http_client.rs` and `tower.rs`), the client worker helpers, the SSE reconnect and
  replay logic, and the asynchronous request handling around the targets. Within the targets: the
  freshness and unpredictability of session ids (one opaque value in the model; that ids differ and
  their random bits vary is tested in Rust only), the panic of `Uuid::new_v4` when the random source
  fails, the bytes of response bodies and the URI parser (opaque, TRD2, TRD3; the authority parser
  `Authority::try_from` is exact since 2026-12-17, HVD3, HVD6).
- In `transport/auth/enterprise.rs` (decision EMD1 of 2026-12-21: only the four synchronous helper
  checks EM01–EM04 are targets; not their callers, among them the validation of the token
  responses): `EmaClientAuthentication::validate`, `IdJagResponse::validate`,
  `ResourceTokenResponse::validate`, `unix_time`, `Resource::deserialize_present`,
  `EmaSubjectToken::{secret, token_type}`, the builders and accessors, the `Debug` impls, the
  derived `Clone` impls (`EmaClientAuthentication`, `EmaAuthorizationServer`, `EmaAccessToken`,
  `EmaExchangeStage` with its `Copy`), the derived `Deserialize`, `PartialEq` and `Eq` impls, the
  `Display` and `std::error::Error` impls of `EmaError` (`thiserror`) and all asynchronous code (the
  token exchanges and their HTTP requests).
- In `handler/server/skill_catalog.rs` (decision SCD1 of 2026-12-23: only the eight synchronous
  helpers SC01–SC08 are targets; not their callers, among them the walk of the skill directory and
  the file reads): every method of `SkillCatalog` (`from_dir`, `reload`, `skills`, `list_skills`,
  `get_skill`, `resources`, `read_resource`, `read_resource_directory`, `current`),
  `Snapshot::{load, from_walk}`, `walk` and `visit`, `read_within_limit`, `read_regular_file`,
  `entry_changed`, `build_skill`, `parse_frontmatter` (the YAML front matter) and the file system
  itself; the derived impls of the file (`Debug` of `SkillCatalog`, `SkillCatalogError`, `Snapshot`,
  `CatalogFile`, `Kind`, `Entry` and `SkillRead`; `Default` of `Snapshot` and `FileCache`; `Clone`,
  `Copy` and `Eq` of `Kind`; `PartialEq` and `Eq` of `SkillRead`) and the `Display` and
  `std::error::Error` impls of `SkillCatalogError` (`thiserror`). The derived `PartialEq` of `Kind`
  is translated, as a callee of SC06, and is not a target.
- In `handler/server` and `service/server.rs` (decision HSD1, scope B: only HS01–HS15 are targets;
  for `Router`, decision RTD1 adds only the helpers RT01–RT03 of patch 24; for `ToolRouter`,
  decision TRRD1 adds its registration and visibility API, TRR01–TRR17 and TRR07a, since 2026-12-14;
  for `PromptRouter`, decision PRRD1 adds its registration API, PRR01–PRR12, since 2026-12-16):
  `Router` (its builders and `Service` methods; only the three expressions patch 24 moves into the
  helpers RT01–RT03 are stated, about the patched copy), of `PromptRouter` its call path
  (`get_prompt`), `IntoIterator`, `Clone` and `Debug` (of `PromptRoute`, `new`, `new_dyn`, `Debug`,
  `Clone`, and the `IntoPromptRoute` impls of `(P, H)` and of the `#[prompt]` adapter), of
  `ToolRouter` its call path and builders (`call`, `bind_peer_notifier`, `deferred_peer_notifier`,
  the `WithToolAttr` builders, `with_route`, `with_sync_tool`, `with_async_tool`, `IntoIterator`,
  `Clone` and `Debug`; of `ToolRoute`, `new`, `new_dyn`, `Debug`, `Clone`, and `IntoToolRoute`,
  `CallToolHandlerExt`), what a notifier callback does and a callback that panics or does not return
  (TRRD14), the request contexts (`RequestContext`, `ToolCallContext`, `PromptContext`), the
  thread-local schema caches of `handler/server/common.rs` (`schema_for_type` and the other
  `cached_schema` users), and the generic `IntoCallToolResult` impl for `T: IntoContents`.
- In HS04 `negotiate_protocol_version` (patch 22, decision HSD5a): a supported-version list long
  enough to overflow the stack in the recursion of hunk S3 (measured on aarch64-apple-darwin in a
  debug build: between 21,210 and 21,987 entries in a 2 MiB thread, between 87,284 and 88,062 in an
  8 MiB one; the translated target x86_64-unknown-linux-gnu has a smaller frame, 80 against 96 bytes
  in a reviewer's replica, and the callers' frames reduce the depth), where upstream uses constant
  stack: a stated exception, as the model has no stack; the statements take no length premise and
  hold for the model for every length (HSD5a, 2026-12-08, replacing the premise of HSD5).
- In the patch-22 models (HS01, HS02, HS04, HS05, HS15): the callsite metadata of the moved
  `tracing` events other than their target (module path, line, name, identity; HSD6), the side
  effects of the events (modelled as `ok ()`), and the text of the invalid-characters warning of
  `validate_tool_name` (one opaque text per name; Rust's text can vary between calls, HSD8). The
  panic of `RandomState::new` in `validate_tool_name` when the operating system's random source
  fails, as for `HashMap::new` (exception (N), accepted for HS01 and HS02 on 2026-12-08; through
  HS01 for TRR03, TRR04, TRR15, TRR16 and their companions on 2026-12-14, TRRD12). The earlier drops
  of hunks J1, S2 and V1 (memory freed sooner; not modelled).
- In the `ToolRouter` statements (patch 25, TRR01–TRR17, TRR07a; decisions TRRD11–TRRD15): the order
  of a `HashMap` or `HashSet` (results that depend on it are stated up to order; which of two routes
  of the other router with equal names survives a merge is not stated), the panic of
  `RandomState::new` in `HashMap::new` and `HashSet::new` (TRR01, TRR02) and, through HS01, in
  `validate_tool_name` (exception (N)), a caller `Drop` impl that panics when a route or a notifier
  callback is dropped (exception (P)), a caller `name.into()` with side effects (exception (I),
  TRR07, TRR10), a caller-installed `tracing` subscriber that panics or blocks on HS01's events
  (TRRD13), a stack overflow while dropping a replaced or removed route's `Tool` or cloning a listed
  one with deeply nested `serde_json` values (TRRD15; `docs/TRUSTED_BASE.md`, bullet "`ToolRouter`
  registration and visibility", item (6)), and what the notifier callback does. That a replaced
  route's stored key and an equal disabled name's stored text are kept rests on the std
  documentation and on reviewers' runs, not on a patch-02 test (PRRD13).
- In the `PromptRouter` statements (PRR01–PRR12; decisions PRRD8–PRRD10): the order of a `HashMap`
  (results that depend on it are stated up to order; the order of listed prompts with equal names,
  and which of two routes of the other router with equal names survives a merge, are not stated),
  the panic of `RandomState::new` in `HashMap::new` (PRR01, PRR02; exception (N)), a caller
  `into_prompt_route` with side effects (exception (I), PRR11), a caller `Drop` impl that panics
  when a replaced or removed route is dropped (exception (P); PRR03–PRR05, PRR08, PRR09, PRR11), and
  a stack overflow while dropping such a route's `Prompt` or cloning a listed one with deeply nested
  `serde_json` values (`docs/TRUSTED_BASE.md`, bullet "`PromptRouter` registration", item (3)). That
  a replaced route's stored key is kept rests on the std documentation and on reviewers' runs, not
  on a patch-02 test (PRRD10).
- In the `Host` and `Origin` statements (HV01–HV11; decisions HVD1, HVD2, HVD8): which `Origin`
  texts parse as a URI and the text of the request URI's authority (opaque), the bytes of the opaque
  body beyond the text it is built from, the `tracing` events, a caller conversion or iterator with
  side effects (exception (I); HV02, HV07, HV09) or a panicking `Drop` (exception (P); HV07, HV09),
  a caller iterator that fails, does not return or does not end, and the async `handle`: nothing
  says that every request is checked, or that DNS rebinding is prevented. HV07 and HV09 describe
  upstream's `collect` only under the Rust-level iterator condition of Z09.
- In the protocol-header statements (PH01–PH11, PHC1–PHC6; decisions PHD1, PHD2, PHD24): the stored
  `_meta` of a request (the opaque `ExtModel.extensionsRequestMeta`; the premises (K) and (V) are
  size bounds on it that every Rust map meets, PHD16), the bytes of the JSON-RPC error bodies (the
  opaque `ExtModel.jsonRpcErrorBody`), the tail of `validate_standard_headers` (the opaque
  `ExtModel.toolsCallName` and `ExtModel.standardHeadersOutcome`: which messages are `tools/call`
  and which headers pass `mcp_headers::validate_request_headers` are not stated; the failure
  companion of PH11 takes the tool-name case as a premise with a Rust witness only, PHD20), the
  `tracing` event of PH01, a caller conversion or schema closure with side effects or whose result
  depends on anything else (exception (I); PH05–PH07, PH11), a schema closure whose `Drop` panics
  (exception (P); PH11), a stack overflow in the serialization of a deeply nested message or in the
  checks of a deeply nested tool schema, and the async handlers: nothing says in which order or on
  which paths the checks run (O14, O17 rest on reading).
- In the enterprise-managed statements (EM01–EM04, EMC1–EMC6; decisions EMD7, EMD8, EMD13, EMD14):
  which strings the `url` parser accepts and to which components (the opaque `ExtModel.urlParse`,
  `urlHost`, `urlScheme`, `urlUsername`, `urlPassword` and `urlFragment`; the case hypotheses of
  EMC1 and EMC2 have Rust witnesses only), a panic inside the parser or its five component readers
  (exception "`url` parser"), the order of the elements of the set of EM03 and its hash builder, the
  panic of `RandomState::new` when the random source fails (exception (N)), and the callers of
  EM01–EM04, none of them translated (EMD1).
- In the skill-catalog statements (SC01–SC08, SCC1–SCC5; decision SCD11): which entry of `files`
  SC08 uses when two have equal keys, which no Rust map has (the model of `HashMap::get` takes the
  first, SCD11), allocation failure and the "capacity overflow" panic that the amortized growth of a
  `String` may reach before the final length does (exception allocation), and the callers of
  SC01–SC08, among them the walk of the skill directory and the file reads, none of them translated
  (SCD1).
- In the x-mcp-header statements (PA01–PA10, PAC1–PAC5; decisions PAD13, PAD14): the text of a float
  in PA09 (the opaque `ExtModel.f64JsonText`, float rule), the `Debug` escapes of a non-ASCII `type`
  text in the type message of PA01 (the opaque `ExtModel.nonAsciiDebugEscaped`), the `serde_json`
  features `preserve_order` (the order of PA01–PA04, O5) and `arbitrary_precision` (the number text
  of PA09, O9), a stack overflow in the recursions of hunks C, H, V and O and in upstream's own
  recursions (exception (W), PAD3, PAD4), allocation failure (exception allocation), the panic of
  `RandomState::new` when the random source fails (exception (N), PAD14), and the callers of
  PA01–PA10, among them `standard_request_headers` and `validate_request_headers` (PAD1); the size
  premises of the statements are Lean-only bounds that every Rust value meets, (C) among them
  (PAD13).
- The content of the `data` of the unsupported-protocol-version error (HS04, HS05): the opaque
  `ExtModel.unsupportedProtocolVersionData` (HSD3); in Rust it is the object `{"requested": ..,
  "supported": [..]}`, which echoes the client's requested version string.
- `model/extension.rs` (`Extensions`: `new`, `insert`, `get`, `get_mut`, `get_or_insert*`,
  `remove`, `clear`, `is_empty`, `len`, `extend` and the `AnyClone` helpers): a map of
  `Box<dyn AnyClone + Send + Sync>` trait objects keyed by `TypeId`, which Aeneas does not translate
  ("Dynamic trait types are not supported yet"); the type stays opaque (decisions MHD2, AND1).
- `Annotations::for_resource` (`model/annotated.rs` lines 36–46): it panics unless `priority` is in
  `0.0..=1.0` (NaN included in the panic), an `f32` comparison that the float rule keeps out of
  every statement (decision AND2); the serde, `schemars` and other derived impls of `Annotations`
  except `Default` (AN05); the `lastModified` text itself (the opaque `rfc3339`, of which no
  statement states a law, AND7; bug H66 rests on Rust evidence), any relation between two clock
  readings and the `Utc::now` panic before 1970 or outside chrono's range (inherited exception (K));
  drop glue of the replaced fields; allocation failure; the full list is in the module docstring of
  `specs/Specs/Model/Annotated.lean`, section "Not covered".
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
- In `model/tool.rs`: `Tool::{with_output_schema, with_input_schema}` (lines 240–253, feature
  `server`, generic over schemars' `JsonSchema`; `with_input_schema` panics on an invalid schema)
  and the derived `Default`, `Debug`, `Clone`, `PartialEq`, `Serialize`, `Deserialize` impls of
  `Tool` and `ToolAnnotations`; the full list is in the module docstring of the `tool.rs` spec
  file.
- In `model/resource.rs`: the derived `Debug`, `Clone`, `PartialEq`, `Serialize`, `Deserialize`
  impls of `Resource`, `ResourceTemplate` and `ResourceContents` (lines 8, 92, 167; among them the
  untagged deserialization of `ResourceContents`) and upstream's serde tests (`mod tests`, lines
  228–310); `Resource::is_directory` is defined in `skill.rs` and verified there (K01); the full
  list is in the module docstring of the `resource.rs` spec file.
- In `model/content.rs`: `ContentBlock::json` (lines 268–278, generic over `Serialize`, not a
  target), `JsonContent` (line 352) and the derived `Debug`, `Clone`, `PartialEq`, `Serialize`,
  `Deserialize` (and `JsonSchema`) impls of the content types, among them the tagged serde encoding
  of `ContentBlock`; that the accessors `as_text`, `as_image`, `as_resource`, `as_resource_link`,
  `as_audio` return a reference into `self` (pointer identity) is not stated; the full list is in
  the module docstring of the `content.rs` spec file.
- In `model/prompt.rs`: `PromptMessage::{new_image, new_audio}` (lines 142–188, feature `base64`,
  not targets; decision PD2), the derived `Default` (of `Prompt`, `PromptArgument`), `Debug`,
  `Clone`, `PartialEq`, `Serialize`, `Deserialize` (and, with feature `schemars`, `JsonSchema`)
  impls of `Prompt`, `PromptArgument` and `PromptMessage`, and upstream's serde tests (`mod tests`,
  lines 246–372); the full list is in the module docstring of the `prompt.rs` spec file.
- In `model/mrtr.rs`: `PartialEq for InputRequest` (lines 78–85), the custom `Deserialize for
  InputRequiredResult` (lines 251–290), the derived `Debug`, `Clone`, `Serialize`, `Deserialize`
  (and, with feature `schemars`, `JsonSchema`) impls (lines 62–64, 103, 144, 175, 225–227), the
  20 `From<X> for ServerResult` impls that `ts_union!` generates in `model.rs` (translated, not
  targets; decision VD2) and upstream's serde tests (`mod tests`, lines 320–558); the full list is
  in the module docstring of the `mrtr.rs` spec file.
- In `model/capabilities.rs`: the skills functions `ServerCapabilities::{skills, supports_skills,
  supports_directory_read}` (lines 258–271) and `ServerCapabilitiesBuilder::{enable_skills,
  enable_skills_with_directory_read}` (lines 459–466, with the private `enable_skills_with`), not
  targets (decision JD3); `enable_elicitation_schema_validation` (lines 555–570, feature
  `elicitation`, not translated); the derived `Debug`, `Clone`, `PartialEq`, `Serialize`,
  `Deserialize` (and, with feature `schemars`, `JsonSchema`) impls of the capability types and the
  derived impls of the builder types (the derived `Default` only inside the targets that call it),
  hence the serde encoding of the capabilities; and upstream's `mod test` (lines 572–778); the full
  list is in the module docstring of the `capabilities.rs` spec file.
- In the completion API of `model.rs`: `CompletionContext::argument_names` (lines 3532–3539, not
  translated: an Aeneas internal error on its closures, and the order of `HashMap` keys depends on
  `RandomState`; decision FD2), the `RequestParamsMeta` impl of `CompleteRequestParams` (lines
  3575–3582; decision FD3), the derived `Debug`, `Clone`, `PartialEq`, `Serialize`, `Deserialize`
  (and `JsonSchema`) impls of the completion types (so deserialization accepts more than 100 values
  without validation), the marker type `const_string!(CompleteRequestMethod =
  "completion/complete")` (line 3795, with the impls `const_string!` generates; its `ConstString`
  impl, `VALUE` and derived `Default` are translated since the cycle of the second half of
  `model.rs`, reached by MH32, and not covered, lead decision MHD6) and the type alias
  `CompleteRequest` (line 3584); the full list is in the module docstring of
  `specs/Specs/Model.lean`, section "Completion API (F01–F21)".
- In the subscription filter API of `model.rs`: the `RequestParamsMeta` impl of
  `SubscriptionsListenRequestParams` (lines 2459–2467), `SubscriptionsListenResultMeta`,
  `SubscriptionsListenResult` and `SubscriptionsAcknowledgedNotificationParams` with their impls
  (lines 2473–2632; decision ZD3; since decisions RPD1–RPD3 their constructors, accessors and
  setters are targets RP23–RP31 of the request/notification parameter builders, below), the derived
  `Default` (except as called by Z01, Z02), `Debug`, `Clone`, `PartialEq`, `Eq`, `Serialize`,
  `Deserialize` (and `JsonSchema`) impls of the three types, the `schemars` function
  `subscriptions_listen_request_meta_schema` (lines 2402–2424), the marker type
  `const_string!(SubscriptionsListenRequestMethod = "subscriptions/listen")` (line 2400) and the
  type alias `SubscriptionsListenRequest` (lines 2470–2471); Z09 for caller iterators outside the
  Rust-level condition of decisions ZD5, ZD5a, ZD5b and ZD5c (an infinite iterator, a `size_hint`
  with a side effect, a panic, divergence or a lower bound above the remaining items, or an impl,
  written outside the standard library, of an unstable std iterator-specialisation trait applying to
  the iterator or anything it is built from, decision ZD5c), where upstream's `collect` may differ
  from the patched loop; the full list is in the module docstring of `specs/Specs/Model.lean`,
  section "Subscription filter API (Z01–Z13)".
- In the initialization and discovery API of `model.rs`: the `RequestParamsMeta` impl of
  `InitializeRequestParams` (lines 1265–1272), `Display for ProtocolVersion` (lines 162–166), the
  derived, serde and `schemars` impls of the initialization types (decision ID4; so their wire
  forms), the constants `LATEST_WITH_INITIALIZE` and `STANDARD_HEADERS` (not translated), the
  `env!` expansion itself (the translated build's `"rmcp"` and `"3.10.0"`),
  the `serde_json` feature `preserve_order`, a stack overflow on a deeply nested `Value` under the
  server-info key, and the callers in `service/server.rs` and `service/client.rs` (described only in
  IR1, IR4, IR7 and IR10); the full list is in the module docstring of `specs/Specs/Model.lean`,
  section "Initialization and discovery API (I01–I35)".
- In the sampling API of `model.rs`: `SamplingContent::{into_vec, is_empty, len, first}` as
  sampling targets (they are M09–M12), the `RequestParamsMeta` impl of `CreateMessageRequestParams`
  (lines 3230–3237), the derived, serde and `schemars` impls (so the wire forms, including the wire
  name `model` of the field that hunk R1 renames `model_id` in Lean) and the `STOP_REASON_*`
  constants (lines 4509–4512) (decision OD4); the float values of the `f32` setters O29, O37–O39
  (`F32` abstract, decisions OD5, XD3); the `impl Iterator` return type of O05 (stated as the
  `vec::IntoIter` it is) and its capacity; drop glue of replaced fields and of the ids that `retain`
  removes; allocation failure, also of the extra vectors that hunks E1 and V1 allocate; and the SDK
  callers of the two `validate` functions (described only in OR12, bug H53); the full list is in the
  module docstring of `specs/Specs/Model.lean`, section "Sampling API (O01–O45)".
- In the tool-call API of `model.rs`: the custom `Deserialize for CallToolResult` (lines 4177–4225)
  with its helper `deserialize_present_value` (lines 4124–4129) (decision DD3; its wire rules are
  recorded in the section's "Not covered" and as DR9, without a statement), the `RequestParamsMeta`
  impl of `CallToolRequestParams` (lines 4463–4470), its derived `Default`, and the derived, serde
  and `schemars` impls (decision DD4); what the opaque decoders `serdeJsonFromValue` and
  `serdeJsonFromStr` return (the caller's `Deserialize` impl and `serde_json`'s parser); the text of
  a float (`f64JsonText`, at most 24 bytes, decision DD2a); the `serde_json` features
  `preserve_order` and `arbitrary_precision`; drop glue of replaced fields and of the unused
  `content` of `into_typed`; a stack overflow on a deeply nested `Value`; allocation failure; the
  full list is in the module docstring of `specs/Specs/Model.lean`, section "Tool-call API
  (D01–D11)".
- In the request/notification parameter builders of `model.rs`: the six `RequestParamsMeta` impls
  (of `PaginatedRequestParams`, `ReadResourceRequestParams`, `SubscribeRequestParams`,
  `UnsubscribeRequestParams`, `GetPromptRequestParams`, `SetLevelRequestParams`), the custom
  `Deserialize` (lines 2518–2530), the `Deref` and `DerefMut` (lines 2532–2544; see bug H61) and the
  `JsonSchema` impl (lines 2547–2568) of `SubscriptionsListenResultMeta`, `deserialize_ttl_ms`
  (lines 1865–1871) and `deserialize_cache_scope` (lines 1880–1892), the derived `Default` of
  `PaginatedRequestParams` and `GetPromptRequestParams`, the other derived, serde and `schemars`
  impls (decisions RPD2, RPD3; so the wire forms); `ListToolsResult` and `ListSkillsResult`, the
  other two `paginated_result!` expansions (not targets of this cycle, RPD3; they are MH10–MH13 and
  MH23–MH26 of the second half of `model.rs`, below); the values of the `F64` fields of
  `ProgressNotificationParam` (decision XD3); what the opaque `decodeImplementationOwned`,
  `encodeImplementation` and `f64IntegralToI64` return; a stack overflow on a deeply nested `Value`;
  drop glue of replaced fields; allocation failure; the full list is in the module docstring of
  `specs/Specs/Model.lean`, section "Request/notification parameter builders (RP01–RP43)".
- In the second half of `model.rs`: the `Deref`/`DerefMut` of `TaskStatusNotificationParams` (lines
  4728–4740; they translate unmodified (measured) but are not in the committed translation; not
  targets, decision MHD3), the six `RequestParamsMeta` impls (of `ElicitRequestParams`,
  `GetTaskParams`, `UpdateTaskParams`, `CancelTaskParams`, `GetSkillRequestParams`,
  `ReadResourceDirectoryRequestParams`), the `ts_union!` `From` impls (lines 4884–4899) and the
  serde, `schemars` and derived impls (decision MHD4; so the wire forms, among them the untagged
  `Deserialize` of `ClientRequest`, `ClientNotification`, `ServerNotification` and `ServerResult`
  and the `try_from` path of `ElicitRequestParams`), the 13 `const_string!` marker types in range
  with their impls, the `ConstString::as_str` default and the `VALUE` constants that MH32 reaches
  (decision MHD6); for MH32, which `&str` is returned (only its bytes are stated); the call sites of
  MH36 and MH37 in the server handler; drop glue of replaced fields, of the unused argument of
  `Option::get_or_insert` and of `Extensions` (stated exceptions); allocation failure; the full list
  is in the module docstring of `specs/Specs/Model.lean`, section "Second half of `model.rs`
  (MH01–MH39)".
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

- **x-mcp-header annotation checks and request helpers of `transport/common/mcp_headers.rs`
  (PA01–PA10)**: translated on 2026-12-25 under human decisions PAD1–PAD3 of 2026-12-25 (PAD1 the
  scope PA01 `validate_param_header_annotations`, PA02 `property_annotations`, PA03
  `collect_property_annotations`, PA04 `param_header_annotations`, PA05 `has_off_chain_annotation`,
  PA06 `schema_map_has_off_chain_annotation`, PA07 `subschema_has_off_chain_annotation`, PA08
  `extract_name`, PA09 `primitive_to_string`, PA10 `value_at`; PAD2 translation patch 30, hunks N,
  G, P, C, H, V, A and O with nine new functions in the module `prim` of patch 07, the models and
  the `pa_*` tests; PAD3 the ten `partial_fixpoint` definitions of the recursions, the changes of
  the linkage check (the `mutual`/`end` frame, the `GROW_MAX` caps 11 and 13, three new controls)
  and the stated stack-depth exception of the patched copy); after translation review round 1,
  PAD4–PAD7 of 2026-12-25 (PAD4 no premise on the number of entries, annotations, path keys or
  scanned items in the statements, as HSD5a, with the exception of premise (C), PAD13; PAD5 a model
  law tying `prim::all_tchar` to G02; PAD6 the `mutual`/`end` frame in `Funs.lean` only, a fourth
  control, 111 in all; PAD7 the forms of hunks C, P and A); after translation review round 3, PAD8
  and PAD9 of 2026-12-27 (PAD8 further boundary tests; PAD9 the wording of PAD7); after the first
  follow-up review, PAD10 of 2026-12-27 (a case vector each for PA08 and PA09, a second follow-up
  review); after the second, PAD11 of 2026-12-28 (four more case vectors, two of them the vectors of
  fix rounds 1 and 2 that fix round 3 had replaced); signed off as a translation at `b169ea5` (PAD12
  of 2026-12-28). All ten are `patch-30`, none `ORIGINAL`. New trust (PAD2 with the law of PAD5,
  PAD12): exact models of four `Value` accessors, `Map::{contains_key, iter, values}`, the types
  `map::Iter` and `map::Values` and their `next`, the nine `prim` functions and the helper
  `ExtModel.optionStrDebug?`, no `opaque` constant, no axiom; backed by the `pa_*` tests of patch 02
  ([`trusted/evidence/README.md`](trusted/evidence/README.md), "`mcp_headers.rs` x-mcp-header
  annotation checks"). The 15 statements, PA01–PA10 with the companions PAC1–PAC5 (PAD13 premise
  (C), the Lean-only bound of the Aeneas `Vec::push`; PAD14 exception (N); PAD15 the drafter's
  defaults; PAD16 and PAD17 the companion PAC5 and its exact pairs), were signed off on 2026-12-28
  after five spec review rounds and one follow-up review (PAD18) and proved and restated on
  2026-12-28, all internal, PA01–PA10 and PAC1–PAC4 about the copy with patch 30 and PAC5 about the
  definitions alone; their stated exceptions are (W) stack depth, allocation and (N). The
  observations were classified by the spec owner (PAD19): O1–O9, O12 and O15 recorded behaviours
  ([`docs/FINDINGS.md`](docs/FINDINGS.md)), O10, O11, O13 and O14 neutral facts outside the covered
  targets; no bug; O4 gained one neutral sentence (PAD20). Open: the eleven draft issues in
  `trusted/issues/aeneas-param-headers.md` are not filed; four private helpers of
  `proofs/Proofs/Transport/McpHeaders/ParamHeaders.lean` (`toStr_val_eq`, `utf8Bytes_inj`,
  `textOf_utf8Bytes`, `asciiToLower_eq_asciiLowercase`) restate lemmas of the enterprise-managed,
  metadata-resolver and skill-catalog proofs and are to be replaced by them in a later clean-up
  (lead's decision of 2026-12-28); the workflows "Lean build", "Aeneas translation" (with the
  linkage check and its changes, PAD3, PAD6) and "Patched tests" passed on BAIF `main` at the merge
  of BAIF PR #63 (`420b895`, 2026-12-29).
- **Synchronous helpers of `handler/server/skill_catalog.rs` (SC01–SC08)**: translated on 2026-12-24
  under human decisions SCD1–SCD4 of 2026-12-23 (scope SC01 `parent`, SC02 `file_name`, SC03
  `uri_of`, SC04 `is_textual`, SC05 `mime_type_of`, SC06 `is_manifest`, SC07 `check_walked`, SC08
  `directory_child`; the feature `skills-fs` in the translated configuration (16 crates added to the
  build, none translated); the `jq` depth workaround of `scripts/aeneas-translate.sh`; translation
  patch 29, hunks P1, U1, T1, M1, I1, C1, D1 and the new opaque module `prim`; the trust base);
  after translation review round 1, SCD5–SCD7 of 2026-12-24 (SCD5 hunk D1 as the closure
  `map(|m| m.into())`, with no `prim` function; SCD6 the form of hunk U1 and the nine `prim`
  functions confirmed; SCD7 the public wording of the observations O9 and O15); after translation
  review round 2, SCD8 of 2026-12-24 (the root clause of O15); signed off as a translation at
  `9541557` (SCD9). All eight are `patch-29`, none `ORIGINAL`. New trust (SCD4 as amended by SCD5
  and SCD6, SCD9): nine exact models of the `prim` functions, no `opaque` constant, no axiom; backed
  by the 9 `sc_*` tests of patch 02 ([`trusted/evidence/README.md`](trusted/evidence/README.md),
  "Skill-catalog helpers"). The 13 statements, SC01–SC08 with the companions SCC1–SCC5
  (SCD10–SCD13), were signed off on 2026-12-25 after four spec review rounds (SCD14) and proved and
  restated on 2026-12-25, all internal, all about the copy with patch 29; their only stated
  exception is allocation. The observations were classified by the spec owner (SCD15): O1–O3, O5–O9
  and O11 recorded behaviours ([`docs/FINDINGS.md`](docs/FINDINGS.md)), O4, O10 and O12–O15 neutral
  facts outside the covered targets; no bug. Open: the four draft issues in
  `trusted/issues/aeneas-skill-catalog.md` are not filed; the workflows "Lean build", "Aeneas
  translation" (with the linkage check) and "Patched tests" passed on BAIF `main` at the merge of
  BAIF PR #62 (`f11f4c8`, 2026-12-25).
- **Four synchronous helper checks of `transport/auth/enterprise.rs` (EM01–EM04)**: translated on
  2026-12-21 under human decisions EMD1–EMD4 (scope EM01 `validate_endpoint`, EM02 `is_scope_token`,
  EM03 `parse_scope`, EM04 `Resource::is_exact`; the feature `auth-enterprise-managed` in the
  translated configuration; translation patch 28, hunks E1 and S1 and the new opaque module `prim`;
  the trust base) and EMD5 of 2026-12-22 (the scheme test of E1 written `!url.scheme().eq("https")`,
  with no `allow` attribute); after translation review round 1, EMD6–EMD9 of 2026-12-22 (the
  agreement of the restated scope-token predicate `ExtModel.isScopeToken` with the translated
  `is_scope_token` proved as a model law; the review rules of the seven opaque `url` values and of
  the set of scopes; the observations); after the follow-up review of the round-2 fixes, EMD10 and
  EMD11 of 2026-12-22 (the 7 `em_*` tests in the test-only patch 02; O5 unchanged); signed off as a
  translation at `6bc3e13` (EMD12). EM02 and EM04 are `ORIGINAL` (certified by
  `scripts/check-original-linkage.sh`, locally and on GitHub CI); EM01 and EM03 `patch-28`. New
  trust (EMD4, EMD12): the `opaque` constants `urlUsername` and `urlPassword` (62 in all), the exact
  models of `PartialEq<[U; N]>` for `&[T]`, `Vec::as_slice`, `HashSet::len` and the three `prim`
  functions; backed by the 7 `em_*` tests of patch 02 (EMD10;
  [`trusted/evidence/README.md`](trusted/evidence/README.md), "Enterprise-managed checks"). The 10
  statements, EM01–EM04 with the companions EMC1–EMC6 (EMD13–EMD15), were signed off on 2026-12-23
  after five spec review rounds and a follow-up review (EMD16) and proved and restated on
  2026-12-23, all internal, EM01 and EM03 about the copy with patch 28; they take the stated
  exceptions (N) for EM03 and "`url` parser" for EM01 (EMD14). The observations were classified by
  the spec owner (EMD17): O1–O5, O8–O15 and O25 recorded behaviours
  ([`docs/FINDINGS.md`](docs/FINDINGS.md)), O6, O7 and O16–O24 neutral facts outside the covered
  targets; no bug. Open: the three draft issues in `trusted/issues/aeneas-enterprise.md` are not
  filed; the workflows "Lean build", "Aeneas translation" (with the linkage check) and "Patched
  tests" passed on BAIF `main` at the merge of BAIF PR #61 (`a0e03db`, 2026-12-23).
- **Protocol-header checks of `transport/streamable_http_server/tower.rs` (PH01–PH11)**: translated
  on 2026-12-19 under decisions PHD1–PHD4 (scope, trust base, the PH hunks J, T, W, F, M, H, K, A,
  N, L1, L2 of patch 27, pins and tests; all `patch-27`, PH11 in part), PHD5 (hunk G), PHD7 (more
  tests, `take(2)` in A), PHD8 (the review rule "Protocol-header values"), PHD9 (the two
  statement-level `allow` attributes), PHD10 (the test cases and mutants of translation review round
  3) and PHD12 (those of the follow-up review, its text fixes and observation O19), and signed off
  as a translation at `9d6e280` (PHD15). New trust (PHD2, PHD15): the `opaque` constants
  `extensionsRequestMeta`, `jsonRpcErrorBody`, `toolsCallName` and `standardHeadersOutcome` (60 in
  all), the stated exceptions of the unmodelled `tracing` event of PH01, the stack overflow of the
  tail of PH11 (the serialization of a deeply nested message, the drop of its value, the schema
  check) and the unreachable overflow panic of `join`, the review rule "Protocol-header values" with
  its clauses for the size bounds (K) and (V) (PHD16, PHD21) and for the tool-name case premise of a
  failure companion (PHD20, PHD26), the new pinned `initialize` line (PHD4) and the 7 `ph_*` tests
  of patch 02 (three test vectors replaced or removed, PHD29;
  [`trusted/evidence/README.md`](trusted/evidence/README.md), "Protocol-header check externals").
  The 63 HV docstring citations of patched `tower.rs` lines that the PH hunks moved are updated
  (PHD6; comments only, checked mechanically): +110 for lines 586–645 and +147 for lines 1319–1642
  (PHD9: the two `allow` attributes add five lines to the +142 that PHD6 names). The 22 statements,
  PH01–PH11 with the companions PHC1–PHC6 (PHD17, PHD18), were signed off on 2026-12-20 after spec
  reviews 1–3 and a follow-up review (PHD24) and proved and restated on 2026-12-20, all internal,
  about the copy with patch 27. The observations were classified by the spec owner (PHD13, PHD28):
  bugs H97 (O1), H98 (O9 with O10) and H99 (O12), of low severity, the rest recorded behaviours
  ([`docs/FINDINGS.md`](docs/FINDINGS.md)); O20–O22 are recorded from reading (PHD23, PHD25, PHD27).
  Open: the eight new draft issues in `trusted/issues/aeneas-http-checks.md` (5–12) are not filed;
  the two forms of hunk K without a standalone reproducer are re-checked at the next upgrade (PHD7);
  the workflows "Lean build", "Aeneas translation" (with the linkage check) and "Patched tests"
  passed on BAIF `main` at the merge of BAIF PR #60 (`9dd877f`, 2026-12-21).
- **HTTP `Host` and `Origin` checks of `transport/streamable_http_server/tower.rs` (HV01–HV11)**:
  translated on 2026-12-17 (patch 27, hunks D, B1, B2, H1, V1, V2, S1, S2; all `patch-27`) and
  signed off as a translation (HVD6); the 25 statements and the 2 laws of the `Authority` model
  signed off and proved on 2026-12-18 (HVD8), about the copy with patch 27. New trust (decisions
  HVD2, HVD6): the abstract types `CancellationToken` and `prim::SharedSessionStore` and the
  `opaque` `newCancellationToken`, the stated exception `MaxSizeReached` of `Builder::header`, the
  unmodelled `tracing` events, the pin `tokio-util` 0.7.20 and the 13 `hv_*` tests of patch 02. In
  the same cycle the `Authority` model of `http` became exact (HVD3, HVD6): four `opaque` constants
  fewer, 56 in all (60 with the four of the PH hunks, PHD2). Not covered (HVD1): the protocol header
  checks (specified and proved since as PH01–PH11, item above), the async `handle*` methods and the
  405 response built inline in `handle`. The observations were classified by the spec owner (HVD7):
  bugs H91–H96, the rest recorded behaviours ([`docs/FINDINGS.md`](docs/FINDINGS.md)). Open: the
  draft issues in `trusted/issues/aeneas-http-checks.md` are not filed. The workflows "Lean build",
  "Aeneas translation" (with the linkage check) and "Patched tests" passed on BAIF `main` at the
  merge of BAIF PR #59 (`bb4681b`, 2026-12-18). The spec owner confirmed TR22–TR26 over the exact
  `Authority` model, with their reworded texts, and approved the review rules of `TRUSTED_BASE.md`
  for `transport/` values and for `newCancellationToken` (HVD5).
- **`PromptRouter` registration API of `handler/server/router/prompt.rs` (PRR01–PRR12)**: translated
  on 2026-12-15 (patch 26, hunks A, L: PRR03, PRR04, PRR07–PRR11 `patch-26`; PRR01, PRR02, PRR05,
  PRR06, PRR12 `ORIGINAL`; the Charon `opaque` entry `PromptRoute` (`SDK_OPAQUE`, the third
  `SDK_EXTERNAL` block of the linkage check); the models `From<String> for Cow<str>`,
  `prim::prompt_attr`, `prim::all_prompts`; two new `opaque` constants, `PromptRouteCarrier` and
  `promptAttr`, 57 in all then; decisions PRRD1–PRRD3; patch 26, the 19 patch-02 `prr_*` tests and
  the trust base signed off 2026-12-16, PRRD4–PRRD6, after three translation review rounds and one
  follow-up review), specified (15 statements, 12 top-level and 3 internal, signed off 2026-12-16,
  decision PRRD8, after two specification rounds, a verify step and one follow-up review; decisions
  PRRD9–PRRD11) and proved and restated on 2026-12-16, after one proof review round. Classified by
  the spec owner after the proofs (PRRD12): the translation-stage observations O2 and O3 are bug
  H89, O1 and O11 bug H90, O4–O10 recorded behaviours ([`docs/FINDINGS.md`](docs/FINDINGS.md)).
  Still open: no patch-02 test pins that a replaced route's stored key is kept (a known gap, PRRD10;
  the same for `ToolRouter`, PRRD13); the Aeneas issues drafted in
  `trusted/issues/aeneas-prompt-router.md` are not filed. The workflows "Lean build", "Aeneas
  translation" (with the linkage check) and "Patched tests" passed on BAIF `main` at the merge of
  BAIF PR #57 (`56aa015`, 2026-12-16).
- **`ToolRouter` registration and visibility of `handler/server/router/tool.rs` (TRR01–TRR17,
  TRR07a)**: translated (patch 25, hunks N1, N2, A, L, M; the Charon `opaque` entry `ToolRoute`; the
  models of TRRD2–TRRD6, among them the ghost notifier counter and `slice::sort_by` as a stable
  insertion sort; two new `opaque` constants, `ToolRouteCarrier` and `toolAttr`, 55 in all;
  decisions TRRD1–TRRD8; patch 25 and the 21 patch-02 `trr_*` tests signed off 2026-12-14, TRRD9,
  after three translation review rounds and one follow-up review), specified (21 statements, 16
  top-level and 5 internal, signed off 2026-12-14, decision TRRD16, after five specification rounds
  and one follow-up review; decisions TRRD10–TRRD15) and proved and restated on 2026-12-14, after
  three proof review rounds; HS01 `validate_and_warn_tool_name` moved, statement and docstring
  unchanged, to `proofs/Proofs/Internal/` (intermediate: TRR03 calls it; TRRD11 (1)). Classified by
  the spec owner (TRRD10, TRRD17): the translation-stage observations O1 and O5 are bugs H87 and
  H88, O2–O4 recorded behaviours; the spec-stage findings TRRSR-1 a recorded behaviour and TRRSR-2
  part of H87 ([`docs/FINDINGS.md`](docs/FINDINGS.md)); H70 and H85 now have statements (TRR03,
  TRR04; TRR03–TRR05, TRR15, TRR16). The root `README.md` names the area in "What is verified"
  (TRRD17). Still open: no patch-02 test pins the kept stored key and disabled name (a known gap,
  PRRD13); the Aeneas issues drafted in `trusted/issues/aeneas-tool-router.md` are not filed. The
  workflows "Lean build", "Aeneas translation" (with the linkage check) and "Patched tests" passed
  on BAIF `main` at the merge of BAIF PR #55 (`2acda29`, 2026-12-15).
- **`Router` helpers of `handler/server/router.rs` (RT01–RT03)**: translated (patch 24, hunks L1, L2
  and G1, three private patch-only helpers; no new model, `opaque` or `exclude`; decisions RTD1,
  RTD2; patch 24 and the four patch-02 `rt_*` tests signed off 2026-12-13, RTD4), specified (3
  statements, all internal, signed off 2026-12-13, decision RTD8) and proved; MH10, RP32 and the
  composition MH37 ∘ MH10 moved to `proofs/Proofs/Internal/Model.lean`, statements unchanged (RTD7).
  Classified by the spec owner (RTD11): RTD3 items 1 and 5–8 with the `resultType` half of RTSR-1
  (the candidate finding RPS8) are bug H83, RTD3 item 9 is H84 and RTD3 item 3 is H85
  ([`docs/FINDINGS.md`](docs/FINDINGS.md)); the cache-hint half of RTSR-1 stays part of H58, whose
  entry now lists `Theorems.router.list_tools_result` and `Theorems.router.list_prompts_result`;
  RTSR-2, RTSR-3 (RTD3 item 2) and RTD3 item 4 are recorded behaviours, not bugs; the item texts
  stay in [`trusted/evidence/README.md`](trusted/evidence/README.md), section of patch 24,
  "Observations for the owner (RTD3)". Deferred: the patch-02 contrast test
  `rt_handler_without_router_strips_for_legacy_peer` also checks the cache-hint fill for 2026-07-28
  and the handler's `_meta` rejections, so its name is narrower than its checks; proposing a rename
  is the lead's call, but the regeneration of the signed-off patch 02 (RTD4) that a rename needs is
  the owner's decision (as for AU9, [`docs/DECISIONS.md`](docs/DECISIONS.md)) and goes through the
  patch review ([`trusted/patches/README.md`](trusted/patches/README.md)). The workflows "Lean
  build", "Aeneas translation" (with the linkage check) and "Patched tests" passed on BAIF `main` at
  the merge of BAIF PR #52 (`3b2bddd`, 2026-12-13).
- **Targeted `transport/` (TR01–TR44)**: translated (18 `ORIGINAL`, 15 through translation patch 23
  with the patch-created helpers TR12a, TR12b, TR13a–TR13c; 12 new `opaque` declarations, 53 in all;
  dependency pins http 1.6.0, bytes 1.12.2, http-body 1.1.0, http-body-util 0.1.5, uuid 1.26.1;
  decisions TRD1–TRD11 and the review rules of 2026-12-09/10; patch 23 signed off by the spec owner
  on 2026-12-10, TRD10), specified (48 statements, 19 top-level and 29 internal, signed off
  2026-12-10, decision TRD16, after four specification rounds and a text-only follow-up review;
  decisions TRD12–TRD18, TRD21) and proved (TRD19, TRD23); bugs H77–H81 and recorded behaviours
  (TRD20), which classify the behaviours the reviewers had recorded for the owner, and H82 and the
  trailing-dot recorded behaviour (TRD22), which classify the two further observations of the
  translation review (H82 widened to every allowlist entry whose port is not a `u16`, `Host` and
  `Origin`, after proof review round 2, TRD25). Still open: the Aeneas issues transport-1,
  transport-2 and transport-3 (`trusted/issues/aeneas-transport.md`) are not filed; a patch-02 test
  `tr_exponential_backoff_resets_after_two_pow_32` (H81) is proposed for a later regeneration of
  patch 02 (a trust change, not chosen for the regeneration of 2026-12-12, AU9); the wording
  "visible ASCII" for the accepted header-value bytes (which also admit space and tab; TRS4F-5) was
  corrected in patch 02 and `trusted/evidence/README.md` by that regeneration; its translation, the
  Lean build and guards of its 48 statements, its 51 `tr_*` patched-copy library tests and its
  linkage ran on GitHub CI on BAIF `main` at the merge of BAIF PR #48 (`ea6468a`, 2026-12-11), with
  Aeneas `nightly-2026.11.28-b434e6e` (see "CI on GitHub"); `test_custom_headers` on the patched
  copy is a local check only (CI runs the integration tests on the unpatched source).
- **Tracing-capture tests of patch 02** (`hs_negotiate_tracing_events`,
  `hs_validate_and_warn_tool_name`): flaked once in about 50 full-suite runs (the callsite interest
  cache is shared across test threads). Mutation runs re-run a mutant whose only failures are these
  tests; a test-only fix (`tracing::callsite::rebuild_interest_cache()` after installing the
  capture subscriber) is deferred to the next round that touches `handler/server`.
- **`handler/server` tool names, version negotiation and result conversions (HS01–HS15)**:
  translated (patch 22 for HS01, HS02, HS04 with its helpers HS04a–HS04d, HS05 and HS15; HS03 and
  HS06–HS14 `ORIGINAL`, 10 in all; the first `partial_fixpoint` in the translation; the opaque
  `toolNameInvalidCharsMessage` and `unsupportedProtocolVersionData`, 41 `opaque` constants;
  decisions HSD1–HSD8, HSD5a; patch 22 signed off by the human 2026-12-08), specified (32
  statements, 13 top-level and 19 internal at sign-off, signed off 2026-12-08, decision HSS1; now 12
  and 20: HS01 moved to `Internal/` in the `ToolRouter` cycle, TRRD11; the 14 statements of earlier
  areas that the new targets call moved to `Internal/`, HSS2) and proved; bugs H67–H76 (HSS5), and
  H50 is now stated by HS04. Still open: the Aeneas issues drafted in
  `trusted/issues/aeneas-handler.md` are not filed. Its translation, the Lean build and guards of
  its 32 statements, its patched-copy tests (the 15 `hs_*`) and its linkage ran on GitHub CI on BAIF
  `main` at the merge of BAIF PR #46 (`e9415e5`, 2026-12-08; see "CI on GitHub").
- **`Annotations` builders of `model/annotated.rs` (AN01–AN05)**: translated (no patch; all five
  `ORIGINAL`; the chrono types as structures, the opaque `nowSubmilliNanos` and `rfc3339`, 39
  `opaque` constants; decisions AND1–AND7c), specified (12 restated statements and 10 unrestated
  chrono model lemmas, signed off 2026-12-06, decision ANS1) and proved; bugs H65, H66 and recorded
  behaviours (ANS2). Still open: patch-02 vectors for the Rust-only facts of H65, ANR2, ANR3, H66
  and the `:60` text of ANR4 (decision ANS3; patch 02 builds with serde_json's `arbitrary_precision`
  on through rmcp's dev-dependencies, so vectors there could pin only facts that do not depend on
  that feature: `f32::MAX` written `3.4028235e+38` and read back, `1e39` read as `inf`, NaN and
  `±inf` written `null` and read as `None`, the `MIN_UTC`/`MAX_UTC` texts, and, added by the owner
  on 2026-12-06, `with_audience(vec![])` serialized as `"audience": []`, unlike an absent audience
  (ANR3), and the second `60` written for chrono's leap-second representation at an instant that is
  not a leap second, e.g. `2025-01-12T15:00:60.500+00:00` (ANR4)); `model/extension.rs` and
  `Annotations::for_resource` stay not covered (AND1, AND2). Its translation, the Lean build and
  guards of its 12 statements, its patched-copy tests (the 6 `an_*`) and its linkage (5 `ORIGINAL`)
  ran on GitHub CI on BAIF `main` at the merge of BAIF PR #44 (`12d9dc2`, 2026-12-06; see "CI on
  GitHub").
- **chrono deprecated upstream (RUSTSEC-2026-0543)** (informational: unmaintained, reports no
  vulnerability, no patched version): the models of `Utc::now`/`to_rfc3339` follow rmcp's
  dependency; a move of rmcp away from chrono would need new models (owner's scope decision).
  Recorded with the pin bump to chrono 0.4.46 (decision CP1c).
- **`_meta` helpers of `meta.rs` (Y01–Y27)**: translated (patch 09; Y01, Y09, Y24 `ORIGINAL`, the
  other 24 `patch-09`), specified (44 statements, signed off 2026-11-29, decision YS1) and proved;
  S1–S5 are recorded behaviours (YS2). Still open: the draft upstream Aeneas issues in
  `trusted/issues/aeneas-meta.md`, not filed.
- **Task model of `task.rs` (Q01–Q16)**: translated (patch 10; Q09 `patch-10`, the other 15
  `ORIGINAL`), specified (28 statements, signed off 2026-11-29, decision QS1) and proved; bugs H24,
  H25 and recorded behaviours (QS2). Still open: the draft upstream Aeneas issues in
  `trusted/issues/aeneas-task.md`, not filed.
- **Tool model of `tool.rs` (L01–L18)**: translated (patch 11; L18 `patch-11`, the other 17
  `ORIGINAL`), specified (34 statements, signed off 2026-11-30, decision LS1) and proved; bug H26
  and recorded behaviours (LS2). Still open: the draft upstream Aeneas issue in
  `trusted/issues/aeneas-tool.md`, not filed.
- **Resource model of `resource.rs` (U01–U19)**: translated (no patch; 19 `ORIGINAL`; model UD1),
  specified (36 statements, signed off 2026-11-30, decision US1) and proved; bugs H27–H31 (US2).
  No Aeneas issue is drafted, as no patch was needed.
- **Content model of `content.rs` (B01–B30)**: translated (patch 12; B21 `patch-12`, the other 29
  `ORIGINAL`; the `IMPL_MULTI` start point of B30 and the `String::new` model, BD1–BD2), specified
  (49 statements, signed off 2026-11-30, decision BS1) and proved; bugs H32–H37 (BS2). Still open:
  the draft upstream Aeneas/Charon issues in `trusted/issues/aeneas-content.md`, not filed.
- **Prompt model of `prompt.rs` (P01–P14)**: translated (patch 13; P01, P02 `patch-13`, the other
  12 `ORIGINAL`; `PromptMessage::{new_image, new_audio}` not targets, PD1–PD2), specified (28
  statements, signed off 2026-11-30, decision PS1) and proved; bugs H38, H39 and recorded
  behaviours (PS2). Still open: the draft upstream Aeneas issue in
  `trusted/issues/aeneas-prompt.md`, not filed.
- **MRTR model of `mrtr.rs` (V01–V14)**: translated (no patch; all 14 `ORIGINAL`; the ten `From`
  impls V01–V10 through four typed `IMPL_MULTI` entries, VD1–VD2), specified (24 statements,
  signed off 2026-12-01, decision VS1) and proved; bugs H40–H42 and recorded behaviours (VS2). No
  Aeneas issue is drafted, as no patch was needed.
- **Capability builders of `capabilities.rs` (J01–J47)**: translated (patch 14; J30, J44
  `enable_tasks` `patch-14`, the other 45 `ORIGINAL`; six exact models, the skills functions not
  targets, the widened `str` instances accepted, JD1–JD5), specified (59 statements, signed off
  2026-12-01, decision JS1) and proved; bugs H43–H45 and recorded behaviours (JS2). Still open: the
  draft upstream Aeneas issues in `trusted/issues/aeneas-capabilities.md`, not filed.
- **Completion API of `model.rs` (F01–F21)**: translated (patch 15; F07–F09, F12 `patch-15`, the
  other 17 `ORIGINAL`; the `format!` of the error message in the opaque `prim` module with an exact
  model, `argument_names` and the `RequestParamsMeta` impl not targets, FD1–FD3), specified (48
  statements, signed off 2026-12-01, decision FS1) and proved; bugs H46, H47 and recorded behaviours
  (FS2). Still open: the draft upstream Aeneas issues in `trusted/issues/aeneas-completion.md`, not
  filed.
- **Subscription filter API of `model.rs` (Z01–Z13)**: translated (patch 16, hunks S1–S3; Z03, Z04,
  Z09 `patch-16`, the other 10 `ORIGINAL`, the private patch-only helper Z03a `accepted_uris`; five
  exact `Option` models; Z09 a target under caller-code premises with the Rust-level condition of
  ZD5–ZD5c; ZD1–ZD5c), specified (27 statements, signed off 2026-12-02, decision ZS1) and
  proved; recorded behaviours ZR1–ZR11 (ZS2), no bug. Still open: the draft upstream Aeneas issues
  in `trusted/issues/aeneas-subscriptions.md`, not filed.
- **Initialization and discovery API of `model.rs` (I01–I35)**: translated (patch 17, hunks K1, D1
  and D2; I04, I16–I19, I22 `patch-17`, the other 29 `ORIGINAL`, the patch-only helpers I04a, I04b
  and the private I16a, I17a; the serde wrappers in the module `prim` of patch 15 with the new
  opaque decoder `decodeImplementationOwned` and the reused `encodeImplementation`; the linkage rule
  for committed-only SDK forwarding instances; ID1–ID4), specified (67 statements, signed off
  2026-12-02, decision IS1) and proved; bugs H48–H50 and recorded behaviours (IS2); the composition
  I16 ∘ I18 moved to the internal file (decision MHD9a). Still open: the draft upstream Aeneas
  issues in `trusted/issues/aeneas-initialization.md`, not filed.
- **Sampling API of `model.rs` (O01–O45)**: translated (patch 18, hunks E1, V1, V2, R1–R3; O05,
  O34, O42–O45 `patch-18`, the other 39 `ORIGINAL`, the private O34a and the patch-only helpers
  O34b–O34f; the two `format!` texts in the module `prim` of patch 15; the patched copy
  nightly-only; models of `Vec::retain` and the two texts with the new opaque predicate
  `nonAsciiDebugEscaped`; the linkage environment of `scripts/linkage/make_env.py`; OD1–OD8),
  specified (100 statements, signed off 2026-12-03, decision OS1) and proved; bugs H51–H53 and
  recorded behaviours (OS2). Still open: the draft upstream Aeneas issues in
  `trusted/issues/aeneas-sampling.md`, not filed.
- **Tool-call API of `model.rs` (D01–D11)**: translated (patch 19, hunks H1 and T1; D04, D05, D07
  `patch-19`, the other 8 `ORIGINAL`; the wrappers `value_to_string` and `null_value` in the module
  `prim` of patch 15; the exact compact JSON text model with the new opaque `f64JsonText`, bounded
  by 24 bytes and backed by the pinned `zmij 1.0.23`, and the new opaque decoders
  `serdeJsonFromValue`, `serdeJsonFromStr`; DD1–DD6), specified (26 statements, signed off
  2026-12-04, decision DS1) and proved; bugs H54–H57 and recorded behaviours (DS2). Still open: the
  draft upstream Aeneas issues in `trusted/issues/aeneas-toolcall.md`, not filed.
- **Request/notification parameter builders of `model.rs` (RP01–RP43)**: translated (patch 20, hunks
  S1 and S2; RP23–RP25, RP29 `patch-20`, RP26, RP27 `patch-17` through the helpers of patch 17 (lead
  decision RPD4), the other 37 `ORIGINAL`; the wrappers `request_id_to_value` and
  `request_id_from_value` in the module `prim` of patch 15, modelled by the `NumberOrString` codecs
  of patch 09, no new `opaque` constant; RPD1–RPD5; Y01 `MetaObject::new` became intermediate,
  RPD5), specified (71 statements, signed off 2026-12-04, decision RPS1) and proved; bugs H58–H61
  (RPS2; after the post-release review, H58–H60 kept (RPS3, RPS4, RPS7); H61 as classified in RPS2,
  its wording narrowed (text correction)) and recorded behaviours (RPS2). Still open: the draft
  upstream Aeneas issues in `trusted/issues/aeneas-reqparams.md`, not filed; `ListToolsResult` and
  `ListSkillsResult` are covered by the second half of `model.rs` (MH10–MH13, MH23–MH26); five of
  the compositions moved to the internal file (decision MHD9a).
- **Second half of `model.rs` (MH01–MH39)**: translated (patch 21, hunk T1; MH36 `patch-21`, MH33
  `patch-18` through the type of hunk R1 of patch 18 (lead decision MHD5), the other 37 `ORIGINAL`;
  the type `Extensions` opaque in the Charon settings, an abstract type over the new opaque carrier
  `ExtensionsCarrier` (37 `opaque` constants); the exact model of `Option::get_or_insert`; the
  `const_string!` marker types not covered; MHD1–MHD7), specified (82 statements, signed off
  2026-12-05, decision MHS1) and proved; bugs H62–H64, H58 extended to `ListToolsResult` and
  `ListSkillsResult` (MHR4), and recorded behaviours (MHS2); Q14, Q15 and the compositions Q12+Q15,
  Q14+Q15 of the task model moved to the internal file (MHD8), as did the composition I16 ∘ I18 and
  five request/notification compositions (MHD9a). Still open: the draft upstream Aeneas issues in
  `trusted/issues/aeneas-modelrest.md`, not filed; one rule for restating the equations of the
  `Option::get_or_insert`, `get_or_insert_with` and `get_or_insert_default` models (decision MHD12:
  none is restated). Its translation (patch 21, the `Extensions` opaque entry), the Lean build and
  guards of its 82 statements, its patched-copy tests (the 14 `mh21_*`) and its linkage (37
  `ORIGINAL`, MH33 `patch-18`, MH36 `patch-21`) ran on GitHub CI on BAIF `main` at the merge of
  BAIF PR #43 (`704db6c`, 2026-12-05; see "CI on GitHub").
- **Elicitation schema builders (X01–X75)**: translated (patch 08, 65 `ORIGINAL`, 10
  `patch-08`), specified (109 statements, signed off 2026-11-28) and proved. Still open: the draft
  upstream Aeneas issues (undefined float types, `keys().cloned().collect()`, `Cow<'static>` in a
  loop, generated `Map`/`Zip` iterator fields) in `trusted/issues/aeneas-elicitation-schema.md`,
  not filed; its issue 6 (an internal error on the original `with_default` loop) is not reduced to
  a small reproducer.
- **CI on GitHub:** the three workflows (`lean-build.yml`, `aeneas-translation.yml`,
  `patched-tests.yml`) run on the public repository and passed on `main` at the merge of BAIF PR #41
  (2026-12-05), the translation job including `scripts/check-original-linkage.sh` ("[linkage] OK").
  Every `ORIGINAL` linkage (Phase 2, the 13 ORIGINAL `skill.rs` targets, N01, N08, the 65 ORIGINAL
  elicitation targets, Y01, Y09, Y24, the 15 ORIGINAL `task.rs` targets, the 17 ORIGINAL `tool.rs`
  targets, the 19 ORIGINAL `resource.rs` targets, the 29 ORIGINAL `content.rs` targets, the 12
  ORIGINAL `prompt.rs` targets, the 14 ORIGINAL `mrtr.rs` targets, the 45 ORIGINAL `capabilities.rs`
  targets, the 17 ORIGINAL completion targets, the 10 ORIGINAL subscription targets, the 29 ORIGINAL
  initialization targets, the 39 ORIGINAL sampling targets, the 8 ORIGINAL tool-call targets, the 37
  ORIGINAL request/notification parameter targets) is checked by that CI step as well as by local
  runs. The three workflows ("Lean build", "Aeneas translation", "Patched tests") also passed on
  BAIF `main` for the second half of `model.rs` (MH01–MH39: translation patch 21, the `Extensions`
  opaque entry, the Lean build and guards of its 82 statements, the 14 `mh21_*` tests, the 37
  ORIGINAL targets, MH33 `patch-18`, MH36 `patch-21`) at the merge of BAIF PR #43 (`704db6c`,
  2026-12-05), for `model/annotated.rs` (AN01–AN05: its translation, the Lean build and guards of
  its 12 statements, the 6 `an_*` tests and the 5 ORIGINAL linkages) at the merge of BAIF PR #44
  (`12d9dc2`, 2026-12-06) and for the `handler/server` targets HS01–HS15 (translation patch 22, the
  Lean build and guards of its 32 statements, the 15 `hs_*` tests, the 10 ORIGINAL and 5 `patch-22`
  linkages) at the merge of BAIF PR #46 (`e9415e5`, 2026-12-08), and for the `transport/` targets
  TR01–TR44 (translation patch 23, the Lean build and guards of their 48 statements, the 51 `tr_*`
  library tests, the 18 ORIGINAL and 15 `patch-23` linkages) at the merge of BAIF PR #48 (`ea6468a`,
  2026-12-11); the `test_custom_headers` integration test on the patched copy is a local check only
  (CI runs the integration tests on the unpatched source). All these CI runs used Aeneas
  `nightly-2026.11.28-b434e6e` or an earlier pin. With `nightly-2026.12.08-0a8562f` (AU5) the three
  workflows passed on BAIF `main` at the merges of BAIF PR #50 (`6135bab`, 2026-12-12; every result
  then on `main`), BAIF PR #52 (`3b2bddd`, 2026-12-13; the `Router` helpers RT01–RT03: translation
  patch 24, the Lean build and guards of their 3 statements, the 4 `rt_*` tests), BAIF PR #55
  (`2acda29`, 2026-12-15; `ToolRouter` TRR01–TRR17, TRR07a: translation patch 25, the Lean build and
  guards of their 21 statements, the 21 `trr_*` tests), BAIF PR #57 (`56aa015`, 2026-12-16;
  `PromptRouter` PRR01–PRR12: translation patch 26, the Lean build and guards of their 15
  statements, the 19 `prr_*` tests), BAIF PR #59 (`bb4681b`, 2026-12-18; the `Host` and `Origin`
  checks HV01–HV11: translation patch 27, the Lean build and guards of their 25 statements and 2
  laws, the 13 `hv_*` tests), BAIF PR #60 (`9dd877f`, 2026-12-21; the protocol-header checks
  PH01–PH11: the PH hunks of translation patch 27, the Lean build and guards of their 22
  statements, the 7 `ph_*` tests), BAIF PR #61 (`a0e03db`, 2026-12-23; the enterprise-managed
  checks EM01–EM04: translation patch 28 and the feature `auth-enterprise-managed`, the Lean build
  and guards of their 10 statements and 1 law, the 7 `em_*` tests), BAIF PR #62 (`f11f4c8`,
  2026-12-25; the skill-catalog helpers SC01–SC08: translation patch 29 and the feature `skills-fs`,
  the Lean build and guards of their 13 statements, the 9 `sc_*` tests), and BAIF PR #63 (`420b895`,
  2026-12-29; the x-mcp-header annotation checks PA01–PA10: translation patch 30 and the
  linkage-check changes, the Lean build and guards of their 15 statements and 1 law, the 13 `pa_*`
  tests). With `nightly-2026.12.24-e70d34e` (AU11) the three workflows passed on BAIF `main` at the
  merge of BAIF PR #65 (`e1a7207`, 2026-12-30; every result then on `main`). Still to do: show each
  CI check failing once on a throwaway branch, and reproduce the results from a fresh clone.
- **Follow-ups of the Aeneas upgrade of 2026-12-29** (done 2026-12-30): the workflows "Lean build",
  "Aeneas translation" (with the linkage check) and "Patched tests" passed on the upgraded tree on
  BAIF `main` at the merge of BAIF PR #65 (`e1a7207`, 2026-12-30). Done on 2026-12-29: the human
  decisions AU11–AU14 (`docs/DECISIONS.md`; record in `trusted/evidence/README.md`, "Aeneas upgrade
  of 2026-12-29"); the step-8 deletion trials of the 76 hunks no reproducer names (as AU7; record
  only), which found no retirement candidate (AU12; record in `trusted/evidence/README.md`,
  "Hunk-deletion trials of 2026-12-29 (step 8, Aeneas nightly-2026.12.24-e70d34e)"). Left for the
  next change of patch 27: its header names the five `ne` externals only under hunk G, though hunk
  A's `!=` has that reason too (AU12).
- **Follow-ups of the Aeneas upgrade of 2026-12-11** (done 2026-12-12): the step-8 deletion trials
  of patches 04–07 and of the hunks no reproducer names found no retirement candidate (none retires
  without a new model or dropping proved targets), and confirmed the reason for 07 M1's `.copied()`
  part in context (AU7, AU10; record in `trusted/evidence/README.md`, "Hunk-deletion trials of
  2026-12-12 (AU7)"); patch 02 was regenerated to fix the 11 clippy lints of its `model.rs` test
  module (AU8, AU9). Open for a later retirement PR (the human's call): 06 H5's `or_else` part, with
  an exact model of `Result::or_else`, and the helper split of 06 H8. Found by the review of these
  follow-ups: the docstrings of `proofs/Proofs/Defs/McpHeaders.lean` and
  `proofs/Proofs/Internal/Transport/Common/McpHeaders.lean` cite `http-1.5.0` (`is_visible_ascii`,
  `is_valid`; pre-existing), while `http` is pinned at 1.6.0, whose `from_str` and `to_str` use
  `is_valid_ascii`; the cited claims hold under 1.6.0 (the predicate quoted from 1.5.0's `is_valid`
  is no longer the one `from_str` applies); and the docstring of
  `proofs/Proofs/Transport/TransportServer.lean` identifies the patched `tower.rs` by its blob
  before the AU9 regeneration (`8c52b77`, then `74f5884`, where no cited line moved; with the later
  tests `a3f4e7d` after patches 01–26 and `07a1397` after patch 27, which moves the cited lines
  after 266); a citation-only follow-up.
- **Citation-only follow-up (decision RTD9)**: after the `Router` cycle, refresh the "patched"
  `model.rs` line citations written before patch 22 (in `specs/Specs/Model.lean`,
  `proofs/Proofs/Internal/Model.lean` and the model proof files) that no longer match the `Source:`
  lines of `Rmcp/Funs.lean`. Among others, these passages of `specs/Specs/Model.lean` claim that
  the "patched" lines are the `Source:` lines: lines 75–76 (module docstring), 686–694 (subscription
  filter API), 1063–1072 (initialization and discovery API), 1481–1487 (sampling API), 1819–1824
  (tool-call API), 2246–2257 (request/notification parameter builders) and 2742–2751 (second half
  of `model.rs`), each a "Source lines" paragraph but the first. Whether to do it together with the
  `http-1.5.0` citation item above is the lead's call.
- **Project owner and budget (H5)**: not named. The spec owner is Hoang Le Truong.
- **Upstream reports of H7–H20, H22–H99**: need the owner's go-ahead (H9 privately first).
- **No shared verification lockfile**: `Cargo.lock` is not committed, so `aeneas-translation.yml`
  and `patched-tests.yml` each resolve their own. Pinned crates and sources are identical by
  check; unpinned transitive crates could differ. Committing a shared lockfile is a human
  decision; on 2026-12-09 the human deferred it to a separate change after the `transport/` cycle.
- **Mathlib oleans** are not digest-checked (open scope question, see
  [`docs/TOOLCHAIN.md`, "Toolchain"](docs/TOOLCHAIN.md#toolchain)).
- **`external_code` in `scripts/lean_guard.py`** does not treat `«…»` identifiers as one unit, so a
  `«"»` can shift its view of literals in `trusted/` (layer (1) of the `rmcp`-namespace rule;
  layer (2) is authoritative). Fixing it is a follow-up.
- **Clippy with the widened features** fails on unused upstream helpers (`dead_code`); run clippy
  with `--features request-state`.
- **Candidate lemma** (not a signed-off statement):
  `∀ cap ≥ 1, Defs.Sse.observe cap (init m) h = historyOutcome cap m h`, checked only on finite
  cases in `Defs/Sse.lean`.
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
