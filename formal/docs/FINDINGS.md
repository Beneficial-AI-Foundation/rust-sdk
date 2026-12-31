# Findings: bugs and recorded behaviours

The bugs found while specifying the verified functions, and the behaviours recorded as not
bugs, in full. The one-line summary is in [`../README.md`, "Bugs found"](../README.md#bugs-found);
the statements describe the code as it is.

## Bugs found

Ninety-two bugs (H7–H20, H22–H99), all in upstream `7caec76`, none **reported upstream yet**
(reporting needs the project owner's go-ahead; H9 is to be reported privately first). The statements
describe the code as it is. H9–H16 were found in the A04–A10 specification cycle of `auth.rs` (human
decisions 2026-11-27); their statements were signed off and proved on 2026-11-27
(`proofs/Proofs/Internal/Transport/Auth/AuthMetadata.lean`). H17–H18 (low severity) were found in
the G01–G04 specification cycle of `transport/common/mcp_headers.rs` (human decisions 2026-11-27);
their statements were signed off and proved on 2026-11-28
(`proofs/Proofs/Internal/Transport/Common/McpHeaders.lean`). H19, H20, H22 and H23 were found in the
translation and specification cycle of the elicitation schema builders of
`model/elicitation_schema.rs` (decisions XD4, XS4, XS5, 2026-11-28; confirmed by decision XS7,
2026-11-29, which recast the suspected H21 as a recorded behaviour, not a bug; the number H21 is not
reused, and its text is under "Recorded behaviours, not bugs" below); their statements were signed
off and proved on 2026-11-28 (`specs/Specs/Model/ElicitationSchema.lean`,
`proofs/Proofs/Internal/Model/ElicitationSchema.lean`). H24 and H25 (low severity) were found in the
`model/task.rs` cycle (decision QS2, 2026-11-29); their statements were signed off and proved on
2026-11-29 (`specs/Specs/Model/Task.lean`, `proofs/Proofs/Internal/Model/Task.lean`). H26 (low
severity) was found in the `model/tool.rs` cycle (decision LS2, 2026-11-30); its statements were
signed off and proved on 2026-11-30 (`specs/Specs/Model/Tool.lean`). H27–H31 (low severity) were
found in the `model/resource.rs` cycle (decision US2, 2026-11-30); their statements were signed off
and proved on 2026-11-30 (`specs/Specs/Model/Resource.lean`). H32–H37 (low severity) were found in
the `model/content.rs` cycle (decision BS2, 2026-11-30); their statements were signed off and proved
on 2026-11-30 (`specs/Specs/Model/Content.lean`, `proofs/Proofs/Internal/Model/Content.lean`). H38
and H39 (low severity) were found in the `model/prompt.rs` cycle (decision PS2, 2026-11-30); their
statements were signed off and proved on 2026-11-30 (`specs/Specs/Model/Prompt.lean`). H40–H42 (low
severity) were found in the `model/mrtr.rs` cycle (decision VS2, 2026-12-01); their statements were
signed off and proved on 2026-12-01 (`specs/Specs/Model/Mrtr.lean`,
`proofs/Proofs/Internal/Model/Mrtr.lean`). H43–H45 (low severity) were found in the
`model/capabilities.rs` cycle (decision JS2, 2026-12-01); their statements were signed off and
proved on 2026-12-01 (`specs/Specs/Model/Capabilities.lean`,
`proofs/Proofs/Internal/Model/Capabilities.lean`). H46 and H47 (low severity) were found in the
cycle of the completion API of `model.rs` (decision FS2, 2026-12-01); their statements were signed
off and proved on 2026-12-01 (`specs/Specs/Model.lean`). H48–H50 (low severity) were found in the
cycle of the initialization and discovery API of `model.rs` (decision IS2, 2026-12-02); the
statements of H48 and H49 were signed off and proved on 2026-12-02 (`specs/Specs/Model.lean`,
`proofs/Proofs/Internal/Model.lean`); H50 concerns `negotiate_protocol_version` of
`service/server.rs`, which was not a target then, and was found while specifying; that function
became target HS04 of the `handler/server` cycle (decision HSD1), and the statements that show H50
were signed off and proved on 2026-12-08 (`proofs/Proofs/Internal/Service/Server.lean`; spec
`REVIEWED`, proof `CHECKED`, linkage `patch-22`). H51–H53 (low severity) were found in the cycle of
the sampling API of `model.rs` (decision OS2, 2026-12-03); the statements of H51 and H52 were signed
off and proved on 2026-12-03 (`specs/Specs/Model.lean`, `proofs/Proofs/Internal/Model.lean`); H53
concerns the SDK's callers of `CreateMessageRequestParams::validate` and
`CreateMessageResult::validate`, which are not targets, and was found while specifying (no
statement). H54–H57 (low severity) were found in the cycle of the tool-call API of `model.rs`
(decision DS2, 2026-12-04); their statements were signed off and proved on 2026-12-04
(`specs/Specs/Model.lean`); H57 concerns the Rust doc comment of `CallToolResult::into_typed`.
H58–H61 (low severity) were found in the cycle of the request/notification parameter builders of
`model.rs` (decision RPS2, 2026-12-04; after the post-release review, H58–H60 kept as bugs,
decisions RPS3, RPS4 and RPS7, 2026-12-05, and H61 as classified in RPS2, its wording narrowed (text
correction)); the statements of H58–H60 were signed off and proved on 2026-12-04
(`specs/Specs/Model.lean`, `proofs/Proofs/Internal/Model.lean`); H61 concerns the `DerefMut` of
`SubscriptionsListenResultMeta`, which is not a target (decision RPD2), and has no statement.
H62–H64 (low severity) were found in the cycle of the second half of `model.rs` (decision MHS2,
2026-12-05), which also extended H58 to `ListToolsResult` and `ListSkillsResult` (MHR4); their
statements were signed off and proved on 2026-12-05 (`specs/Specs/Model.lean`; for the H58 extension
also MH10, MH11, MH24 and MH37 ∘ MH10 in `proofs/Proofs/Internal/Model.lean`, MH10 and the
composition since decision RTD7). H65 and H66 (low severity) were found in the `model/annotated.rs`
cycle (decision ANS2, 2026-12-06); their statements were signed off and proved on 2026-12-06
(`specs/Specs/Model/Annotated.lean`; for H66 AN03 in `proofs/Proofs/Internal/Model/Annotated.lean`).
These facts rest on Rust evidence only: the `for_resource` comparison, the bound and the receive
side of H65, the text of H66, the `:60` text of ANR4, ANR2, part of ANR3, the `Deserialize` part of
ANR5, the wall clock and panic of ANR6 and the routes of ANR7 other than `Default` (the serde impls
and `for_resource` are not targets, the opaque `rfc3339` has no law, AND7, and the model has one
clock reading; module docstring of `specs/Specs/Model/Annotated.lean`, "Recorded behaviours").
H67–H76 (low severity) were found in the cycle of the synchronous `handler/server` code and
`negotiate_protocol_version` (decision HSS5, 2026-12-08: the recorded behaviours HSR1–HSR4 and
HSR6–HSR11 of the drafts, in that order; HSR5 is H50); their statements were signed off and proved
on 2026-12-08 (`specs/Specs/Handler/Server/Tool.lean`,
`proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean`, `proofs/Proofs/Internal/Model.lean`
(HS05), `proofs/Proofs/Internal/Service/Server.lean`,
`proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`; HS01 was restated in
`specs/Specs/Handler/Server/ToolNameValidation.lean` until decision TRRD11 moved it, unchanged, to
the internal file on 2026-12-14). H74 and H75 have no statement (the `tracing` events are `ok ()` in
the model, HSD6, and the invalid-characters warning is one opaque text per name, HSD8); the echo of
H71 rests on Rust evidence only (the error data is opaque, HSD3); for H70 HS01 states validity only
(registration was not a target, HSD1); since the `ToolRouter` cycle (decision TRRD16, 2026-12-14)
TRR03 and TRR04 also state the replacement, about the copy with translation patch 25. Their examples
use neutral placeholders: an argument text is written `<instruction-like text>` and a look-alike
name in escaped form (decision HSS6). H77–H81 (low severity) were found in the specification cycle
of the targeted `transport/` code (decision TRD20, 2026-12-10: the recorded behaviours TRSR-A1,
TRSR-A3, TRSR-A4, TRSR-A9 and TRSR-B1 of the drafts, in that order); their statements were signed
off on 2026-12-10 (TRD16) and proved on 2026-12-10
(`specs/Specs/Transport/StreamableHttpServer/Session/Local.lean` for H77,
`proofs/Proofs/Internal/Transport/Common/HttpHeader.lean` for H78 and H79,
`proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean` for H80,
`specs/Specs/Transport/Common/ClientSideSse.lean` for H81). The body of H80 is stated only as the
text passed to the opaque `ExtModel.textBody` (no-content rule, TRD2); that the response carries
exactly that text rests on Rust evidence (patch-02 tests). H82 (low severity) was found in the
translation review of the same cycle (decision TRD22, 2026-12-10) and widened after proof review
round 2 to every allowlist entry whose port is not a `u16`, `allowed_origins` included (decision
TRD25, 2026-12-11); its statements TR22, TR23 and, for origins, TR24–TR26 were signed off on
2026-12-10 (TRD16) and proved on 2026-12-10
(`proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`); they were written to hold for
every outcome of the then opaque `Authority` and `Uri` parsers, so the parse outcomes behind H82
rest on the source of http 1.6.0 and a reviewer's probe (since 2026-12-17 the model of `Authority`
is exact, decision HVD3, and HVD5 confirmed TR22–TR26 over it; `Uri` stays opaque). H83 and H84
(medium severity) and H85 (low severity) were found in the `Router` cycle (decision RTD11,
2026-12-13: the observations RTD3 items 1 and 5–8 with the `resultType` half of the recorded
behaviour RTSR-1, the candidate finding RPS8, for H83; RTD3 item 9 for H84; RTD3 item 3 for H85).
They rest on reading the upstream source and on reviewers' scratch sessions, partly pinned by the
patch-02 RT tests; nothing about them is proved in Lean: RT01–RT03
(`proofs/Proofs/Internal/Handler/Server/Router.lean`, signed off on 2026-12-13, RTD8, and proved)
state only the values of the three helpers that translation patch 24 extracts. The same decision
keeps the cache-hint half of RTSR-1 in H58, whose entry now lists RT01 and RT02. H86 (low severity),
a reviewer finding of the records of RTD11 (decision RTD12, 2026-12-13), was classified from reading
and confirmed afterwards in reviewers' scratch probes; it has no statement. H87 and H88 (low
severity) were found in the translation stage of the `ToolRouter` registration cycle (decision
TRRD10, 2026-12-14: the observations O1 and O5 of translation patch 25,
`trusted/evidence/README.md`, "Observations for the owner (patch 25)"; TRRD14 item 2 adds
`remove_route` to O1, and TRRD17, 2026-12-15, the spec-stage finding TRRSR-2 to H87); the statements
TRR01–TRR17 and TRR07a (`specs/Specs/Handler/Server/Router/Tool.lean`,
`proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`) were signed off on 2026-12-14 (TRRD16) and
proved, about the copy with translation patch 25 (linkage `patch-25`; none is `ORIGINAL`), whose
ghost notifier counter models the notifier calls (decision TRRD3; rule TRRD5, TRRD8). The same
statements now state H70's replacement and H85's missing notifier calls (entries below). H89 and H90
(low severity) were found in the translation stage of the `PromptRouter` registration cycle and
classified after the proofs (decision PRRD12, 2026-12-16: the observations O2 and O3 of translation
patch 26 for H89, O1 and O11 for H90; `trusted/evidence/README.md`, "Observations for the owner
(patch 26)"); the statements PRR01–PRR12 (`specs/Specs/Handler/Server/Router/Prompt.lean`,
`proofs/Proofs/Internal/Handler/Server/Router/Prompt.lean`) were signed off (PRRD8) and proved on
2026-12-16, PRR05 and PRR06 about the unmodified source (`ORIGINAL`), the others that show these
bugs about the copy with translation patch 26. H91 (medium severity) and H92–H96 (low severity) were
found in the translation stage of the HTTP `Host` and `Origin` checks (decision HVD7, 2026-12-17:
the observations O4, O1, O2 and O9 of translation patch 27 for H91–H94, two further observations of
its reviews (HVD4) for H95 and H96; `trusted/evidence/README.md`, "Observations for the owner (patch
27)"); the statements HV01–HV11 (`specs/Specs/Transport/StreamableHttpServer/Tower.lean`,
`proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`) were signed off (HVD8) and
proved on 2026-12-18, about the copy with translation patch 27. H97–H99 (low severity) were found in
the translation stage of the protocol-header checks of the same file (decision PHD13, 2026-12-19:
the observations O1, O9 with O10, and O12 of the PH hunks of translation patch 27;
`trusted/evidence/README.md`, "Observations for the owner (PH hunks of patch 27)"); the statements
PH01–PH11 with the companions PHC1–PHC6, all internal
(`proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`), were signed off (PHD24) and
proved on 2026-12-20, about the copy with translation patch 27.

- **H7: the `async_rw` method lists miss six core MCP names.** `is_standard_method` /
  `is_standard_notification` (`crates/rmcp/src/transport/async_rw.rs` lines 396–433) do not list
  `tasks/get`, `tasks/result`, `tasks/cancel`, `tasks/list`, `notifications/tasks/status` and
  `notifications/elicitation/complete`, which are in the core MCP schemas. When a line fails to
  deserialize (`try_parse_with_compatibility`, lines 468–485; `should_ignore_notification`, lines
  437–457) but parses as JSON with a string `method`, a line with one of these names is silently
  dropped (`Ok(None)`) instead of returned as a `Serde` error: always for the two notifications,
  and for the four `tasks/*` requests when the message has no `id`.
- **H8: `is_disallowed_metadata_ipv4` does not block `240.0.0.0/4`.**
  `AuthorizationManager::is_disallowed_metadata_ipv4` (`crates/rmcp/src/transport/auth.rs` lines
  1343–1354) accepts the reserved block `240.0.0.0/4` except `255.255.255.255`. Such a metadata
  URL passes the SSRF check, and a resolved address in it is classed `Public` by
  `AddressClass::of` (`auth/metadata_resolver.rs` lines 42–74), although the module doc (lines 8–9)
  says reserved addresses are never allowed.
- **H9: a recorded issue in the authorization-server metadata issuer check (A09), under private
  disclosure; details withheld until it is reported.**
- **H10: with private addresses allowed, cloud metadata endpoints in private ranges pass.**
  `is_allowed_metadata_url` (A06) with `allow_private`, and the resolver whenever it grants
  `Private`, accept e.g. `100.100.100.200` (100.64/10) and `fd00:ec2::254` (fc00::/7).
- **H11: some special-purpose IPv6 and IPv4 forms are `Public`.** The IPv4-translated range
  `::ffff:0:0:0/96` (RFC 2765), `100::/64` and `192.0.0.192` are neither rejected by A05 nor
  filtered by the resolver.
- **H12: the URL check (A06) falsely refuses targets the resolver policy accepts.** For some
  targets (IP literals, and a `localhost` name from a base that is an IPv6 embedding of 127/8) A06
  refuses what the resolver allows, e.g. a private authorization server from a private base
  without `allow_private`; it is never looser for IP-literal targets. (Context: the doc of
  `AuthorizationManager::new` describes the resolver's policy and gives only a necessary condition.)
- **H13: the resource-identifier check is looser than RFC 9728 §3.3.**
  `is_resource_identifier_valid` (A10) accepts an ancestor path, a different query and different
  user information. Upstream chose this: the query rule is commented at line 3013 and the ancestor
  rule is asserted by the test at lines 7148–7215.
- **H14: the resolver allows a blocked base literal's own address.** `allows_url`
  (`auth/metadata_resolver.rs` line 167) allows the base URL's own IP literal even when it is
  link-local or reserved (e.g. `169.254.1.1`, `0.0.0.0`), contradicting the module doc and the doc
  of `new` ("always rejected"); the method doc of `allows_url` (lines 162–163) states the exemption
  on purpose, so the client can reach the base itself.
- **H15: the issuer comparison tolerates a root trailing `/`.** `issuer_identifiers_match` treats
  `https://as.example` and `https://as.example/` (and a `/` ending a query or fragment) as equal,
  while RFC 8414 §3.3 requires identical issuers; an upstream test asserts the tolerance.
- **H16: the cloud-metadata host-name list has three names.** Names such as `instance-data` or
  `metadata.goog` are not rejected by A05; this matters with a custom HTTP client or a proxy, where
  the name check is the only guard.
- **H17: `decode_header_value` is not the exact inverse of `encode_header_value`.** The decoder
  (`transport/common/mcp_headers.rs` lines 256–268) accepts a Base64 sentinel around a value that
  needs no wrapping (CD1: `=?base64?dXMtd2VzdDE=?=` and `us-west1` both decode to `us-west1`). A
  second cause, recorded as a note (CD2), is that it also passes through a bare value the encoder
  (lines 62–77, 242–252) would wrap (`a⇥b` and `=?base64?YQli?=` both decode to `a⇥b`, ⇥ = HTAB).
  rmcp compares the decoded header with the request body, so the server itself is consistent, but
  an intermediary that filters on the raw, undecoded `Mcp-Name` or `Mcp-Param-*` value can be
  bypassed by the wrapped form. SEP-2243 (final text in `modelcontextprotocol/modelcontextprotocol`,
  `seps/2243-http-standardization.md`, and the 2026-07-28 Streamable HTTP page, read 2026-11-27)
  does not forbid an unneeded wrap and says that servers and intermediaries that inspect these
  values MUST decode them. Rejecting both forms makes decoding the exact inverse of encoding on
  UTF-8 values; either rejection alone does not (`requires_base64` would have to be built for the
  server too, it is `client-side-sse` only, line 61).
- **H18: list characters travel bare.** `,` and `"` do not by themselves make `requires_base64`
  true (lines 62–77), so a value such as `a, b` is sent unwrapped. This follows SEP-2243's encoding
  rule, which does not list them, so it is a candidate for both the SDK and the SEP. A proxy may
  combine duplicate field lines joined by `, ` (RFC 9110 §5.3); a merged duplicate pair cannot be
  told apart from a single bare value containing `, `, and `header_str` (lines 394–413) rejects
  duplicates only before such a merge.

- **H19: `ElicitationSchemaBuilder::build` accepts a schema with no property.** `build`
  (`model/elicitation_schema.rs` lines 1764–1788) returns `Ok` whenever every required name is a
  property, also for a builder with no property at all, although its documentation (line 1763)
  lists "No properties are defined (empty schema)" as an error (`ElicitationSchemaBuilder.build`,
  `build_consistent`, `build_new`; top-level: `ElicitationSchemaBuilder.build_unchecked`,
  `build_unchecked_consistent`, `ElicitationSchema.builder_build_unchecked_empty`).
- **H20: the required list keeps duplicates and names that are not properties.** Every
  `required_*` helper and `mark_required` (lines 1740–1743) append the name even if it is already
  required (`required_string("a")` twice, or `mark_required("a")` after it), which JSON Schema
  forbids, and `mark_required` accepts a name that is not (yet) a property; if no property of that
  name exists when `build` runs, `build` returns an error and `build_unchecked` panics (decision
  XS5; `ElicitationSchemaBuilder.required_property`, `mark_required`, `build`,
  `build_unchecked_fail` and the `required_*` rows of `specs/README.md`).
- **H22: a multi-select enum accepts `min_items` above the number of values and duplicate
  defaults.** `EnumSchemaBuilder::<MultiSelect>::{min_items, with_default}` (lines 996–1046)
  check the bounds against each other and against the default, but not against the number of
  enum values, and do not reject a default value given twice
  (`EnumSchemaBuilderMultiSelect.with_default`, `min_items`, `build_consistent`).
- **H23: `string_property` is documented as required but is not.** Its doc comment (line 1435)
  says "(required)", but it does not add the name to the required list (lines 1436–1446;
  `ElicitationSchemaBuilder.string_property`).
- **H24: a `DetailedTask`'s status can disagree with its payload.** The doc comment of
  `DetailedTask.task` (`task.rs` line 166) says "Its `status` always agrees with the payload", but
  both fields are `pub`, so a caller can set one without the other; only `DetailedTask::new` and
  decoding through `TryFrom` produce agreeing values. `From<DetailedTask> for DetailedTaskWire` then
  carries the disagreeing status to the wire (used by the uncovered `Serialize`, line 249), and
  converting back gives another value or an error (`DetailedTask.status`, `try_from_from`,
  `try_from_from_eq_ok_iff`).
- **H25: the result types can serialize a `resultType` their own decoders reject.**
  `CreateTaskResult.result_type` and `TaskAckResult.result_type` are documented "Always `"task"`" /
  "Always `"complete"`" (lines 283, 382) but are `pub`; a value with another `ResultType` serializes
  (derived `Serialize`) while their custom `Deserialize` (lines 312, 405) rejects it. Only the
  constructors are verified (`CreateTaskResult.new`, `with_meta`, `TaskAckResult.new`); the serde
  impls are not covered.
- **H26: `ToolAnnotations::is_destructive` reports a read-only tool with no destructive hint as
  destructive.** `is_destructive` (`model/tool.rs` lines 150–153) is
  `self.destructive_hint.unwrap_or(true)` and never reads `read_only_hint`, so
  `ToolAnnotations::new().read_only(true)` reports destructive. The field doc of `destructive_hint`
  says the hint "is meaningful only when `readOnlyHint == false`" (line 68), with "Default: true"
  (line 70) (`ToolAnnotations.is_destructive`, `is_destructive_read_only_new`). The same field doc
  ends with a stray line 71, "A human-readable description of the tool's purpose.", which does not
  describe the field (a doc observation, no statement).
- **H27: `ResourceContents::text` always presets the MIME type `text/plain`; `blob` sets none.**
  `text` (`model/resource.rs` lines 193–200) sets `mime_type` to `Some("text/plain")` (line 196)
  whatever the text is, while `blob` (lines 202–209) leaves it `None` (line 205). A later
  `with_mime_type` replaces the preset (`ResourceContents.text`, `blob`, `with_mime_type_text`).
- **H28: `ResourceTemplate` has no `size` field and no `with_size`.** `Resource` has the field
  `size: Option<u64>` (line 28) and the builder `with_size` (lines 70–73); `ResourceTemplate` (lines
  96–119) has neither (`Resource.with_size`, `ResourceTemplate.new`).
- **H29: `ResourceContents::{text, blob}` take the content before the URI.** `text(text, uri)` (line
  193) and `blob(blob, uri)` (line 202) take the content first, unlike `Resource::new(uri, name)`
  (line 41), `ResourceTemplate::new(uri_template, name)` (line 122) and the field order of the two
  variants (lines 174–179, 183–188); they convert the URI (lines 195, 204) before the content (lines
  197, 206), so a failing URI conversion is the result even when the content conversion would also
  fail (`ResourceContents.text_fail_uri`, `blob_fail_uri`).
- **H30: the resource builders validate nothing.** Every builder stores its argument unchanged: the
  URI is not checked to be a URI (field doc line 13), the URI template not to be an RFC 6570
  template (line 97), the MIME types not to be MIME types (lines 23, 107), the size not against any
  content (line 26), and the `blob` string (line 186) not to be Base64; empty strings are accepted
  (the `_spec` statements in general, e.g. `Resource.new`).
- **H31: `with_meta` replaces the whole `_meta` map instead of merging.** `with_meta` sets `meta` to
  `Some(meta)` (lines 81, 156, 221–222), discarding every key of a previous `_meta`; likewise
  `with_icons` replaces the previous icon list (lines 76, 151) (`Resource.with_meta`,
  `ResourceContents.with_meta`, `Resource.with_icons`).
- **H32: `EmbeddedResource::get_text` returns `""` for a blob resource.** `get_text`
  (`model/content.rs` lines 160–165) returns the text of a `TextResourceContents` (line 162) and
  `String::new()`, the empty string, for a `BlobResourceContents` (line 163), so a blob resource
  and a text resource with empty text give the same result; `EmbeddedResource` has no blob getter
  (`EmbeddedResource.get_text`).
- **H33: `ContentBlock::embedded_text` presets the MIME type `text/plain` and reverses the argument
  order.** `embedded_text` sets `mime_type` to `Some("text/plain")` (line 300) whatever the content
  is, as `ResourceContents::text` does (H27); it takes `(uri, content)` (line 296), the reverse of
  `ResourceContents::text(text, uri)` (`resource.rs` line 193; compare H29); both convert the URI
  first (`ContentBlock.embedded_text`, `embedded_text_eq_resource_text`).
- **H34: the content `with_meta` and `with_annotations` replace instead of merging.** Each setter
  sets its field to `Some(arg)` (lines 46–54, 85–93, 124–132, 167–175), discarding a previous
  `_meta` map or annotations whole rather than merging keys or fields, as H31 for the resource
  builders (`TextContent.with_meta`, `TextContent.with_annotations`, and likewise for
  `ImageContent`, `AudioContent`, `EmbeddedResource`).
- **H35: the content builders validate nothing.** Every builder stores its arguments unchanged: the
  `data` of `ImageContent` and `AudioContent` is not checked to be Base64 (field docs lines 63,
  102), the `mime_type` not to be a MIME type, nor an image or audio type (lines 65, 104), so
  `ImageContent::new` accepts `"audio/wav"`; the URI of `embedded_text`, the `id` and `name` of
  `ToolUseContent::new` and the `tool_use_id` of `ToolResultContent` are not checked; empty strings
  are accepted, as H30 for the resource builders (the `_spec` statements of B01, B04, B07,
  B14–B19, B21, e.g. `ImageContent.new`, `ContentBlock.image`).
- **H36: the constructors of the deprecated `ToolUseContent` and `ToolResultContent`.**
  `ToolResultContent::new` (lines 227–235) leaves `is_error` `None` (line 233), not `Some(false)`;
  `error` (lines 237–245) sets `Some(true)` (line 243) and accepts an empty `content`; neither sets
  `structured_content` or `_meta` (lines 229, 232, 239, 242), and `ToolUseContent::new` sets
  `_meta` to `None` (line 221); the file has no builder for these fields (`ToolUseContent.new`,
  `ToolResultContent.new`, `ToolResultContent.error`).
- **H37: `IntoContents` for an empty `String` gives one block.** The `String` impl always gives one
  `Text` block (line 371), also for `""` (one block with empty text), while the impl for `()` gives
  no block (line 377) (lines 368–378;
  `alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents`,
  `Tuple.Insts.RmcpModelContentIntoContents.into_contents`).
- **H38: `Prompt::new` and `Prompt::from_raw` are the same function.** The two bodies
  (`model/prompt.rs` lines 38–45 and 53–60) are identical; only the way the generic parameters are
  written differs (named `N`, `D` with a `where` clause, lines 29–37; `impl Into<String>`, lines
  48–52), and neither has a doc comment that says how they differ. `from_raw` declares no named
  type parameters (lines 48–52), so it accepts no turbofish (rustc E0107), and a `None`
  description needs a type annotation (for example `None::<String>`), while `new` also accepts
  `new::<_, String>` (`Prompt.new`, `Prompt.from_raw`, `Prompt.from_raw_eq_new`).
- **H39: `PromptArgument::new` leaves `required` unset.** `new` (lines 94–101) sets `required` to
  `None` (line 99), not `Some(false)`; `title` and `description` are `None` (lines 97, 98)
  (`PromptArgument.new`).
- **H40: `InputRequiredResult::new(None, None)` breaks the type's invariant.** The type doc says "At
  least one of `input_requests` or `request_state` MUST be present" (`model/mrtr.rs` lines 210–211),
  and the crate's own `Deserialize` rejects a value with both absent (lines 277–281), but `new`
  (lines 294–301) stores both `Option`s unchanged with no check, so `new(None, None)` gives
  `{result_type: INPUT_REQUIRED, input_requests: None, request_state: None, meta: None}`. Its
  `Serialize` output omits both fields (lines 234, 240), so the crate cannot read back what it
  writes; as `#[non_exhaustive]` (line 228), outside the crate `new` is the only constructor that
  can build it, besides assigning the `pub` fields of an existing value (lines 231–245). On the
  wire, `{"resultType":"input_required"}` is read by the untagged `ServerResult` (`model.rs` lines
  5008–5034) as `ServerResult::CustomResult` (line 5032), so the rmcp client's `call_tool_once`,
  `get_prompt_once` and `read_resource_once` answer `ServiceError::UnexpectedResponse`
  (`service/client.rs` lines 1493, 1643, 1695), while the server-side gate (`handler/server.rs`
  lines 308–313) checks only the protocol version (`InputRequiredResult.new`, with both arguments
  `none`).
- **H41: the doc of `InputRequiredResult::new` says "both".** It reads "Creates a new
  `InputRequiredResult` with both input requests and request state" (line 293), but both
  parameters are `Option`s (line 294), stored as given: either or both may be `None`
  (`InputRequiredResult.new`).
- **H42: `from_input_requests` accepts an empty map the crate's client refuses.**
  `from_input_requests` stores the map unchanged (line 305), so
  `from_input_requests(BTreeMap::new())` gives `input_requests: Some({})`, `request_state: None`,
  serialised as `{"inputRequests":{},"resultType":"input_required"}`. The crate's `Deserialize`
  accepts it (it checks only `is_none`, line 277), but the client's MRTR loop,
  `prepare_input_required_retry` (`service/client.rs` lines 2302–2328), counts only a non-empty map
  as input requests (lines 2307–2310) and returns `Err(ServiceError::UnexpectedResponse)` (lines
  2311–2313) (`InputRequiredResult.from_input_requests`, with the empty map).
- **H43: the sub-capability setters silently do nothing on an absent sub-capability.** The seven
  setters `enable_tool_list_changed`, `enable_prompts_list_changed`,
  `enable_resources_list_changed`, `enable_resources_subscribe` (`model/capabilities.rs` lines
  405–441) and `enable_roots_list_changed`, `enable_sampling_tools`, `enable_sampling_context`
  (lines 518–552) write only inside `if let Some(c) = self.<field>.as_mut()`; on `None` they return
  `self` unchanged, with no error and no panic. The typestate flag they require (e.g. `TOOLS` true,
  line 403) does not guarantee `Some`: all fields of the builder, `state: PhantomData<S>` included,
  are `pub` (`builder!` lines 285–288) and the builder has no `#[non_exhaustive]`, so it can be
  built by a struct literal outside the crate, and `#[derive(Default)]` on the state (line 278) and
  the builder (line 283) gives, for example, a builder in the state with `TOOLS` set and `tools:
  None`; its `enable_tool_list_changed().build()` has `tools: None`, silently not declaring the
  capability the call names. Likewise `b.tools = None` after `enable_tools()`. `build` (lines
  296–300) ignores the state as well (the seven setter statements, as `Option.map` with `none ↦
  none`, e.g. `….enable_tool_list_changed`, …, `….enable_sampling_context`;
  `ServerCapabilitiesBuilder.build`, `ClientCapabilitiesBuilder.build`; JD test
  `j14_sub_capability_setters`).
- **H44: `enable_tasks` replaces existing tasks settings with `{}`.** Both `enable_tasks`
  (`ServerCapabilitiesBuilder`, lines 448–453; `ClientCapabilitiesBuilder`, lines 502–507) call
  `insert(TASKS_EXTENSION_ID.to_string(), JsonObject::new())` (lines 449–451, 503–505), which
  replaces settings already declared under the key `"io.modelcontextprotocol/tasks"` by the empty
  object. The impls are generic in the state `S` (lines 445, 499), so the typestate does not guard
  the call: it can be made any number of times in any state (idempotent on a sorted map, which every
  Rust map is) (`ServerCapabilitiesBuilder.enable_tasks`, `ClientCapabilitiesBuilder.enable_tasks`;
  JD test `j14_enable_tasks`).
- **H45: `enable_tasks` does not set the `EXTENSIONS` flag, so a later `enable_extensions*` drops
  the tasks declaration.** `enable_tasks` returns `Self` (lines 448, 502), leaving the `EXTENSIONS`
  flag `false`, so `enable_extensions()` (`builder!` lines 332–343: `extensions:
  Some(Default::default())`) or `enable_extensions_with(m)` (lines 345–356: `Some(m)`) is still
  callable afterwards and replaces the whole map, losing the tasks key (and any other extension).
  The result depends on the call order, with no compile-time or run-time signal:
  `builder().enable_extensions_with(m).enable_tasks()` declares tasks,
  `builder().enable_tasks().enable_extensions_with(m)` does not unless `m` has the key; the same
  holds for the skills extension (not a target)
  (`ServerCapabilities.builder_enable_tasks_enable_extensions_supports_tasks`,
  `ClientCapabilities.builder_enable_tasks_enable_extensions_supports_tasks`, both `ok false`; J14,
  J15, J36, J37 with J30, J44; JD test `j14_enable_tasks_then_enable_extensions_drops_tasks`).
- **H46: `CompletionInfo::with_pagination` stores `total` and `has_more` unchecked.**
  `with_pagination` (`model.rs` lines 3629–3640) checks only the number of values (through `new`)
  and stores `total` and `has_more` as given: `total < values.len()` (e.g. `Some(0)` with 5 values),
  `total = Some(n)` with `has_more = true` and `n = values.len()`, `has_more = false` with `total >
  values.len()` (e.g. `Some(10)` with 5 values and no more results), `total = None` are all
  accepted, and `Some(u32::MAX)` too; `validate` then accepts the result (H47)
  (`CompletionInfo.with_pagination`, `CompletionInfo.with_pagination_validate`; FD test
  `f15_completion_info_with_pagination`).
- **H47: `CompletionInfo::validate` checks only the number of values.** `validate` (lines
  3653–3662) checks only `values.len() ≤ 100`, not the consistency of `total` and `has_more` with
  the values. The fields are `pub`, so a value built by `Default` and mutation, or by `Deserialize`,
  may hold more than 100 values or inconsistent pagination, and only the first is caught by
  `validate` (`CompletionInfo.validate`; FD test `f15_completion_info_validate`).
- **H48: the defaults report the SDK's own name and version.** `Implementation::from_build_env`
  (`model.rs` lines 1721–1730) is `env!("CARGO_CRATE_NAME")`/`env!("CARGO_PKG_VERSION")`, expanded
  when rmcp itself is compiled, so it is always `"rmcp"`/`"3.10.0"` (at `7caec76`), never the
  application's name. Through it `Implementation::default()` (lines 1703–1705),
  `InitializeResult::new` (lines 1298–1306, the documented `ServerConfig::new`),
  `InitializeResult::default()` (lines 1592–1600) and `InitializeRequestParams::default()` (lines
  1605–1612) identify the application to its peer as `rmcp 3.10.0` unless `with_server_info` (or the
  field) replaces it; `InitializeRequestParams::new` takes the client info as an argument (IR3;
  `Implementation.from_build_env`, `Implementation.Insts.CoreDefaultDefault.default`,
  `InitializeResult.new`, `InitializeResult.Insts.CoreDefaultDefault.default`,
  `InitializeRequestParams.Insts.CoreDefaultDefault.default`; ID test
  `i17_implementation_builders`).
- **H49: the default protocol version has no initialize handshake, yet the initialize types'
  defaults carry it.** `ProtocolVersion::default()` is `LATEST` = `V_2026_07_28` = `NO_INITIALIZE`
  (lines 156–160, 176, 183), for which `has_initialize` is `false`; so
  `InitializeRequestParams::new`/`default()` and `InitializeResult::new`/`default()` carry a version
  that, by the doc of `LATEST_WITH_INITIALIZE` (lines 185–201), a server replying to the handshake
  "can never name". The SDK's negotiation compensates in some cases (`negotiate_protocol_version`,
  `service/server.rs` lines 478–509): a requested version that is supported and has the handshake is
  answered as is (line 483); otherwise the `preferred_fallback` is used if it has the handshake, and
  else the newest supported version that has one (lines 486–490); when there is none it returns
  `UNSUPPORTED_PROTOCOL_VERSION` (lines 491–500). The `preferred_fallback` is the version of the
  handler's `InitializeResult` (`handler/server.rs` lines 431–436; `service/server.rs` line 699;
  `transport/streamable_http_server/tower.rs` line 497) (IR4;
  `ProtocolVersion.Insts.CoreDefaultDefault.default`, `InitializeRequestParams.new`,
  `InitializeResult.new` and the two `Default` statements; ID test `i17_protocol_version`).
- **H50: `negotiate_protocol_version` does not check the fallback against the supported list.**
  `negotiate_protocol_version` (`service/server.rs` lines 478–509; target HS04 through translation
  patch 22: spec `REVIEWED`, proof `CHECKED`, linkage `patch-22`) returns `preferred_fallback`
  whenever it has the handshake (lines 486–488), without checking it against `server_supported`,
  also for an empty list. In `ServerHandler::negotiate_initialize` (`handler/server.rs` lines
  431–436) `preferred_fallback` is `get_info().protocol_version` and the list is
  `supported_protocol_versions()`, whose doc (lines 439–445) says that the list bounds what the
  negotiation of `initialize` may agree to; the doc of `negotiate_protocol_version` (lines 460–462)
  says that a server that narrows the list is never made to answer `initialize` with a version it
  cannot serve. Example: `protocol_version = V_2025_11_25` in `get_info()`,
  `supported_protocol_versions()` = `known_up_to(&V_2025_06_18)` (the first three known versions),
  and the client requests `"2025-11-25"`: line 483 fails (not in the list), line 486 succeeds, and
  the server answers `2025-11-25`, a version it does not support. The same holds on the paths at
  `service/server.rs` line 699 and `transport/streamable_http_server/tower.rs` line 497, which pass
  the handler response's version as `preferred_fallback` (IR10; found while specifying I01–I35;
  HSR5). Lines 466–470 of the same doc comment say that `preferred_fallback` "is honored only when
  it has" a handshake "of its own" (quoted in part): read as "exactly when", that is the behaviour
  of lines 486–488 and contradicts lines 460–462; read literally (a necessary condition) it agrees
  with them; which reading is meant is left to the spec owner. Scope: only a revision pinned by
  `get_info()` (or by the handler's response) that has the handshake can come back unlisted; with
  the default `protocol_version` (`LATEST` = `V_2026_07_28`, no handshake; `model.rs` lines 156–159,
  176, 1298–1300, 1591–1594) the narrowing holds. The case is realistic, since `model.rs` lines
  188–194 recommend `LATEST_WITH_INITIALIZE`, a handshake version, whenever the subject is the
  handshake. Agent safety: an operator who removes such a pinned revision from
  `supported_protocol_versions` still has it negotiated, and the client and the LLM host are told
  the revision was agreed. Statements (signed off and proved 2026-12-08,
  `proofs/Proofs/Internal/Service/Server.lean`): `Theorems.server.negotiate_protocol_version` (HS04:
  step 2 returns the preferred fallback with the handshake, listed or not),
  `Theorems.server.fallback_version` (HS04a, the patch-only helper of hunk S2) and the corollary
  `Theorems.server.negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem` (step 1 not taken,
  the preferred fallback with the handshake and not listed: `Ok` of it); the complementary
  `Theorems.server.negotiate_protocol_version_mem_of_hasHandshake_eq_false` shows that every `Ok`
  answer has the handshake and is listed when the preferred fallback has none (the default);
  patch-02 test `hs_negotiate_prefers_handshake_fallback`.
- **H51: one ToolResult answers every pending copy of its id.** The balance check of
  `CreateMessageRequestParams::validate` (`validate_tool_use_result_balance`, `model.rs` lines
  3350–3380) pushes the id of each ToolUse of an assistant message, and for each ToolResult of a
  user message removes every pending copy of its id (line 3368,
  `pending_tool_use_ids.retain(|id| id != &tr.tool_use_id)`), so
  `[assistant use a, assistant use a, user result a]` validates, and so does one assistant message
  `[use a, use a]` followed by `result a`: two tool uses are answered by one result (OR1;
  `CreateMessageRequestParams.validate_duplicate_tool_use_ids`,
  `validate_duplicate_tool_use_ids_multiple`, `take_tool_result_ids`; OD test
  `o18_validate_balance`).
- **H52: the two balance errors quote ids by different conventions.** The unbalanced error lists the
  remaining ids in `Debug` form (`{:?}` of the `Vec<String>`, lines 3374–3377): each id quoted and
  escaped, in push order with duplicates repeated (`["a", "b\"c", "a"]`). The unmatched error
  inserts the id verbatim between single quotes (`{}`, lines 3363–3366), unescaped: an id containing
  `'`, a newline or a NUL gives a text in which the id cannot be delimited (`ToolResult with
  toolUseId 'it's' has no matching ToolUse`). The `Debug` text is exact for ASCII ids (the same on
  Rust 1.96 and the pinned nightly) and, for every non-ASCII character, `U+FF9E` and `U+FF9F`
  included, goes through the opaque `ExtModel.nonAsciiDebugEscaped` (decision OD2a) (OR4;
  `CreateMessageRequestParams.validate_unbalanced_tool_uses`, `validate_unmatched_id_verbatim`,
  `validate_tool_use_result_balance`; OD tests `o18_validate_balance`, `o18_external_models_debug`,
  `o18_review_unpinned`).
- **H53: the SDK does not validate what it receives in sampling.**
  `Peer<RoleServer>::create_message` (`service/server.rs` lines 895–923; not a verified target)
  checks the tools capability (lines 899–907) and then `params.validate()` (lines 909–911, the error
  mapped to `invalid_params`) before sending, but returns the client's `CreateMessageResult` without
  calling `CreateMessageResult::validate` (line 920); on the client side, `ClientHandler` dispatch
  (`handler/client.rs` lines 22–26) passes the received parameters to `create_message` without
  calling `validate`. A search of `crates/rmcp/src` at `7caec76` finds no call of
  `CreateMessageResult::validate` outside the tests (OR12; found while specifying O01–O45; no Lean
  statement covers it).
- **H54: `CallToolResult::into_typed` reads only the first content block.** With no structured
  content, `into_typed` (`model.rs` lines 4371–4391) looks at `self.content.first()` only (line
  4375): a text block after a non-text first block is never read (the result is
  `from_value(Null)`), and of several text blocks only the first is decoded (DR1;
  `CallToolResult.into_typed`, `into_typed_success_image_first`, `into_typed_success_two_texts`;
  DD test `d19_into_typed`).
- **H55: `into_typed` ignores `is_error`.** An error result decodes exactly like a success result:
  `structured_error(v).into_typed()` is `from_value(v)` and `error(c).into_typed()` decodes the
  first text block; the function never reads `is_error`, so the error flag is not reported (DR3;
  `CallToolResult.into_typed_structured_error`, `into_typed_error`, `into_typed`).
- **H56: with nothing to decode, `into_typed` decodes `null`.** With no structured content and no
  text first block (`CallToolResult::default()`, `success(vec![])`, an image first), `into_typed`
  returns `from_value(Value::Null)` (line 4390), not a dedicated error: for a `T` that accepts
  `null` (`Option<_>`, `()`) the result is `Ok` (`Ok(None)`, `Ok(())`), so an empty or image-only
  result silently decodes (DR4; `CallToolResult.into_typed_default`, `into_typed_success`,
  `into_typed_success_image_first`; DD test `d19_into_typed`).
- **H57: the doc of `into_typed` describes only the structured content.** The doc comment says
  "Convert the `structured_content` part of response into a certain type" (line 4365), but without
  structured content the function decodes the first text block (H54) or `null` (H56) (DR5;
  `CallToolResult.into_typed`).

- **H58: result constructors leave the 2026-07-28 caching fields absent.** `with_all_items` (the
  `paginated_result!` body, `model.rs` lines 1947–1956, generated for `ListResourcesResult`,
  `ListResourceTemplatesResult` and `ListPromptsResult`, and, found in the cycle of the second half
  of `model.rs` (MHR4, decision MHS2), for `ListToolsResult` and `ListSkillsResult`, invocation
  lines 4398–4402 and 4753–4755) and `ReadResourceResult::new` (lines 2099–2107) set `result_type`
  to `Some(ResultType::COMPLETE)`, as the `result_type` field docs announce (lines 1903–1910,
  2061–2068), but set `ttl_ms` and `cache_scope` (and `meta`; for the paginated results also
  `next_cursor`) to `None`, although their field docs (lines 1919–1921 and 1928–1930;
  `ReadResourceResult`, lines 2073–2075 and 2082–2084) call them "Required by spec version
  2026-07-28, but optional here to maintain compatibility with older spec versions". The
  `ServerHandler` dispatch compensates: before answering a peer on 2026-07-28 or later it calls
  `ServerResult::fill_missing_cache_hints` (lines 5085–5140; its only caller, `handler/server.rs`
  lines 315–321), which fills missing hints with `ttlMs: 0` and `cacheScope: "private"` on these six
  result types (and on `GetSkillResult`; MHR3). A result that does not pass through it omits
  `ttlMs`/`cacheScope` on the wire: one returned by a custom `Service<RoleServer>`, one serialized
  directly, and the `prompts/list` and `tools/list` answers of the SDK's own
  `rmcp::handler::server::router::Router`, which answers these requests itself with
  `ListPromptsResult { prompts, ..Default::default() }` and `ListToolsResult { tools,
  ..Default::default() }` (`handler/server/router.rs` lines 142–148 and 119–124; the `tools/list`
  case recorded as MHR4) (decisions RPS3, RPS7, MHS2). By default (`ClientCacheConfig` `default_ttl`
  zero, `service/client/cache.rs`) the rmcp client does not cache such a result; it treats an absent
  `cacheScope` as private (`service/client/cache.rs` lines 274–278), but a client that applies the
  model's wire default for an absent `cacheScope` (`Public`, `model.rs` lines 1845–1847) and a
  positive default TTL may share such a result across users; the compensated answer (`ttlMs: 0`,
  `cacheScope: "private"`, lines 5138–5139) is never shared. The `Default` of the five paginated
  results (lines 1940–1944) is `with_all_items` of an empty vector and inherits it (RPR4;
  `ListResourcesResult.with_all_items`, `ListResourceTemplatesResult.with_all_items`,
  `ListPromptsResult.with_all_items`, `ReadResourceResult.new`, the three
  `Insts.CoreDefaultDefault.default`; RP tests `rp20_paginated_results`, `rp20_read_resource`; MHR4:
  `ListToolsResult.with_all_items`, `ListSkillsResult.with_all_items`, their
  `Insts.CoreDefaultDefault.default` and
  `ServerResult.fill_missing_cache_hints_listToolsResult_default`; MH test `mh21_paginated_results`;
  the two `Router` answers (decision RTD11): RT01 `Theorems.router.list_tools_result` and RT02
  `Theorems.router.list_prompts_result`, internal, the values of the helpers that translation patch
  24 extracts from the two arms, that the `Router` returns them being the patch's argument; patch-02
  tests `rt_list_tools_result_unstripped` and `rt_list_prompts_result_unstripped`).
- **H59: `SubscriptionsListenResultMeta::subscription_id` conflates an absent and an invalid id.**
  `subscription_id` (lines 2493–2497) returns `None` both when the key
  `"io.modelcontextprotocol/subscriptionId"` is absent and when its value does not decode as a
  `RequestId` (`RequestId::deserialize(value).ok()`): `null`, booleans, arrays, objects, a `PosInt`
  above `i64::MAX`, a non-integral float or one of magnitude `≥ 2^53` give `None`, while an integral
  float below `2^53` gives `Number` and a JSON string gives `String` (`"7"` is `String("7")`, not
  `Number(7)`); the doc's condition "if the metadata remains valid" (line 2492) covers the `None`,
  so the complaint is only that the two cases look the same. From outside the crate both states
  arise only after mutation through the public `DerefMut` (H61): the field is private and `new`,
  `set_subscription_id` and the custom `Deserialize` keep a decodable id; the rmcp client then fails
  closed (a `None` id is a mismatch, `UnexpectedResponse`; `service/client.rs`) (RPR8;
  `SubscriptionsListenResultMeta.subscription_id` with `_fail_key`, `_fail_value` and
  `subscription_id_of_keys_fit`; RP test `rp20_subscriptions_listen_result_meta`).
- **H60: `SubscriptionsListenResult::complete` omits the server information.** `complete(id)` (lines
  2591–2593) is `new(SubscriptionsListenResultMeta::new(id))`: result type `COMPLETE` and a meta
  holding only the subscription id, although the `JsonSchema` of the meta (lines 2558–2561, the text
  at line 2559) says of the server-info key "Identifies the server software producing the response.
  Servers SHOULD include this field on every response unless specifically configured not to do so.";
  `SubscriptionsListenResult::new` (lines 2583–2588) takes any meta unchanged, with no check that it
  holds a decodable id (RPR10; `SubscriptionsListenResult.complete`, `new`, `complete_eq_new`,
  `subscription_id_meta_complete`; RP test `rp20_subscriptions_listen_result`). The SDK's server
  handler adds the server information right after `complete` (`handler/server.rs` lines 209–213),
  and the SDK's `Router` passes `subscriptions/listen` on to the handler (`handler/server/router.rs`
  line 149), so every SDK path adds it; only a custom `Service` that returns `complete(id)` directly
  (as upstream's test server, `tests/test_subscriptions.rs` line 296) lacks it.
- **H61: the public `DerefMut` of `SubscriptionsListenResultMeta` can break its invariant.** The
  custom `Deserialize` (lines 2518–2530) accepts a map only if the subscription-id key is present
  and its value decodes as a `RequestId`, and `new`/`set_subscription_id` establish that; but the
  public `DerefMut` to `MetaObject` (lines 2540–2544) lets a caller remove the key or overwrite it
  with a value that does not decode as a `RequestId`, after which `subscription_id()` is `None` and
  the value no longer deserializes from its own serialization (RPR11; the `Deref`/`DerefMut` impls
  are not targets, decision RPD2, so no Lean statement covers it).
- **H62: `ElicitResult::with_content` stores the content whatever the action.** `with_content`
  (lines 4103–4106) sets `content` to `Some(content)` for every action, so
  `ElicitResult::new(Decline).with_content(v)` carries content, against the field doc (lines
  4081–4083: "The actual data provided by the user, if they accepted the request. … Only present
  when action is Accept."); the type does not keep its documented invariant (compare H61). A server
  or agent that reads `content` without checking `action` could act on data from a declined or
  cancelled elicitation, and a client host that attaches content unconditionally sends data the user
  declined; the SDK's typed `Peer::elicit` checks the action before reading the content (through
  `elicit_with_timeout`, `service/server.rs` lines 1179, 1282–1295) (MHR7; `ElicitResult.new`,
  `ElicitResult.with_content`, `with_content_with_content`; MH test `mh21_elicit_result`).
- **H63: `ClientRequest::method` returns a custom request's method verbatim.** For a typed variant
  `method` (lines 4931–4956) returns the literal of its marker type, for `CustomRequest(c)` the
  stored `c.method` unchanged (line 4954): any UTF-8, `""`, surrounding whitespace, control
  characters, newlines and standard names included. As `ClientRequest` deserializes untagged (lines
  4875–4876; not covered), a request named `"tools/call"` whose params do not deserialize as
  `CallToolRequestParams` becomes `CustomRequest`, and `method()` still returns `"tools/call"`: a
  gateway or middleware that authorises or logs by `method()` cannot tell it from the typed request
  (dispatched to `call_tool`; the custom one goes to `on_custom_request`, `handler/server.rs` lines
  254–257), and a log or policy keyed on `method()` is exposed to control characters and newlines.
  No SDK code calls `method()` (MHR1; `ClientRequest.method`, `method_fail`, `method_customRequest`;
  MH test `mh21_client_request_method`).
- **H64: `UpdateTaskParams::new` does not check the response keys.** `new` (lines 4640–4646) stores
  `input_responses` unchanged (any map, `{}` included), although the field doc (lines 4633–4635)
  says "Each key MUST correspond to a currently-outstanding `inputRequests` key"; the constructor
  has no access to the outstanding requests, so the receiving server must reject responses to
  requests it did not make (not covered) (MHR8; `UpdateTaskParams.new`, `new_fail`; MH test
  `mh21_task_params`).
- **H65: `Annotations::with_priority` stores any priority unchecked, and a received one is not
  range-checked either.** `with_priority` (`model/annotated.rs` lines 53–56) sets `priority` to
  `Some(priority)` for every `f32`: NaN, `±inf` and values outside `0.0..=1.0` are stored, where
  `for_resource` (lines 36–46, the `assert!` at lines 37–40, documented at 33–35; not a target,
  AND2) panics; `-0.0` is accepted by both. The SDK's generated schema
  (`crates/rmcp/tests/test_message_schema/server_json_rpc_message_schema_current.json`,
  `Annotations.priority`, lines 59–65) states no bound; the inclusive bound `0` to `1` comes from
  the MCP specification, of which no copy is pinned in this repository. On the receive side rmcp
  accepts unchecked any JSON number that serde_json reads as a finite `f64`
  (`json_float::option_f32`, `serde_impl.rs` lines 38–43, no range check) and narrows it with `value
  as f32` (line 42), so an `f64` of magnitude at least `2^128 − 2^103` (about `3.4028236e38`, the
  midpoint between `f32::MAX` and `2^128`), e.g. `{"priority": 1e39}`, becomes `Some(±inf)`,
  although the doc comment of `json_float` (lines 11–13) says its deserializers reject infinities
  (ANR2). Numbers far beyond `f64` are rejected: in the translated configuration (serde_json 1.0.158
  without `arbitrary_precision`) by serde_json's parser (`de.rs` lines 639–672, not correctly
  rounded near `f64::MAX`), and with `arbitrary_precision`, which Cargo turns on in rmcp whenever
  any crate of the build enables it (rmcp's own test build does, through its dev-dependencies), by
  `to_f64` (`serde_impl.rs` lines 18–24); near `f64::MAX` the two configurations differ. A received
  priority is never NaN (JSON has none). The builder gives a malicious server no new capability (it
  can send any JSON); it matters for an honest server that passes a computed value unchecked, and
  for a host that ranks context by priority, which must clamp it (which also maps `±inf` to the
  bounds; unclamped arithmetic can turn an infinite priority into NaN, e.g. `inf - inf`) or ignore
  it: a server can claim e.g. `2.0` or `-1.0` to push its content ahead of (or behind) others (ANR1,
  the receive side also ANR2; `Annotations.with_priority`, `with_priority_with_priority`,
  `with_priority_default`, whole-value equality under the float rule; patch 02 `an_with_priority`,
  each of these values with its bits kept). Rust evidence only: the `for_resource` comparison, the
  bound and the receive side (the sources above; upstream tests `decimal_narrows_to_the_nearest_f32`
  and `fields_reject_anything_but_a_finite_number` of `serde_impl.rs`, which build with
  `arbitrary_precision` on, so no repository test covers the parser branch of the translated
  configuration or `1e39` read as `inf`; probes outside the repository corroborate; vectors
  deferred, decision ANS3).
- **H66: outside the years `0..=9999`, `Annotations::with_timestamp` writes a signed year, which is
  not RFC 3339.** `with_timestamp` (lines 59–62) stores `timestamp.to_rfc3339()`, chrono's
  `write_rfc3339` with `SecondsFormat::AutoSi` and `use_z = false`
  (`chrono-0.4.46/src/datetime/mod.rs` line 639): the offset is always `+00:00`, never `Z`
  (`format/formatting.rs` lines 559–565; valid RFC 3339, §5.6, and not part of the bug: the spec
  owner confirmed on 2026-12-06 that it is descriptive only); 0, 3, 6 or 9 fraction digits, the
  fewest exact (lines 546–555); a leap second as second `60` (lines 528–539; also at an instant that
  is not a leap second, a recorded behaviour under ANR4 and not part of H66, see "Recorded
  behaviours, not bugs", `model/annotated.rs`); and a year outside `0..=9999` with a sign and at
  least four digits (`{year:+05}`, lines 513–520; `+10000-01-01T00:00:00+00:00`,
  `-0001-12-31T23:59:59+00:00`), which is not RFC 3339 (§5.6, `date-fullyear = 4DIGIT`) and which
  chrono's own `DateTime::parse_from_rfc3339` (`datetime/mod.rs` lines 1071–1073) rejects: it reads
  the year as exactly four ASCII digits (`format/parse.rs` lines 197–204, 262–267). The method docs
  say "serialized as RFC 3339" (`annotated.rs` lines 58 and 64), as does chrono's doc of
  `to_rfc3339` (line 631); chrono's own extreme values reach the non-RFC form:
  `DateTime::<Utc>::MIN_UTC` gives `-262143-01-01T00:00:00+00:00` and `MAX_UTC`
  `+262142-12-31T23:59:59.999999999+00:00`, both rejected by `parse_from_rfc3339`. The timestamp may
  be influenced by a third party, e.g. a file modification time converted by chrono's
  `From<SystemTime> for DateTime<Utc>` (`datetime/mod.rs` lines 1920–1932), which gives any instant
  in chrono's range; an extreme one yields a `lastModified` that strict non-rmcp peers may reject
  (possibly the whole message or resource list) and lenient ones may misread (rmcp itself keeps
  `lastModified` verbatim), and freshness-based ranking or caching can be misled.
  `with_timestamp_now` cannot reach these years with a sane clock, and no SDK code other than it
  (line 66) calls `with_timestamp` (ANR4; `Annotations.with_timestamp`, internal, states only that
  the field becomes `Some` of `ExtModel.rfc3339` of the timestamp at the offset `0`). Rust evidence
  only: the text, as `ExtModel.rfc3339` is opaque and no statement states a law of it (AND7); patch
  02 `an_with_timestamp` (all texts listed, the signed years `+10000` and `-0001` included; no
  patch-02 test of `MIN_UTC` or `MAX_UTC`, decision ANS3), the chrono sources above and probes
  outside the repository (the `MIN_UTC`/`MAX_UTC` texts and the rejection of each signed-year text).

- **H67: `validate_tool_name` counts bytes, but its message says "characters".** The length check of
  `validate_tool_name` (`handler/server/tool_name_validation.rs` lines 36–44) is `name.len() > 128`,
  a byte count (`str::len`), while the message reads "Tool name exceeds maximum length of 128
  characters (current: n)" with the byte count: 65 `é` (65 characters, 130 bytes) give "Tool name
  exceeds maximum length of 128 characters (current: 130)". Validity is unaffected: a valid name is
  ASCII, where bytes and characters coincide. Agent safety: a developer or agent reading the log may
  shorten the name by the wrong amount; no security effect (HSR1; HS02
  `Theorems.tool_name_validation.validate_tool_name`, internal; patch-02 test
  `hs_validate_tool_name_length`).
- **H68: the second length check of `validate_tool_name` is dead code.** The check at lines 98–105
  (`name.is_empty() || name.len() > 128`, message "Tool name length must be between 1 and 128
  characters") is reached only for a non-empty name of at most 128 bytes, as lines 32–44 return
  first, so it never fires and its message is never produced. Agent safety: a reviewer may count it
  as a second guard; it guards nothing (HSR2; HS02
  `Theorems.tool_name_validation.validate_tool_name`: no case produces that message).
- **H69: the comment calls spaces and commas warnings, but a name with one is invalid.** The comment
  at line 46 says the space and comma checks (lines 47–53) are "warnings, not validation failures",
  but both characters are outside the allowed set (lines 72–75), so the character check (lines
  70–96) makes such a name invalid, with both the specific warning and the invalid-characters
  warning. Agent safety: none beyond the misleading comment (HSR3; HS01
  `Theorems.tool_name_validation.validate_and_warn_tool_name` through
  `Defs.Handler.isValidToolName`, HS02 `Theorems.tool_name_validation.validate_tool_name`; patch-02
  test `hs_validate_tool_name_warnings`).
- **H70: invalid tool names are registered and listed, and a later route silently replaces an
  earlier one of the same name.** The only caller of `validate_and_warn_tool_name`,
  `ToolRouter::add_route` (`handler/server/router/tool.rs` lines 436–440, also reached through
  `merge`, lines 442–447), ignores its result. This is the stated intent (the module doc states the
  rules as SHOULD, `tool_name_validation.rs` lines 3 and 7, and the warning says "Tool registration
  will proceed, but this may cause compatibility issues.", line 116), so invalid names (`""`, `"bad
  name"`, a 200-byte name, the Cyrillic look-alike `"t\u{43e}\u{43e}l"`) are registered and listed
  (a scratch probe of spec round 1). `add_route` stores the route with `HashMap::insert` (line 439),
  so a later route with the same name silently replaces an earlier one, and `merge` lets a later
  tool shadow an earlier one: a later route whose valid name equals an existing one replaces it with
  no log line about the replacement (a valid name is logged at all only if it starts or ends with a
  dash or a dot, lines 56–68), so a server that merges routers or registers tools from another
  source can have a trusted tool shadowed silently. Agent safety: a host or LLM agent cannot rely on
  listed tool names conforming to the SEP; look-alike names reach the client, and for invalid names
  only a `WARN` log line records them (HSR4; HS01
  `Theorems.tool_name_validation.validate_and_warn_tool_name` states validity only; since decision
  TRRD16, TRR03 `Theorems.tool.ToolRouter.add_route` and TRR04 `Theorems.tool.ToolRouter.merge`
  state the route stored under its `attr.name`, replacing a route of an equal key, about the copy
  with translation patch 25; patch-02 tests `trr_add_route_keys_by_name_and_replaces`,
  `trr_merge_unions_and_replaces`). For prompts: H90.
- **H71: the unsupported-protocol-version error echoes the requested version verbatim.**
  `ErrorData::unsupported_protocol_version` (`model.rs` lines 691–704) puts `{"requested":
  requested, "supported": [..]}` into the error data, the requested version string unchanged
  (`{"requested": "x \"y\"", …}`, patch-02 test `hs_unsupported_protocol_version`); through
  `negotiate_protocol_version` (`service/server.rs` lines 496–499) it is the client's
  `protocolVersion`, any string. Agent safety: error data shown to an LLM by a gateway carries
  client-chosen text labelled as server data (HSR6; HS05
  `Theorems.model.ErrorData.unsupported_protocol_version`, internal, states the code and the message
  and names the data only as the opaque `ExtModel.unsupportedProtocolVersionData`, no-content rule
  HSD3, so the echo rests on Rust evidence only).
- **H72: a tool-argument deserialization error comes back as tool output that quotes the argument.**
  `into_tool_argument_error` (`handler/server/router/tool.rs` lines 146–156) turns an
  `INVALID_PARAMS` error whose message starts with `"failed to deserialize parameters:"` into an
  `isError: true` tool result whose text is the message (line 152). The message is built from
  serde's error (`handler/server/tool.rs` lines 26–34 and 239–250), which quotes the offending
  argument value (`invalid type: string "<instruction-like text>", expected u32`, a scratch probe of
  spec round 1; neutral placeholder, decision HSS6); the error's `data` is dropped; an error of this
  form returned by tool code is converted too. The conversion itself is intended (upstream test
  `test_argument_deserialization_error_returns_tool_error_result`, `router/tool.rs` lines 649–693,
  at 679, 683, 691–692). Agent safety: text chosen by the argument's author (an LLM, possibly
  steered by injected content) comes back as tool output (HSR7; HS15
  `Theorems.tool.into_tool_argument_error`, internal, under premise (M); patch-02 test
  `hs_into_tool_argument_error`).
- **H73: the error branch of `IntoCallToolResult for Result<T, E>` marks a result as an error and
  turns an input request or a task into an internal error.** In the `Err` branch
  (`handler/server/tool.rs` lines 125–146) a complete result gets `is_error = Some(true)` (line 131,
  overwriting `Some(false)`), and an input-required or task response becomes an internal error
  (`-32603`, lines 134–141) with the payload dropped; the `Ok` branch is passed through unchanged
  (an `Ok(CallToolResult::error(..))` stays an error). Agent safety: the LLM sees a failure or a
  generic internal error instead of a request for input or a task handle (HSR8; HS10
  `Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`
  with `_ok` and `_fail`; patch-02 test `hs_into_call_tool_result_result`).
- **H74: client-chosen version strings and tool names reach the log without escaping by rmcp.** rmcp
  hands the client-chosen version string to `tracing` as a `Display` field (`client_requested =
  %..`; `Display for ProtocolVersion`, `model.rs` lines 162–166, writes the text as it is) at
  `DEBUG` on every fallback and at `WARN` on rejection, without escaping it (`service/server.rs`
  lines 492–495 and 503–507; patched lines 505–524, hunk S1 of translation patch 22); what the log
  shows depends on the subscriber. A client alone reaches the `DEBUG` event (lines 503–507) with any
  version for which step 1 is not taken while a fallback exists (lines 486–490), and stateless HTTP
  re-runs the negotiation on every request (the comment at lines 501–502); the `WARN` event (lines
  492–495) needs a server with no handshake version, neither its preferred fallback nor a listed
  one. Second route (filed under the same finding by the spec owner): `issue_tool_name_warning`
  (`tool_name_validation.rs` lines 110–121) formats, with `{}`, the tool name (line 112) and each
  warning (line 114; the offending characters, lines 84–89) into its `WARN` messages, so a tool name
  from an untrusted source (for example a proxy or gateway that re-registers the tools of an
  upstream server through `ToolRouter::add_route`, H70) hands its text to the log pipeline without
  escaping by rmcp. Mitigation on the SDK side, noted for the owner: rmcp could log the version with
  `?` (the derived `Debug`, `model.rs` line 152) and format the tool name and the warnings with
  `{:?}` (`tool_name_validation.rs` lines 112 and 114); escaping does not neutralise
  instruction-like printable text. Agent safety: client-chosen version
  strings, and tool names from an untrusted source, reach the server's log pipeline without escaping
  by rmcp; an operator or LLM agent reading these logs may be shown that text. Subscriber side
  (`tracing-subscriber` 0.3.23, read 2026-12-08): the default `fmt` formatter writes ANSI escape
  sequences in the named field `client_requested` unescaped (`src/fmt/format/mod.rs` lines
  1332–1338; the earlier fix tokio-rs/tracing#3368, advisory RUSTSEC-2025-0055, does not cover that
  field); escaping them in field values is proposed in pull request tokio-rs/tracing#3619, open on
  2026-12-08 (HSS9). No statement: the `tracing` events are `ok ()`
  in the model (HSD6) (HSR9). A further note on this finding is kept privately, by human decision of
  2026-12-08 (HSS5).
- **H75: the invalid-characters warning of `validate_tool_name` varies between calls.** The warning
  lists the invalid characters in the iteration order of a `HashSet` built with a fresh
  `RandomState` (lines 71, 77–89), so its text for the same name can differ from call to call; the
  model has one opaque text per name (`ExtModel.toolNameInvalidCharsMessage`, HSD8). No agent-safety
  effect is recorded (HSR10; no statement relates two warnings).
- **H76: "has the handshake" in the negotiation is a byte comparison, and the list is matched by
  text.** IR1 applied to `negotiate_protocol_version`: `has_initialize` (`model.rs` lines 230–232)
  compares the UTF-8 bytes with `"2026-07-28"`, so the negotiation (`service/server.rs` lines 483
  and 486) echoes `""`, `"1.0"` and any string below it when listed, and never `"2026-07-28-draft"`
  or `"draft"`; list membership is by text (a borrowed and an owned version with the same text
  match), and of equal newest texts `newest_version_with_initialize` (lines 512–518, `max_by`)
  returns the later in the list. No agent-safety effect is recorded (HSR11; HS04
  `Theorems.server.negotiate_protocol_version`, HS04b
  `Theorems.server.newest_version_with_initialize`, HS04c
  `Theorems.server.newest_index_with_initialize`; patch-02 test
  `hs_negotiate_echoes_client_version`).
- **H77: every `EventId` parse error is reported as `InvalidIndex`.** `<EventId as
  FromStr>::from_str` (`transport/streamable_http_server/session/local.rs` lines 212–230) maps a
  failed parse of the request id after the first `/` to `EventIdParseError::InvalidIndex` (line 217,
  `.map_err(EventIdParseError::InvalidIndex)`), as it does for the index (lines 216 and 223); the
  variants `InvalidNumericRequestId` ("Invalid numeric request id"), `InvalidRequestIdType` and
  `MissingRequestId` (lines 201–210) are built by no code path, so `1/x` is reported as "Invalid
  index: invalid digit found in string". Agent safety: none beyond the misleading diagnosis; an
  operator or agent reading the error looks at the wrong half of the event id (TRSR-A1; TR08
  `Theorems.local.EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str`, top-level, whose
  case `.Err _ => False` states that no other variant occurs, with `Defs.TransportServer.eventIdOf`;
  patch-02 test `tr_event_id_parse_and_error_variants`).
- **H78: `extract_scope_from_header` takes the first `scope=` substring anywhere in the header.**
  `extract_scope_from_header` (`transport/common/http_header.rs` lines 50–73) lowercases the whole
  `WWW-Authenticate` value and takes the first occurrence of `scope=` (line 54, `find`), wherever it
  is: inside another parameter's name (`Bearer xscope=evil, scope=read` gives `evil`; likewise
  `foo_scope=`) or inside another parameter's quoted value (`Bearer realm="no scope=x",
  scope="read"` gives `x"`: the realm's closing quote is part of the unquoted value, which runs to
  the next `,`, `;` or white space); a first `scope=` with an empty unquoted value gives `None` even
  if a later one has a value. This is not the auth-param parsing of RFC 6750 §3 (RFC 9110 §11.2,
  `auth-param = token BWS "=" BWS ( token / quoted-string )`). The value becomes the
  `required_scope` of `InsufficientScopeError` (`common/reqwest/streamable_http_client.rs` lines
  179–183 and 320–324, `common/unix_socket.rs` lines 283–287 and 559–563), which
  `get_required_scope` (TR37) returns and `can_upgrade` (TR36) tests. Agent safety: text that a
  third party can influence in the header (a realm or another parameter's value) could choose the
  scope the client requests; the authorization server still decides what to grant (TRSR-A3; TR02
  `Theorems.http_header.extract_scope_from_header`, internal, under its UTF-8 premise, with
  `Defs.HttpHeader.extractScope`; patch-02 tests `tr_extract_scope_from_header_cases` (with `Bearer
  xscope=abc`), `tr_extract_scope_first_key_first_quote_unicode_space`,
  `tr_extract_scope_boundaries`; no Rust test covers `realm="no scope=x"` giving `x"`). The SDK
  never feeds `get_required_scope` into an upgrade on its own: an application must call
  `request_scope_upgrade` (`transport/auth.rs` lines 2279–2298, gated by `auto_upgrade` and
  `max_upgrade_attempts`), and the authorization server and the user decide; an agent host that
  approves consent automatically widens the impact.
- **H79: a quoted scope is not unescaped.** In the quoted form `extract_scope_from_header` returns
  the text up to the next `"` (lines 58–61) and does not handle the quoted-pair `\` of an RFC 9110
  quoted-string (§5.6.4): `scope="a\"b"` gives `a\`, and the rest of the value is lost. TRSR-A4 also
  records that `scope=""` gives `Some("")` while an empty unquoted value gives `None`, and that the
  value keeps its case while the key is matched case-insensitively. Agent safety: a scope with an
  escaped quote is cut short, so the client requests another scope than the one the server named;
  the server still decides what to grant (TRSR-A4; TR02
  `Theorems.http_header.extract_scope_from_header`, as for H78; patch-02 test
  `tr_extract_scope_boundaries`, whose case `scope="a\"b"` gives `a\`).
- **H80: the unsupported-version 400 response echoes the client's header text verbatim, with no
  `Content-Type`.** `validate_protocol_version_header` (`transport/streamable_http_server/tower.rs`
  lines 434–467) answers an `MCP-Protocol-Version` value that is not a known version (unless
  `allow_unknown` is set) with `400 Bad Request` and the body `Bad Request: Unsupported
  MCP-Protocol-Version: {version_str}` (lines 454–463, the `format!` at 457–459): the client's
  header text unchanged, any valid header text (visible ASCII, space or tab, such as HTML markup),
  with no length bound of its own; neither 400 response sets a `Content-Type` (lines 440–448 and
  454–463 set only the status and the body). The same pattern as H71. Agent safety: client-chosen
  text comes back labelled as a server error, with no declared media type; a gateway or log that
  shows the body to an operator or LLM shows client text as server text (TRSR-A9; TR14
  `Theorems.tower.validate_protocol_version_header`, internal, with
  `Defs.Tower.protocolVersionRejection`, the echoed text passed to the opaque `ExtModel.textBody`
  (no-content rule, TRD2), and `Defs.Tower.badRequestHead`, the default head with no header, and
  `validate_protocol_version_header_fail`; patch-02 tests
  `tr_validate_protocol_version_header_echo_verbatim`, `_echo_keeps_case`, `_echo_long_version`).
- **H81: `ExponentialBackoff::retry` resets the delay to the base after `2^32` attempts.**
  `<ExponentialBackoff as SseRetryPolicy>::retry` (`transport/common/client_side_sse.rs` lines
  229–247) computes the multiplier as `2u32.saturating_pow(current_times as u32)` (line 240). The
  cast keeps the low 32 bits of the `usize`, so on the 64-bit target, with no attempt limit (the
  `Default`, TR33), the multiplier is `u32::MAX` for the attempts 32 to `2^32 − 1` and falls back to
  `1` at `current_times = 2^32`: when `max_delay` is unset or exceeds the base, the delay drops from
  its saturated value (or from `max_delay`) to the base duration (with `max_delay` at most the base,
  the delay is `max_delay` throughout), contrary to the comment of lines 236–239 ("so the delay
  stays monotonic and panic-free"); upstream's test
  `exponential_backoff_saturates_at_high_retry_counts` (lines 810–835) checks the attempts 31, 32,
  63, 64 and 100 only. Reaching it takes `2^32` attempts, far beyond a real retry sequence. Agent
  safety: none in practice (TRSR-B1; TR31
  `Theorems.client_side_sse.ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry`,
  top-level, with `Defs.TransportClient.backoffMultiplier` and `backoffDelayNanos`; Rust evidence
  for the cast: the Rust reference, "Numeric cast"; no Rust test calls `retry` with a
  `current_times` of at least `2^32`; a direct test is cheap, as `retry` only computes a `Duration`:
  a reviewer's scratch run with rustc on a 64-bit target gave 4294967295 s, 1 s and 2 s for
  `retry(2^32 − 1)`, `retry(2^32)` and `retry(2^32 + 1)` with a base of 1 s and no `max_delay`; a
  patch-02 test `tr_exponential_backoff_resets_after_two_pow_32` is proposed for the next
  regeneration of patch 02).
- **H82: an allowlist entry whose port is not a `u16` admits that host or origin on every port.**
  `parse_allowed_authority` (`transport/streamable_http_server/tower.rs` lines 1087–1098) parses an
  entry of `allowed_hosts` with `http::uri::Authority::try_from` and keeps `authority.port_u16()`
  (lines 1093–1094); `host_is_allowed` (lines 1100–1115) admits a host of any port for an entry
  without port (lines 1110–1113, `None => true`). In http 1.6.0, `Authority::try_from` does not
  check the port range (`validate_authority_bytes`, `src/uri/authority.rs` around line 494, has no
  such check), and `port()` is `Port::from_str(..).ok()` (`src/uri/authority.rs` lines 179–184),
  where `Port::from_str` is `parse::<u16>` (`src/uri/port.rs` lines 37–43), so `port_u16()` (lines
  196–198) is `None` for a port that is not a `u16`: out of range, empty or not decimal. An entry
  such as `localhost:99999`, `localhost:` or `localhost:-1` therefore parses as `localhost` with no
  port and admits `localhost` on every port; a reviewer's offline probe with http =1.6.0 found that
  `localhost:99999`, `localhost:65536`, `localhost:`, `localhost:-1`, `localhost:0x50` and
  `[::1]:99999` all parse with `port_u16() = None`, while `localhost:+80` and `localhost:080` give
  `Some(80)`. The same holds for `allowed_origins` (decision TRD25): `parse_allowed_origin` (lines
  1183–1208) reads an entry with `parse_origin_value` (lines 1127–1143), which parses it with
  `http::Uri::try_from` (line 1135) and keeps `authority.port_u16()` (line 1141); an entry such as
  `http://localhost:99999` parses with no port, so its port is `AllowedPort::Unspecified` (line
  1205), which matches every port (`AllowedPort::matches`, lines 1164–1170); the probe found that
  `http://localhost:65536` and `https://example.com:70000` also give no port. The field's
  documentation says that an explicit port matches only that port (lines 260–266), and the startup
  warning `warn_on_portless_allowed_origins` (lines 1232–1246, called at line 1559) calls such an
  entry one without a port. The proofs cover what follows from the parse: TR22 and TR23, and
  TR24–TR26 for origins, were stated for every outcome of the parsers, all opaque then (TRD3,
  TRD9), so an entry that parses with no port admits its host, or its origin, on every port; that
  `http` gives this outcome for these entries is not proved and rests on the http source and the
  probe (the model of `Authority` is exact since 2026-12-17, HVD3, HVD6, but no statement about
  these entries is proved from it; `Uri` stays opaque).
  Impact: low; it needs a mistyped entry, and for an origin the warning names the entry as portless.
  Agent safety: a mistyped port widens an origin allowlist entry to pages served from every port of
  that host (for example by another local service an agent's browser can open), and a `Host` entry
  to every port named in the `Host` header; the host, and for an origin the scheme, must still match
  (TRD22, TRD25; TR22 `Theorems.tower.parse_allowed_authority`, TR23
  `Theorems.tower.host_is_allowed`, TR24 `Theorems.tower.parse_origin_value`, TR25
  `Theorems.tower.parse_allowed_origin`, TR26 `Theorems.tower.origin_is_allowed`, internal, with
  `Defs.Tower.allowedAuthority`, `authorityAdmits`, `originValue?`, `allowedOrigin?` and
  `originAdmits`).
- **H83: the `Router` bypasses `ServerHandler`'s request and response steps.** The routed
  `tools/call` and `prompts/get` arms of `Router::handle_request` (`handler/server/router.rs` lines
  99–118 and 126–141) return `Ok(ServerResult::from(result))` for a routed item, and its
  `tools/list` and `prompts/list` arms (lines 119–125 and 142–148) answer with the `Router`'s own
  lists, without going through `ServerHandler`'s `handle_request`, so none of its steps runs for
  them: the `_meta` protocol-version check (`handler/server.rs` lines 95–102) and the
  required-metadata check (115–131), where the handler answers -32022 or -32602; the SEP-2663 task
  gate of `tools/call` (234–247), where a `CallToolResponse::Task` for a request that did not
  declare the tasks capability becomes -32021 (the routed arm, `router.rs` lines 99–112, returns
  `ServerResult::from(result)`, which maps `Task` to `CreateTaskResult`, `model/mrtr.rs` lines
  127–135); the `InputRequiredResult` gate (308–313), where the handler answers -32600
  ("InputRequiredResult requires negotiated protocol version 2026-07-28 or newer"); the legacy strip
  (320), so `"resultType": "complete"` is kept for a peer on 2025-11-25 or older and for a peer with
  no version (the list answers pinned by the RT tests at the `handle_request` level; the routed
  calls observed after an `initialize` on 2025-11-25; the rest from reading); and, for
  `prompts/get`, the `RESOURCE_NOT_FOUND` mapping (328–332; for `tools/call` the handler itself
  returns an error of `call_tool` early at line 238, before the mapping, so the two paths do not
  differ there; H86). Observed in reviewers' scratch sessions (a real `serve_server` session over an
  in-memory duplex stream, and a `handle_request`-level probe), not in a repository test: after an
  `initialize` on 2025-11-25 the routed `tools/call` and `prompts/get` answer with
  `"resultType":"complete"`, as do the two list requests, also on each older version; a routed
  tool's `InputRequiredResult` reaches a peer on 2025-11-25 as
  `{"requestState":"s","resultType":"input_required"}`; a routed task result reaches a peer that
  declared no tasks capability (on 2025-11-25 after `initialize`, and in an inline 2026-07-28
  session whose `_meta` declares no tasks) as `{"resultType":"task",…}` / `Ok(CreateTaskResult)`; in
  an inline session opened on 2026-07-28 the list requests with no `_meta`, with `_meta` lacking
  `clientCapabilities`, or with `_meta` naming `1999-01-01` succeed (the list part also pinned at
  the `handle_request` level by the RT tests), as do routed `tools/call` and `prompts/get` without
  `_meta`. The rest from reading. The `Router` is reached through `serve_server` or `serve_directly`
  over a transport other than the SDK's streamable HTTP server, which cannot serve it
  (`StreamableHttpService` requires `S: ServerHandler`, `transport/streamable_http_server/tower.rs`
  lines 1495–1498 and 1549–1551, which `Router<S>` does not implement; RTD3 item 4). The missing
  cache hints of the two list answers for a 2026-07-28 peer are part of H58. Impact: medium; results
  reach peers that cannot interpret them. Agent safety: a host or agent could read a non-final
  result (a task, an input request) as final; and a routed tool or prompt runs, side effects
  included, for a request the handler refuses before dispatch (an unsupported `_meta` version,
  missing required metadata; `handler/server.rs` lines 95–131, before the dispatch at 134), though
  the same client could send conforming `_meta` (RTD3 items 1 and 5–8 and the `resultType` half of
  RTSR-1, the candidate finding RPS8; decisions RTD5, RTD11; no statement about the `Router`
  methods, which are not targets: RT01 `Theorems.router.list_tools_result` and RT02
  `Theorems.router.list_prompts_result`, internal, state only the values of the two list answers as
  the helpers of translation patch 24, not that the `Router` returns them; patch-02 tests
  `rt_list_tools_result_unstripped` and `rt_list_prompts_result_unstripped` (the list answers
  through `Router::handle_request`, the inline contexts the handler rejects included) and
  `rt_handler_without_router_strips_for_legacy_peer` (the handler alone strips, fills and rejects);
  no repository test covers the routed `tools/call` and `prompts/get`).
- **H84: a repeated `initialize` stores the client's requested protocol version as peer info,
  unnegotiated and unchecked.** In a `serve_server` session a second `initialize` request reaches
  the service (`service.rs` line 1635; `RoleServer` keeps the default
  `enforce_peer_request_association`, which returns `Ok`, lines 173–179); `Router` forwards it
  (`router.rs` line 149), and `ServerHandler`'s `handle_request` calls `initialize` with no
  handshake check (`handler/server.rs` lines 135–138), whose default stores the request's params,
  the version as sent, as peer info (line 384), and `set_peer_info` overwrites (`service.rs` lines
  1049–1051); only the first handshake is followed by the overwrite with the negotiated version
  (`service/server.rs` lines 699–710). The client is answered with the negotiated version
  (`negotiate_initialize`, `handler/server.rs` lines 427–438, the negotiation at 432–436), while the
  session keeps the requested one, any string, not checked against the supported versions. Later
  requests are handled under it: `is_2026_07_28_or_later` (`handler/server.rs` lines 88–92) selects
  the cache-hint fill or the legacy strip and also governs the `InputRequiredResult` gate (308–313)
  and the `RESOURCE_NOT_FOUND` mapping (328–332); `legacy_request` (`handler/server.rs` lines
  132–133, through `uses_legacy_lifecycle`, `service.rs` lines 201–206) gates `ping`
  (`handler/server.rs` lines 143–149), `subscriptions/listen` (178–181) and
  `subscribe`/`unsubscribe` (216–233); for non-inline sessions `client_info()` and
  `client_capabilities()` (`service.rs` lines 1267–1287) read the new params, which feeds the task
  gate of `tools/call` (`handler/server.rs` lines 235–237); and the server's own requests to the
  client, checked by `RoleServer::enforce_outbound_request` (`service/server.rs` lines 54–69, called
  at `service.rs` line 895), fail with -32600 without reaching the client once the version is
  2026-07-28 or later. Versions compare as strings (`as_str()` at `handler/server.rs` lines 92 and
  113 and in `has_initialize`, `model.rs` line 231; the derived `PartialOrd`, `model.rs` line 152,
  in `service/server.rs` line 62), so any string from `"2026-07-28"` up counts as 2026-07-28 or
  later. Not specific to `Router`; a client affects only its own session (peer info belongs to the
  session's `Peer`, `service/server.rs` line 563). Observed in a reviewer's scratch session, not in
  a repository test: cache hints filled, `ping` -32601 and `peer.list_roots()` failing with -32600
  after the second `initialize`; an `initialize` naming `1999-01-01` stored as given (legacy answers
  return, `roots/list` reaches the client); an arbitrary string (`zzz-not-a-version`) stored and
  treated as 2026-07-28 or later. The rest from reading. Impact: medium. Agent safety: an unchecked
  client string drives the later protocol gates of the session (the result shape, the
  `InputRequiredResult` and task gates, the server's own requests) (RTD3 item 9; decision RTD11; no
  statement: the default `initialize`, `set_peer_info` and the service loop are not targets; HS04
  `Theorems.server.negotiate_protocol_version` is about the version of the answer only).
- **H85: adding or removing a tool at runtime sends no `notifications/tools/list_changed`.**
  `ToolRouter::add_route` (`handler/server/router/tool.rs` lines 436–440), `merge` (442–447) and
  `remove_route` (456–458) never call the notifier; only `disable_route` (472–479) and
  `enable_route` (483–489) call `notify_if_visible` (lines 552–558), which calls the notifier that
  `bind_peer_notifier` (lines 519–529) or `Router::new` (`router.rs` lines 32–34, through
  `deferred_peer_notifier`, `router/tool.rs` lines 532–550) installs to send
  `notifications/tools/list_changed`, although `set_notifier`'s documentation says the callback is
  invoked when the visible tool list changes (`router/tool.rs` line 508). A route replaced under the
  same name (`add_route`'s `map.insert`, line 439; H70) and a tool hidden by `merge` (its
  `disabled.extend`, line 443) also change the visible list without a notification. So a client
  keeps a stale tool list after tools are added, removed, replaced or hidden at runtime, until it
  lists the tools again. Found from reading; pinned by the patch-02 tests
  `trr_add_route_keys_by_name_and_replaces`, `trr_remove_route_does_not_notify`,
  `trr_merge_unions_and_replaces` and `trr_add_and_add_assign_merge` (notifier call counts), and
  stated since decision TRRD16 (2026-12-14) about the copy with translation patch 25, whose ghost
  counter counts the notifier calls: TRR03 `Theorems.tool.ToolRouter.add_route`, TRR04
  `Theorems.tool.ToolRouter.merge`, TRR05 `Theorems.tool.ToolRouter.remove_route`, TRR15 and TRR16
  (`Add`, `AddAssign`) leave the count unchanged. Impact: low. Agent safety: a host or agent may
  offer a removed or hidden tool, miss an added one, or call a replaced one by its old description
  and schema (RTD3 item 3; decision RTD11). For prompts: a recorded behaviour (decision PRRD12, O6;
  "Recorded behaviours, not bugs").
- **H86: an error returned early inside `ServerHandler`'s `handle_request` skips the
  `RESOURCE_NOT_FOUND` mapping.** In the blanket `impl<H: ServerHandler> Service<RoleServer> for H`
  (`handler/server.rs` lines 81–82), `handle_request` computes `let result = match request {` (line
  134) directly in the async fn and then maps `RESOURCE_NOT_FOUND` (-32002) to `INVALID_PARAMS`
  (-32602) for a peer on 2026-07-28 or later (`map_err`, lines 328–332; the comment of lines
  326–327: "Peers on 2026-07-28+ get the standard INVALID_PARAMS code for resource-not-found; older
  peers keep RESOURCE_NOT_FOUND"). The public documentation of `ErrorData::resource_not_found` says
  the same with no restriction to a method (`model.rs` lines 683–684: "The server upgrades this to
  `INVALID_PARAMS` (`-32602`) for peers negotiating protocol `2026-07-28` or newer (SEP-2164)");
  upstream's tests of the mapping (`crates/rmcp/tests/test_resource_not_found_version.rs` and, over
  stateless HTTP, `stateless_handler_invalid_params_stays_in_band` in
  `crates/rmcp/tests/test_streamable_http_protocol_version.rs`, lines 496–537) send `resources/read`
  only. An error returned early from inside the `match`, with `?` or `return`, leaves the function
  before that mapping. The early exits that pass on an error of the handler are
  `self.call_tool(..).await?` (line 238), `self.list_skills(..).await?` (278) and
  `self.get_skill(..).await?` (291); the other early exits (lines 184, 206, 244, 259, 265, 271, 277,
  279, 283, 285, 293, 298, 302) return errors that the SDK builds with other codes. The arms that
  keep the handler's error as a value, such as `get_prompt` (lines 158–161) and `read_resource`
  (174–177), are mapped. So a 2026-07-28 peer receives a `RESOURCE_NOT_FOUND` (-32002) error of a
  user handler's `call_tool`, `list_skills` or `get_skill` unmapped, with the legacy code, contrary
  to the comment and to the documentation. No SDK code builds -32002 except the public constructor
  `ErrorData::resource_not_found` (`model.rs` lines 683–687): the SDK's `ToolRouter` answers a
  disabled or unknown tool with `invalid_params` (`handler/server/router/tool.rs` lines 566 and 571)
  and its `SkillCatalog` an unknown skill (`handler/server/skill_catalog.rs` line 206), so only
  errors built by user code are affected, among them a `#[tool]` function's `Err(ErrorData)`, which
  the tool router passes on unchanged (`handler/server/tool.rs` lines 119–123 and 142;
  `handler/server/router/tool.rs` lines 573–576, whose `into_tool_argument_error`, lines 146–156,
  changes only an `INVALID_PARAMS` error with the deserialization prefix). Impact: low. Agent
  safety: the client gets the legacy code for "not found" and may misclassify the error; there is no
  wrong success (decision RTD12, a reviewer finding of the records of RTD11; classified from
  reading, confirmed afterwards in reviewers' scratch probes (`serve_directly` over an in-memory
  duplex stream, as upstream's tests; not a repository test): on 2026-07-28 `tools/call` (also
  through a `#[tool]` function), `skills/list` and `skills/get` answer -32002, `prompts/get` and
  `resources/read` -32602; on 2025-11-25 all five answer -32002; no statement: the async
  `handle_request` is not a target, decision HSD1).
- **H87: a route's map key and its `attr.name` can differ, and the router lists, looks up and
  notifies by different ones.** In `handler/server/router/tool.rs`, `list_all` filters and lists by
  each route's `attr.name` (lines 581–590, the filter at 585), while `has_route` (462–464),
  `is_disabled` (494–496), `get` (596–601), `call` (564–571), `remove_route` (456–458) and the
  visibility check of the notification (`notify_if_visible`, 552–558) use the map key. `add_route`
  keys each route by its `attr.name` (436–440), so the two agree for routes added through the API as
  long as no `attr.name` is changed afterwards through `map`, but the field `map` is public (line
  327): a route stored under another key is hidden from `list_all` by disabling its name but stays
  reachable through `get`, `has_route` and `call`, with no notification, while disabling its key
  hides it from `get` and `has_route` but `list_all` still lists it; `remove_route` of the listed
  name leaves it in place, and removes another route if one is stored under that name. `merge`
  (442–447), and through it `Add` (610–613) and `AddAssign` (620–622), re-keys the other router's
  routes by their `attr.name`, so such a route silently replaces a route of self with that name;
  `list_all` lists every route of a repeated `attr.name`, so a `tools/list` answer can carry the
  same name more than once (`router.rs` lines 119–124, from reading), in an order that follows the
  hash table, so it is unspecified and may differ between runs (TRRSR-2, decision TRRD17). A
  `tools/call` of an advertised name looks the name up as a key, so it can run the handler of
  another route, listed under another name. From the patch-02 tests `trr_key_and_attr_name_differ`,
  `trr_merge_rekeys_by_attr_name` and `trr_list_all_lists_routes_of_equal_names`; from reading:
  `remove_route` on such routes (lines 456–458; proved about the patched copy by TRR05), the order
  of a repeated name, the re-keying through `+` and `+=` (lines 611 and 621; proved about the
  patched copy by TRR15 and TRR16) and, with a reviewer's scratch probe (not a repository test),
  `call`. Impact: low (only code that writes `map` directly or merges such a router is affected).
  Agent safety: the name a host or agent sees in `tools/list` is not necessarily the tool it calls;
  a listed tool can be disabled in appearance but still callable, a host that removes a tool by its
  listed name can leave it listed and callable under its key or remove a different tool, and a name
  can be listed twice in an order that may change between runs (decision TRRD10, observation O1 of
  patch 25, with TRRD14 item 2; TRRSR-2 of the spec stage, decision TRRD17, 2026-12-15; stated about
  the copy with translation patch 25 by TRR04–TRR09, TRR07a and TRR13–TRR16,
  `Theorems.tool.ToolRouter.…`). For prompts: H89.
- **H88: `disable_route` fails open when the SDK's notifier panics.** The SDK's own notifier
  callbacks (`bind_peer_notifier`, `handler/server/router/tool.rs` lines 519–529, and the deferred
  notifier of `Router::new`, 532–550, once a peer is bound) call `tokio::spawn` (lines 523 and 542),
  which panics on a thread outside a Tokio runtime (tokio 1.54.2 as resolved on 2026-12-14, not
  pinned, `src/task/spawn.rs` lines 101–103 and 211–214). `disable_route` calls the notifier before
  it inserts the name into the disabled set (lines 476–478), so a `disable_route` called outside a
  runtime on a router with such a notifier panics before the insert and leaves the tool enabled;
  `enable_route` calls it after the removal (484–486), so the tool is enabled when the panic occurs.
  From the patch-02 tests `trr_panicking_notifier_on_disable_leaves_tool_enabled` and
  `trr_panicking_notifier_on_enable_leaves_tool_enabled` (with a callback that panics) for the state
  left behind; from reading for the panic of the SDK's callbacks outside a runtime. Impact: low (a
  caller outside a Tokio runtime that survives the panic: it catches it, or the panic ends a thread
  of its own). Agent safety: a server that disables a tool for safety and recovers from the panic
  keeps offering and serving it (decision TRRD10, observation O5 of patch 25; no statement: the
  model's `notify` always returns, a stated exception, `docs/TRUSTED_BASE.md`, bullet "`ToolRouter`
  registration and visibility", item (1); TRR07 and TRR08 hold for a notifier that returns).
- **H89: a prompt route's map key and its `attr.name` can differ, and the router lists by one and
  looks up and removes by the other.** The `PromptRouter` counterpart of H87. In
  `handler/server/router/prompt.rs`, `list_all` lists and sorts by each route's `attr.name` (lines
  191–195), while `has_route` (172–174), `remove_route` (168–170) and the lookup of `get_prompt`
  (line 180) use the map key. `add_route` keys each route by its `attr.name` (158–160), so the two
  agree for routes added through the API as long as no `attr.name` is changed afterwards through
  `map`, but the field `map` is public (line 112). A route named `"n"` stored under `"k"` is listed
  as `"n"`, while `has_route("n")` is false and a `prompts/get` of `"n"` does not reach it; `"k"`,
  which is not listed, does (`router.rs` lines 127 and 137–139, from reading). `remove_route("n")`
  leaves it in place; if another route is stored under the key `"n"`, `has_route("n")` is true
  because of that route, and `remove_route("n")` removes it instead. `merge` (162–166), and through
  it `Add` (204–207) and `AddAssign` (214–216), re-keys the other router's routes by their
  `attr.name`, so such a route silently replaces a route of self with that name. Routes of equal
  `attr.name` under different keys are all listed, so a `prompts/list` answer can carry a name twice
  (`router.rs` lines 142–147, from reading), in an order that follows the hash table; and which of
  two such routes of the other router survives a merge follows the hash table too, and can differ
  between runs (from reading). From the patch-02 tests `prr_key_and_attr_name_differ`,
  `prr_keyed_route_removed_by_key_kept_by_add_route_rekeyed_by_merge`,
  `prr_list_all_orders_by_attr_name_not_by_key`, `prr_list_all_lists_routes_of_equal_names` and
  `prr_list_all_is_stable_for_equal_names`; from reading: the lookup of `get_prompt` (line 180), the
  re-keying through `+=` (line 215; proved about the patched copy by PRR09) and the removal of
  another route stored under the listed name. Impact: low (only code that writes `map` directly or
  merges such a router is affected). Agent safety: a host that removes a prompt by its listed name
  can leave it listed and served under its key, or remove a different prompt; the prompt a client
  gets for a listed name is not necessarily the listed one (decision PRRD12, observations O2 and O3
  of patch 26; stated by PRR05, PRR06 (by key, `ORIGINAL`) and, about the copy with translation
  patch 26, by PRR07 (listing) and PRR04, PRR08, PRR09 (re-keying),
  `Theorems.prompt.PromptRouter.…`).
- **H90: a later prompt route silently replaces an earlier one of the same name, and no prompt name
  is validated.** The `PromptRouter` counterpart of H70. `PromptRouter::add_route`
  (`handler/server/router/prompt.rs` lines 158–160) stores the route with `HashMap::insert` (line
  159): a later route of an equal name replaces the earlier one with no error, no log line and no
  return value, on every path (`with_route`, line 154; `merge`, 162–166; `Add`, 204–207;
  `AddAssign`, 214–216; `Router::with_prompt` and `with_prompts`, `router.rs` lines 58–71, from
  reading). On `merge`, `+` and `+=` the right operand's route wins. Unlike `ToolRouter::add_route`
  (`router/tool.rs` lines 436–440), it does not even warn about a name: `""`, `"bad name"`, a
  200-byte name and the Cyrillic look-alike `"t\u{43e}\u{43e}l"` are registered and listed. From the
  patch-02 tests `prr_add_route_keys_by_name_and_replaces`, `prr_with_route`,
  `prr_merge_unions_and_replaces` and `prr_title_and_long_names_are_not_keys`; the missing log line
  and the comparison with `ToolRouter` from reading. Impact: low (the host must register two prompts
  of one name, its own or from a merged router, or a prompt whose name it has not checked). Agent
  safety: a router merged in later can take over a prompt name that a user or agent relies on, with
  no sign of it, and look-alike names reach the client unflagged (decision PRRD12, observations O1
  and O11 of patch 26; stated about the copy with translation patch 26 by PRR03, PRR04, PRR08, PRR09
  and PRR11, `Theorems.prompt.PromptRouter.…`).
- **H91: the default configuration of the Streamable HTTP server checks no `Origin`.** The `Default`
  of `StreamableHttpServerConfig` (`transport/streamable_http_server/tower.rs` lines 336–352) has an
  empty `allowed_origins` and an unset `validate_empty_origin_allowlist` (lines 345–346), and
  `validate_origin_header` then returns `Ok` without reading the header (lines 1361–1363); the
  field's documentation calls this "backward compatibility" (lines 254–255). The MCP specification
  requires the check: "Servers **MUST** validate the `Origin` header on all incoming connections to
  prevent DNS rebinding attacks" (versions 2025-03-26 to 2026-07-28; O4 of
  `trusted/evidence/README.md`, "Observations for the owner (patch 27)", with the sources). The
  default `Host` allowlist (`localhost`, `127.0.0.1`, `::1`) still applies and is the remaining
  protection; after `disable_allowed_hosts` neither is left. In a reviewer's scratch probe with the
  default configuration a request with a foreign `Origin` and a JSON body was answered with 200,
  while the preflight that a browser sends before such a request got 405 without any
  `Access-Control-*` header, so a page in a conforming browser should not get that far unless
  something in front adds permissive CORS headers (a conclusion from the answers; no browser was
  run). Impact: medium; it departs from a requirement of the specification in the default
  configuration, and no log line or error says so; only the field's documentation does (lines
  254–255). Agent safety: the check protects a local MCP server, and the tools an agent uses through
  it, from web pages; a user who relies on the default does not have it. `with_allowed_origins` with
  a non-empty list or `enforce_origin_validation` switches it on (HVD7; HV06
  `Theorems.tower.StreamableHttpServerConfig.Insts.CoreDefaultDefault.default`, top-level; HV04
  `Theorems.tower.validate_origin_header`, HV05 `Theorems.tower.validate_dns_rebinding_headers`, C4
  and C6, internal; tests `hv_empty_and_blank_allowlists`, `hv_decision_table`); a request without
  an `Origin` still passes then, a recorded behaviour (decision HVD10; "Recorded behaviours, not
  bugs").
- **H92: of several `Host` headers only the first is checked.** `parse_host_header` (`tower.rs`
  lines 1313–1338) reads the value with `HeaderMap::get` (line 1314), which returns the first one; a
  later value is neither compared nor reported. RFC 9112, section 3.2, requires a 400 for a request
  with more than one `Host` line; the HTTP library in front passes both on (a reviewer's scratch
  probe). Impact: low; a web page cannot set `Host`, and a client that writes its own headers can
  send the allowed host alone. It matters where an intermediary reads the other value. Agent safety:
  a gateway and the server can disagree on the host of a request; no other effect. A repeated
  `Origin` is read in the same way and recorded as a behaviour (O1; HVD7; HV03
  `Theorems.tower.parse_host_header`, HV05, with `Defs.Tower.requestHost`; test
  `hv_first_of_repeated_values`).
- **H93: the `Host` header is used although the request target names another authority.** When a
  request has both, `parse_host_header` (`tower.rs` lines 1313–1338) decides by the `Host` value
  alone, and does not compare it with the authority of the request URI (lines 1333–1337 are reached
  only without a `Host`). The RFCs require the opposite order: RFC 9112, section 3.2.2, for the
  absolute form ("MUST ignore the received Host header field"), and RFC 9113, section 8.3.1, for
  `:authority` in HTTP/2. Impact: low, as H92: not from a web page, but from a client that writes
  its own headers, or where an intermediary reads the other value. Agent safety: as H92 (O2; HVD7;
  HV03, HV05, with `Defs.Tower.requestHost`; nothing is proved about the text of the URI's
  authority, which is opaque; test `hv_host_before_authority`).
- **H94: user information in a `Host` value is dropped, not refused.** `parse_host_header`
  (`tower.rs` lines 1313–1338) parses the value as an authority (line 1321) and keeps its host and
  port only (line 1329), so a value with a part before `@` is compared by what follows it. RFC 9110,
  section 7.2, has no user information in the field, and RFC 9112, section 3.2, requires a 400 for
  an invalid value. Impact: low, as H92. Agent safety: a log or a gateway that reads the value
  differently can be misled about the host; the server's own log does not show the dropped part: the
  only refusal such a value can meet, by the `Host` allowlist, logs just the normalized host and
  port (lines 1347–1350), and the checks log nothing for a request they let pass. A comma in the
  name, which RFC 3986 allows, is recorded as a behaviour (O9; HVD7; HV03, HV05, with
  `Defs.Tower.authorityHostPort`; tests `hv_parse_host_header_cases`, `hv_default_configuration`).
- **H95: brackets in a host are not held to the form of an IP literal.** The parser of `http` 1.6.0
  requires of a bracketed host neither that it is an IP address nor that a port or the end of the
  value follows the closing bracket (`validate_authority_bytes`, `src/uri/authority.rs` lines
  494–595), and `Authority::host` returns the part up to the first closing bracket (lines 428–446).
  `parse_host_header` (`tower.rs` lines 1313–1338) and `parse_origin_value` (lines 1127–1143) use
  that host without a further check, and `normalize_host` (lines 1068–1072) removes the brackets. So
  characters after the closing bracket, other than a final port, are neither compared nor refused,
  and a plain name in brackets is compared as the name itself. RFC 9110, section 7.2, has `Host =
  uri-host [ ":" port ]`, and RFC 9112, section 3.2, requires a 400 for an invalid value. Impact:
  low; a web page cannot set these headers, and a client that writes its own can send the allowed
  host itself. Agent safety: as H92. Allowlist entries are read in the same way (HVD4, HVD7; found
  in translation review, confirmed by two reviewers on the unmodified source; HV03 and HV05 describe
  it for `Host` through the exact `Authority` model, TR20 `Theorems.tower.normalize_host` the
  removal of the brackets; for an `Origin`, `Uri` is opaque, so there it rests on the sources; no
  test in patch 02).
- **H96: an `Origin` whose port is not a `u16` is read as one without a port.** `parse_origin_value`
  (`tower.rs` lines 1127–1143) keeps `authority.port_u16()` (line 1141), which is `None` both for no
  port and for a port text that is not a `u16` (`http` 1.6.0, `src/uri/authority.rs` lines 179–184
  and 196–198, `src/uri/port.rs` lines 37–43), and `AllowedPort::matches` (lines 1164–1170) then
  supplies the default port of the scheme. So an entry that names this default port passes the
  request, where the specification requires a 403 for an invalid `Origin`. An entry without a port
  passes every port anyway (O6). On the `Host` side an entry with a port refuses such a value, as no
  default port is supplied (TRSR-B13). Impact: low; a browser writes a valid port, and another
  client can send the allowed origin itself. Agent safety: an origin can pass that a reader of the
  allowlist would not expect; no further effect. (HVD4, HVD7, HVD11; found in translation review,
  confirmed by reviewers on the unmodified source; TR24 `Theorems.tower.parse_origin_value`, TR26
  `Theorems.tower.origin_is_allowed`, HV04, for every outcome of the opaque `Uri` parser, so that
  `http` gives this outcome is not proved; no test in patch 02). The same function of `http` gives
  H82 for allowlist entries.
- **H97: protocol versions are compared as text.** `validate_request_protocol_version_meta`
  (`transport/streamable_http_server/tower.rs` lines 671–720) and `validate_standard_headers` (lines
  990–1059) decide whether an `MCP-Protocol-Version` header text is from 2026-07-28 on with `>=` on
  the texts (lines 688–689 and 998), not by reading it as a version; `is_legacy_request` (lines
  531–588) classifies a `_meta` or header version through `ProtocolVersion::has_initialize`
  (`model.rs` lines 230–232, `self.as_str() < NO_INITIALIZE.as_str()`, reached at `service.rs` line
  205), also a comparison of texts. So `9`, `3` and `2026-07-28x` count as from 2026-07-28 on, and a
  version that sorts before `2026-07-28`, also an unknown one, selects the legacy lifecycle unless
  the request's `_meta` misses neither key required for 2026-07-28 (a text version and capabilities
  that decode; O16). `validate_request_protocol_version_meta` and `validate_standard_headers` do not
  check the header version against the known ones, nor does `is_legacy_request` check a `_meta`
  version against them (PH02 compares it with the header text only); the header version decides only
  for a request without a `_meta` version, and is then a known one, as TR14 refuses an unknown
  header unless the request has a `_meta` version (lines 535–536, `validate_protocol_version_header`
  lines 450–453; O11, O13). Impact: low; for the known versions, all written `YYYY-MM-DD`, the order
  of the texts is the order of the dates. Agent safety: which of these checks apply to a request
  depends on how its version text sorts, not on a known version; no further effect (O1; PHD13; PH02
  `Theorems.tower.validate_request_protocol_version_meta`, PH08 `Theorems.tower.is_legacy_request`,
  PH11 `Theorems.tower.validate_standard_headers` and PHC4
  `Theorems.tower.validate_standard_headers_spec_of_not_required`, internal, with
  `Defs.Tower.atLeastDraftVersion` and `legacyLifecycle`; tests `ph_request_meta`,
  `ph_standard_headers`, `ph_legacy_classification`).
- **H98: of `MCP-Protocol-Version` only the first value is read, and `validate_standard_headers`
  skips all its checks unless that value is header text from 2026-07-28 on.** Two observations,
  classified together as one bug (PHD13) and described here at their own level (PHD14). O9: of a
  repeated `MCP-Protocol-Version` header only the first value is read (`HeaderMap::get`), by
  `validate_header_matches_init_body` (`tower.rs` line 645),
  `validate_request_protocol_version_meta` (lines 683–685), `is_legacy_request` (lines 535–536,
  through `validate_protocol_version_header`, and 578–581) and `validate_standard_headers` (lines
  995–997); repeated `Mcp-Method` values are refused in the `initialize` branch of
  `validate_standard_headers`, even identical ones. O10: `validate_standard_headers` (lines
  990–1059) makes none of its SEP-2243 checks, and returns `Ok(())`, when that first value is
  absent, is not visible ASCII (also valid UTF-8 outside ASCII) or sorts before `2026-07-28` as text
  (lines 995–1001). Impact: low (PHD13). Agent safety: for such a request none of the header checks
  of `validate_standard_headers` is made; no further effect is stated (O9, O10; PHD13, PHD14; PH11
  `Theorems.tower.validate_standard_headers`, its case 1, and PHC4
  `Theorems.tower.validate_standard_headers_spec_of_not_required`, with
  `Defs.Tower.standardHeadersRequired`; the first value also in PH01, PH02 and PH08,
  `Defs.Tower.protocolVersionText?`; tests `ph_init_body_header`, `ph_request_meta`,
  `ph_legacy_classification`, `ph_standard_headers`).
- **H99: the 405 of `method_not_allowed_response` says `Allow: POST` where more methods are
  supported.** `method_not_allowed_response` (`tower.rs` lines 590–596) always sets `Allow: POST`
  (line 593). `handle_get` answers with it a request that is not legacy without a text
  `Last-Event-ID` or without an event store (lines 2020 and 2023), and `handle_delete` a request
  that `is_legacy_request` finds not legacy (line 2512), although `handle` routes `GET` there only
  when the server supports it and `DELETE` only in legacy session mode, and answers other methods
  with the methods it supports (lines 1967–1985; the lists at lines 1968–1970: `GET, POST, DELETE`,
  `GET, POST` or `POST`). RFC 9110, section 15.5.6, requires the `Allow` field of a 405 to list the
  methods the target resource currently supports. Impact: low. Agent safety: a client that reads
  `Allow` can conclude that the server does not support `GET` or `DELETE` at all; no further effect
  (O12; PHD13; PH10 `Theorems.tower.method_not_allowed_response`, internal, with
  `Defs.Tower.methodNotAllowed`, states the response; the paths that use it are not translated and
  rest on reading; test `ph_responses`).

## Recorded behaviours, not bugs

No bug was found in the request-state codec, `skill.rs`, `meta.rs` or the subscription filter API of
`model.rs`. Recorded behaviours, not bugs: a single-key codec built with `new_unchecked` or the
deprecated `new` accepts a key of any length (only `try_new` checks it); `rs1_fallbacks_verify`
panics (`expect`) if an rs1 fallback id is not a key, which the keyring constructors prevent;
`ElicitationSchema::with_required` stores any names, also ones that are not properties, and turns an
empty list into `Some([])`, and `required_enum_schema`/`optional_enum_schema` store an `EnumSchema`
without checking it (decision XS4); and (H21, not a bug, decision XS7: it does not contradict the
"Set …" documentation of these setters) `StringSchema::{min_length, max_length, with_default}` and
`IntegerSchema::{minimum, maximum, with_default}` (lines 209–230, 427–454) set the field without
checking it against the other bound or the default, so they accept `min > max` and a default outside
the range, while `with_length`/`with_range` reject `min > max` (`StringSchema.min_length`, …,
`IntegerSchema.with_default`; also `required_integer_with`, whose closure may do the same). In
`meta.rs` (decision YS2, 2026-11-29: they do not contradict the documentation "absent or … does not
decode into the expected type" of `missing_required_keys`): the version test is a byte-string `<`
against `"2026-07-28"`, so a non-date version string such as `"draft"` requires the keys (S1); any
stored JSON string, `""` included, counts as a present protocol version and is never compared with
the argument (S2); the client-capabilities check is whatever the derived serde decoder accepts (S3);
`logLevel` `{"debug": null}` decodes to `Some(Debug)` (S4); float progress tokens and request ids go
through the `f64`-to-`i64` conversion (S5) (`RequestMetaObject.missing_required_keys`,
`.protocol_version`, `.log_level`, `.get_progress_token`). In `task.rs` (decision QS2):
`TryFrom<DetailedTaskWire>` drops wire fields that do not match the status
(`DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from`, `from_try_from`);
`DetailedTask::new` replaces the task's status, as its doc says (`DetailedTask.new`); and the doc of
`Task::with_ttl_ms` says "`None` means unlimited retention" although it always sets `Some`
(`Task.with_ttl_ms`). In `tool.rs` (decision LS2): `ToolAnnotations::is_idempotent` is
`idempotent_hint.unwrap_or(false)` and does not read `read_only_hint` either, so a read-only tool
with no idempotent hint reports not idempotent (R2; `ToolAnnotations.is_idempotent`,
`is_idempotent_read_only_new`); `ToolAnnotations::with_title` is a constructor, not a builder: it
takes no `self` and returns annotations with every hint `None` (R3; `ToolAnnotations.with_title`);
and the doc of `Tool::new_with_raw` (line 181) says "(no description)" although it stores the given
description (R4; `Tool.new_with_raw`). In `prompt.rs` (decision PS2): the setters `with_title`,
`with_description`, `with_icons`, `with_meta` and `with_required` set the field to `Some(arg)`,
replacing a previous value whole (a `_meta` map is not merged, an icon list not extended), and
`Prompt::description` and `Prompt::arguments` have no setter (R3; `Prompt.with_title`, …,
`PromptArgument.with_required`); no builder validates its arguments: empty names, duplicate argument
names, a URI or MIME type of `new_resource` that is not one are stored as given (R4);
`PromptMessage::new_resource` with text `None` gives a `BlobResourceContents` whose blob is `""`
(lines 206–211), and it offers no way to pass blob data (R5); the text constructors set the
annotations to `None` (`new_text_with_meta` line 233, `new_text` through `ContentBlock::text`),
while `new_resource` takes them as an argument (R6; `PromptMessage.new_text`, `new_text_with_meta`,
`new_text_with_meta_none_eq_new_text`); `new_resource` has two adjacent `Option<MetaObject>`
parameters, `resource_meta` and `resource_content_meta` (lines 195–196), so exchanging them
type-checks (R7); and it takes `String`/`Option<String>` (lines 192–194), not `impl Into<String>` as
the other constructors, so it converts nothing (R8; `PromptMessage.new_resource`). In `mrtr.rs`
(decision VS2): the continuation fields are not validated: `from_request_state` stores the converted
string unchanged (line 310), the empty string included, which `Deserialize` accepts and with which
the rmcp client retries (`service/client.rs` lines 2311, 2325–2328), and the keys of the map of
`from_input_requests` are not checked (R3; `InputRequiredResult.from_input_requests`,
`from_request_state`); `with_meta` sets `meta` to `Some(meta)` (line 315), replacing a previous
`_meta` map whole, with no way to reset it to `None` through `with_meta` (R4;
`InputRequiredResult.with_meta`); the constructors always set `result_type` to `INPUT_REQUIRED`
(line 296), while `with_meta` keeps the `result_type` of `self`, so a value whose `pub` field
`result_type` was changed keeps it and reads back through `ServerResult` as another variant (R5;
`InputRequiredResult.new`, `from_input_requests`, `from_request_state`, `with_meta`); the
`InputRequired` arms of the three `From<…Response> for ServerResult` impls (lines 131, 169, 200–202)
give the same `ServerResult::InputRequiredResult`, so the request kind is lost in `ServerResult`
(the rmcp client recovers it from its call site), and the doc rule "Servers MUST NOT send this for
any other request" (line 214) is not enforced there (R6;
`ServerResult.Insts.CoreConvertFromCallToolResponse.from`, …, the three `…_from_inputRequiredResult`
compositions); and the `From` wrappers V01, V02, V04–V06, V08, V09 do not check the payload's
`result_type` (lines 117, 123, 139, 155, 161, 186, 192), so a `CallToolResult` with `result_type`
`input_required` reads back as `ServerResult::CustomResult` (R7; every `from` statement of
`mrtr.rs`). In `capabilities.rs` (decision JS2): `enable_<field>` and `enable_<field>_with` set
their field to `Some(default)` or `Some(v)` (`builder!` lines 339, 352), discarding a value already
there; the typestate rejects a second `enable_<field>` on the same field, but not a value set
directly through the `pub` field, e.g. `b.tools = Some(t)` with `t.list_changed = Some(true)`, then
`b.enable_tools()` gives `tools: Some(ToolsCapability { list_changed: None })` (R2; J12–J25,
J34–J43); and `supports_tasks` of both capability types is `true` exactly when `extensions` is
`Some(m)` and `m` has the key `"io.modelcontextprotocol/tasks"` (lines 202–204, 250–252), whatever
its settings: the key in `experimental` does not count, an empty `extensions` map is `false`, and
the comparison is byte-exact (no case folding, no prefix match) (R5;
`ClientCapabilities.supports_tasks`, `ServerCapabilities.supports_tasks`; JD test
`j14_supports_tasks`). In the completion API of `model.rs` (decision FS2): `has_more_results` (line
3644) is `has_more.unwrap_or(false)`, so an absent `hasMore`, as `CompletionInfo::new` and `Default`
leave it, reads as "no more results" (R3; `CompletionInfo.has_more_results`);
`Reference::for_prompt` sets `title` to `None` and offers no way to pass one, as the code comment
(lines 3718–3720) says (R4; `Reference.for_prompt`, `for_prompt_eq_promptReference_new`);
`get_argument` (line 3524) returns `None` both without a map and for a name that is not a key, and
matches the name byte for byte (case-sensitive, no trimming) (R5; `CompletionContext.get_argument`);
`with_arguments(HashMap::new())` stores `Some` of the empty map (line 3518), which `has_arguments`
reports as `false` (line 3529), as for `new()`, yet the two contexts are not equal and serialize
differently (`"arguments": {}` against no field, line 3505) (R6; `CompletionContext.with_arguments`,
`has_arguments`); `CompleteResult::default()` (lines 3687–3691) is not field-wise default: its
`result_type` is `Some(ResultType::COMPLETE)` (through `new`, line 3697), as the type's doc (lines
3670–3678) says of the constructors (R7; `CompleteResult.Insts.CoreDefaultDefault.default`); the `as
u32` cast of `with_all_values` (line 3622) never truncates, since at most 100 values reach it (R8;
`CompletionInfo.with_all_values`); `with_context` (line 3570) and `with_title` (line 3790) replace a
previous value, they do not merge (R9; `CompleteRequestParams.with_context`,
`PromptReference.with_title`); no builder validates its strings: names, URIs, values and titles may
be empty or arbitrary, and `for_resource` does not check that `uri` is a URI or a URI template (R10;
F15, F16, F18–F21); and nothing in the SDK calls `CompletionInfo::validate` (at `7caec76` only the
test `crates/rmcp/tests/test_completion.rs` line 79 does): the default `ServerHandler::complete`
(`handler/server.rs` lines 463–469) returns `CompleteResult::default()`, the client's
`complete_prompt_argument` and `complete_resource_argument` (`service/client.rs` lines 2049–2068,
2080–2099) return the server's `result.completion` unvalidated, and `CompleteResult::new` (lines
3695–3701) wraps any `CompletionInfo`, so the 100-value bound is enforced only by the constructors
F07–F09 (R11; `CompleteResult.new`, `CompletionInfo.validate`). In the subscription filter API of
`model.rs` (decision ZS2; the spec owner classified every behaviour the statements record as a
recorded behaviour, none as a bug): `intersection` is a list filter, not a set intersection: the
kept URIs are `self`'s list filtered by membership in `other`'s (lines 2276–2282), in `self`'s order
and with `self`'s duplicates, so `a.intersection(b)` and `b.intersection(a)` can differ in their URI
list while the flags are symmetric; matching is exact string equality (ZR1;
`SubscriptionFilter.intersection`, `accepted_uris`); `intersection` turns an empty URI result into
`None` (line 2284), so it never returns `Some(vec![])`, and with ZR6 it is not idempotent for a
filter with a `Some(false)` flag or the list `Some(vec![])` (ZR2); `supported_by` does not
normalise: it keeps `Some(vec![])` when `resources.subscribe = Some(true)` (line 2344) (ZR3;
`SubscriptionFilter.supported_by`); `resource_subscriptions` of an empty iterator stores
`Some(vec![])` (line 2381), which differs from `new()` and serializes as `"resourceSubscriptions":
[]`, although the delivery checks of `service/server.rs` lines 199–204 and `service/client.rs` lines
634–638 reject every URI for both (ZR4; `SubscriptionFilterBuilder.resource_subscriptions`);
`is_subset_of` treats a URI list `Some(vec![])` like `None` (vacuous `all`, lines 2308–2315), while
the flags are still checked (ZR5; `SubscriptionFilter.is_subset_of`); `intersection` and
`supported_by` produce `Some(true)` or `None` for each flag (`.then_some(true)`), so an explicit
`Some(false)` is not kept, and `is_subset_of` treats `Some(false)` like `None` (ZR6); `supported_by`
keeps the URI list exactly when `capabilities.resources` is `Some(r)` with `r.subscribe =
Some(true)` (lines 2340–2345), whatever `list_changed`, and does not check the URIs against any
resource list (ZR7); `is_subset_of` checks membership only, ignoring order and multiplicity (line
2313) (ZR8); `resource_subscriptions` replaces any previous list (line 2381), also one built by
`resource_subscription`, which appends and creates the list if absent (lines 2387–2390); neither
removes duplicates or validates the strings as URIs (ZR9;
`SubscriptionFilterBuilder.resource_subscription`); `SubscriptionsListenRequestParams::new` leaves
`_meta` `None` (line 2447) although the field's doc says it is "Required by the 2026-07-28 wire
schema" (line 2432) and the schema marks it `required` (line 2436); `with_meta` sets it (line 2454),
and the SDK's own send path (`Peer::listen`, `service/client.rs` lines 1288–1327, through
`send_request_with_option_and_subscription`, `service.rs` line 889) writes the request metadata into
the request extensions, which `Request::serialize` (`model/serde_impl.rs` line 187) merges into
`params._meta`; a hand-serialized `SubscriptionsListenRequestParams::new(..)` lacks `_meta` (ZR10;
`SubscriptionsListenRequestParams.new`, `with_meta`); and no builder setter clears a flag or the
list (lines 2359–2391; the builder's one field `filter` is private, line 2354), so a filter built
through the builder never has a flag `Some(false)` and, once a list is set, keeps one (ZR11;
Z06–Z10). The `subscriptions/listen` pipeline the SDK relies on holds: the accepted filter computed
by `handler/server.rs` lines 189–191 passes the client's `is_subset_of` check (`service/client.rs`
line 1349) and is a subset of the advertised filter
(`SubscriptionFilter.listen_accepted_is_subset_of`).

In the initialization and discovery API of `model.rs` (decision IS2; the spec owner classified IR3,
IR4 and IR10 as bugs H48–H50 and the others as recorded behaviours):
`ProtocolVersion::has_initialize` (lines 230–232) is `as_str() < NO_INITIALIZE.as_str()`, the
lexicographic order of the UTF-8 bytes, for every string, not a date comparison; the doc (lines
221–223) says unknown versions "are compared lexically, which orders correctly because every
revision is dated YYYY-MM-DD", and outside that form the result is the byte order: `""`,
`"10000-01-01"` and `"1.0"` have the handshake, `"2026-07-28-draft"`, `"draft"`, `"DRAFT-2026"` and
`"2026-7-1"` do not (IR1; `ProtocolVersion.has_initialize`; ID test `i17_protocol_version`);
`known_up_to` (lines 263–269) uses the same byte order, so `"10000-01-01"` gives `[]`, `"9"`,
`"draft"` and `"2026-07-28-draft"` give all five known versions and `"2024-11-05a"` the first; `max`
need not be a known version, as documented (lines 238–239) (IR2; `ProtocolVersion.known_up_to`; ID
test `i17_known_up_to`); `DiscoverResult::server_info` (lines 1523–1525, through
`server_info_from_meta`, lines 1497–1500) returns `None` when `_meta` is absent, when the key
`"io.modelcontextprotocol/serverInfo"` is absent and when the stored value does not decode
(`from_value(..).ok()`), so the caller cannot tell them apart; unknown fields inside the value are
ignored by the derived decoder (IR5; `DiscoverResult.server_info`,
`ServerPeerInfo.from_discover_result`; ID test `i17_discover_result_server_info`);
`DiscoverResult::from_server_info` (lines 1539–1561) destructures the config with `..`, so its
`protocol_version` is dropped (the result carries `supported_versions` instead), and stores the
server info into the config's own `_meta`, replacing any value the config had under the key (IR6;
`DiscoverResult.from_server_info`); `ServerPeerInfo::from_discover_result` (lines 1578–1587) takes
`protocol_version` as given, without checking it against `result.supported_versions`, drops
`supported_versions`, `ttl_ms`, `cache_scope` and `result_type`, and keeps the whole `_meta`, so the
server info is present twice (decoded in `server_info`, encoded in `meta`); its one SDK caller
selects the version first (`service/client.rs` lines 1072–1083, `select_protocol_version`, lines
281–292) (IR7; `ServerPeerInfo.from_discover_result`); unlike `From<InitializeResult>`
(`Some(result.server_info)` directly), the discovery path stores `serde_json::to_value(info)` and
reads back `serde_json::from_value(..).ok()`: the statements give
`decodeImplementationOwned (encodeImplementation info)` unopened, and `Some(info)` only under the
premise that this round trip holds for the specific `info`, which is tested in Rust and not assumed
in Lean (IR8; `DiscoverResult.server_info_set_server_info`,
`ServerPeerInfo.from_discover_result_from_server_info` and the two `_of_decode_encode` variants; ID
tests `i17_external_models`, `i17_discover_result_server_info`); and the setters validate and
normalise nothing: `with_instructions("")` gives `Some("")`, `with_sizes(vec![])` gives
`Some(vec![])`, `Icon::new` does not check that `src` is a URI or data URI, `with_sizes` that each
size is `WxH` or `"any"` (the field doc, line 1646, says "should"), `with_mime_type` a MIME type,
`with_website_url` a URL; `Implementation::new` accepts any `name` and `version`, the empty string
included (lines 1710–1719); no setter clears a field (IR9; I08, I13, I25–I28, I30, I32–I35).

In the sampling API of `model.rs` (decision OS2; the spec owner classified OR1, OR4 and OR12 as bugs
H51–H53 and the others as recorded behaviours): `CreateMessageRequestParams::validate` matches
ToolResults in order and once: a ToolResult before its ToolUse is unmatched (line 3362, checked
against the ids pushed so far), and a second ToolResult for an id already answered is unmatched too,
as the first removed every copy (H51), so `[use a, result a, result a]` is an error although `[use
a, use a, result a]` is not (OR2; `CreateMessageRequestParams.validate_tool_result_before_tool_use`,
`validate_repeated_tool_result`; OD test `o18_validate_balance`); within a message every item's role
check runs before the mixing check (lines 3314–3325 before 3327–3341), so a later item's role error
wins over the message's mixing error (`[result a, text, use b]` in a user message gives the ToolUse
role error), messages are checked in order, and the role and mixing pass over all messages runs
before the balance pass (line 3345), so a role error anywhere wins over an unmatched or unbalanced
id anywhere (OR3; `validate_role_error_before_mixed_content`, `validate_role_error_before_balance`,
`validate`; OD test `o18_validate_roles_and_mixing`); `validate` accepts an empty `messages` list
and a message with empty content (`Multiple(vec![])`, e.g. `SamplingContent::default()`), does not
check ids (the empty id is an id like any other), does not check ToolUse names against `tools`, does
not read `tool_choice` (`ToolChoice::none()` with ToolUse messages validates) and reads no other
field (`max_tokens` 0, `temperature`, `system_prompt`, …) (OR5; `validate_empty_messages`,
`validate_empty_content`, `validate`); a ToolResult may answer a ToolUse of any earlier assistant
message, with any messages between, one user message may answer ToolUses of several assistant
messages, and ToolUses need not be answered before the next assistant message (OR6; `validate`,
through `Defs.Sampling.collectPending`; OD test `o18_validate_balance`); the setters validate
nothing: `with_temperature`, `with_cost_priority`, `with_speed_priority` and
`with_intelligence_priority` store any `f32` (NaN, negative, above 1), although the field docs
(lines 3207, 3400, 3407, 3414) say "0.0 to 1.0", `with_stop_sequences` and `with_tools` store an
empty vector as `Some([])`, `with_stop_reason` stores any text, not only the `STOP_REASON_*`
constants (lines 4509–4512), and every setter replaces the previous value (OR7; O26–O33, O36–O39,
O43; OD test `o18_request_params_builders`, NaN, -0.0 and infinity stored bit for bit);
`CreateMessageResult::new` accepts a message of any role and `CreateMessageResult::validate` (lines
4527–4532) checks only that the role is `Assistant`, so a result whose content holds a ToolResult,
mixes content, or holds a ToolUse without the stop reason `"toolUse"` passes (OR8;
`CreateMessageResult.new`, `CreateMessageResult.validate`, `validate_new_user_text`; OD test
`o18_create_message_result`; the SDK never calls this `validate`, H53); `TryFrom<ContentBlock>`
moves `Text`, `Image` and `Audio` unchanged (with their `meta` and `annotations`), gives a `&'static
str` error for `Resource` and `ResourceLink`, and converts no `ContentBlock` to `ToolUse` or
`ToolResult` (OR9; O23, O24; OD test `o18_try_from_content_block`); `ToolChoice::none()` is `{mode:
Some(ToolChoiceMode::None)}` ("Model must not use tools", line 2876), distinct from the derived
`ToolChoice::default()` `{mode: None}` (line 2881), whose serialized `mode` is absent (OR10;
`ToolChoice.none`; OD test `o18_tool_choice`); and `SamplingContent::default()` is
`Multiple(vec![])` (lines 2950–2954), for which `iter` yields nothing, `is_empty()` is `true` (M10)
and `first()` is `None` (M12), and a message with it validates (OR11; O04, O05,
`validate_empty_content`; OD test `o18_sampling_content`).

In the tool-call API of `model.rs` (decision DS2; the spec owner classified DR1, DR3, DR4 and DR5 as
bugs H54–H57 and the others as recorded behaviours): a present structured content never falls back
to the text: when `structured_content` is `Some(v)`, `into_typed` returns `from_value(v)` whatever
the content (line 4376), also for `v = Null` and for a `v` of the wrong shape, where `from_value`
returns `Err` although the text block might decode (DR2;
`CallToolResult.into_typed_of_structured_content_eq_some`, `into_typed_structured`, `into_typed`;
DD test `d19_into_typed`, `Null` with `T = u8` gives the `from_value` error although the text is
`5`); the constructors set `is_error` differently: `Default` gives `None`, `success` and
`structured` `Some(false)`, `error` and `structured_error` `Some(true)`, so
`CallToolResult::default()` differs from `success(vec![])`; every constructor sets `result_type:
Some(ResultType::COMPLETE)` (the borrowed `"complete"`) and `meta: None`, and `success`/`error`
store the content unchanged, empty allowed (DR6; D01–D05; DD test
`d19_call_tool_result_constructors`); `structured` and `structured_error` duplicate the value:
`content` is exactly one text block holding the compact JSON text of the value (no whitespace;
object keys in ascending byte order, the order of the `BTreeMap` of `serde_json::Map` without
`preserve_order`, not the order of a `json!` literal; `"`, `\` and the controls below `U+0020`
escaped, `/`, `U+007F` and non-ASCII characters written as they are), and `structured_content`
holds the value itself; the text of a float is the opaque `ExtModel.f64JsonText`, of at most 24
bytes (decision DD2a); the translated configuration enables neither `preserve_order` nor
`arbitrary_precision`, but rmcp's dev-dependencies enable `arbitrary_precision`, under which a
number keeps its parsed text (a parsed `-0` prints `-0`) (DR7; `CallToolResult.structured`,
`structured_error`, `structured_nested_object`, `structured_error_control_chars`; DD tests
`d19_structured`, `d19_external_models_json_text`); the setters store without checks and replace:
`with_meta(None)` clears the meta and `with_meta(Some(m))` replaces it,
`CallToolRequestParams::new` accepts any name (empty included, not checked against any tool list)
and sets every other field to `None`, `with_arguments` stores any map (`Some({})` for an empty
one), and `with_input_responses` and `with_request_state` store any value independently of each
other (the MRTR retry pairing of the field docs, lines 4422–4423 and 4426–4427, is not enforced);
each setter replaces a previous value and touches no other field (DR8; D06, D08–D11; DD tests
`d19_call_tool_result_constructors`, `d19_call_tool_request_params`); and on the wire (not stated;
the custom `Deserialize for CallToolResult`, lines 4177–4225, is not a target, decision DD3)
`"structuredContent": null` counts as a present field (`deserialize_present_value`, lines
4124–4129) while `"content": null` and `"isError": null` count as absent, so
`{"structuredContent": null}` deserializes and `{"content": null}` is rejected; an object with only
`_meta` and/or `resultType` is rejected, and unknown fields are ignored (DR9; no Lean statement
covers it).

In the request/notification parameter builders of `model.rs` (decision RPS2; the spec owner
classified RPR4, RPR8, RPR10 and RPR11 as bugs H58–H61 and the others as recorded behaviours; after
the post-release review, H58–H60 kept (decisions RPS3, RPS4 and RPS7) and H61 as classified in RPS2,
its wording narrowed (text correction)): `with_cursor` takes an `Option` and replaces:
`with_cursor(None)` clears a previous cursor and `with_cursor(Some(c))` replaces it (lines
1770–1773, `self.cursor = cursor`), unlike the other `with_*` setters of the cycle, which take the
bare value and store `Some`; the cursor text is not checked and `meta` is untouched (RPR1; RP01; RP
test `rp20_paginated_request_params`); progress values are stored unchecked:
`ProgressNotificationParam::new` and `with_total` (lines 1818–1826, 1829–1832) store the `f64`
arguments as given, with no check that `progress` increases (the field doc, line 1799), that
`total ≥ progress` or that either is finite or non-negative (NaN, the infinities and `-0.0` kept,
Rust test only; the Lean statements say only that the `F64` is moved, decision XD3), and `new` sets
`total`, `message` and `meta` to `None` (RPR2; RP02, RP03; RP test
`rp20_progress_notification_param`); the `Default` of a paginated result is not all-`None`: the
hand-written `impl Default` of `paginated_result!` (lines 1940–1944) is
`with_all_items(Default::default())`, so `ListResourcesResult::default()`,
`ListResourceTemplatesResult::default()` and `ListPromptsResult::default()` carry `result_type:
Some(ResultType::COMPLETE)` and an empty item list, not the field-wise `result_type: None` of a
`#[derive(Default)]` (the `result_type` field doc, lines 1903–1910, says "Constructors default to
`Some(ResultType::COMPLETE)`") (RPR3; RP05, RP09, RP32 and the three `default_eq_with_all_items`; RP
test `rp20_paginated_results`); the setters replace without checks: each `with_*` setter replaces
its one field and touches no other, `with_ttl_ms` stores any `u64`, `with_cache_scope` either scope,
`with_meta` (RP14, RP31, RP38) stores `Some(meta)`, replacing a previous meta as a whole and unable
to clear it (unlike `CallToolResult::with_meta`, D06), `with_input_responses` and
`with_request_state` store any value independently of each other (the field docs, lines 2007–2011
and 2660–2664, describe both as coming from a previous `InputRequiredResult`; only the method docs,
lines 2033, 2039, 2693, 2699, say "for an MRTR retry"), and `with_arguments` stores any map
(`Some({})` for an empty one) (RPR5; RP03, RP04, RP07, RP08, RP11, RP12, RP14–RP16, RP18, RP19,
RP31, RP34, RP35, RP37–RP40, RP43; RP tests `rp20_read_resource`, `rp20_get_prompt`,
`rp20_setters_on_full_values`); URIs and names are not validated: `ReadResourceRequestParams::new`,
`SubscribeRequestParams::new`, `UnsubscribeRequestParams::new` and
`ResourceUpdatedNotificationParam::new` accept any string as `uri` (`""` included) and
`GetPromptRequestParams::new` any `name`, every other field `None` (RPR6; RP13, RP20–RP22, RP36; RP
tests `rp20_read_resource`, `rp20_subscribe_unsubscribe_updated`, `rp20_get_prompt`, where the
derived `Default` of `GetPromptRequestParams` equals `new("")`, Rust only); the subscription id is
stored as its JSON value: `SubscriptionsListenResultMeta::new(id)` (lines 2483–2490) is the map with
exactly one entry, `"io.modelcontextprotocol/subscriptionId"` ↦ `id.into_json_value()` (a number as
`PosInt`/`NegInt`, a string as a JSON string), with no server information, and `set_subscription_id`
(lines 2500–2505) inserts the same entry, replacing an earlier value and keeping every other key
(RPR7; RP23, RP25, RP29; RP tests `rp20_subscriptions_listen_result_meta`,
`rp20_external_models_request_id`); `server_info` of the listen-result meta behaves as IR5 and IR8:
`None` when the key is absent and when the stored value does not decode, `set_server_info` stores
`serde_json::to_value(info)` and `server_info` reads it back through `from_value(..).ok()`, stated
as `decodeImplementationOwned (encodeImplementation info)` unopened, `Some(info)` only under the
round trip of the specific value (RPR9; RP26, RP27, `server_info_set_server_info`,
`server_info_set_server_info_of_decode_encode`; RP test `rp20_server_info`); and the logging
builders store as given: `SetLevelRequestParams::new` (lines 2770–2772) and
`LoggingMessageNotificationParam::new` (lines 2815–2822) set `meta` (and `logger`) to `None` and
store the level and the `data` value unchanged (any `Value`, `null` included), `with_logger` stores
any name, and the types are `#[deprecated]` (SEP-2577) but fully functional (RPR12; RP41–RP43; RP
test `rp20_logging`).

In the second half of `model.rs` (decision MHS2; the spec owner classified MHR7, MHR1 and MHR8 as
bugs H62, H63 and H64, MHR4 as part of bug H58, and the others as recorded behaviours; there is no
MHR13): `ServerResult::strip_result_type_for_legacy_peer` (lines 5068–5083) removes the
discriminator only when its bytes are exactly `"complete"` (borrowed or owned; `"Complete"`,
`"complete "`, `""`, `"incomplete"`, `"input_required"`, `"task"` and custom values are kept) and
only on the ten variants `CompleteResult`, `GetPromptResult`, `ListPromptsResult`,
`ListResourcesResult`, `ListResourceTemplatesResult`, `ReadResourceResult`, `ListToolsResult`,
`CallToolResult`, `ListSkillsResult` and `GetSkillResult`; `TaskAckResult`, `GetTaskResult`,
`CreateTaskResult`, `DiscoverResult`, `SubscriptionsListenResult` and `InputRequiredResult` keep
theirs (not optional), and a `CustomResult` keeps any `"resultType"` key through the `_ => return`
arm (line 5080); the doc's reason that results whose discriminator carries meaning are already gated
to `2026-07-28`+ sessions (lines 5052–5054) holds in the server handler only for
`InputRequiredResult`, while `CreateTaskResult` and `GetTaskResult`/`TaskAckResult` are gated by the
tasks capability, so a strict legacy peer may report a completed `tasks/update` or `tasks/cancel` as
failed (MHR2; MH36, its two corollaries, `strip_result_type_for_legacy_peer_task_ack`; MH test
`mh21_strip_result_type`); `fill_missing_cache_hints` (lines 5112–5140) fills seven variants
(`ListToolsResult`, `ListPromptsResult`, `ListResourcesResult`, `ListResourceTemplatesResult`,
`ReadResourceResult`, `ListSkillsResult`, `GetSkillResult`; the doc, lines 5087–5089, names the
first five) only when the discriminator is absent or exactly `"complete"`, keeps a hint the handler
set whatever its value (`u64::MAX`, `Public`), and fills a missing scope with `Private`, although
`CacheScope`'s doc (line 1847) reads an absent scope as `Public`, the more conservative value as the
doc of the function says (lines 5094–5096) (MHR3; MH37 and its corollaries; MH test
`mh21_fill_missing_cache_hints`); the `TryInto<CancelledNotification>` impls of `ServerNotification`
and `ClientNotification` (lines 5145–5165) return `Ok(t)` exactly for `CancelledNotification(t)`,
whatever `t` holds, and `Err(self)` for every other variant, including a `CustomNotification` whose
method is `"notifications/cancelled"`; the SDK uses the conversion only on notifications it sends
itself (`service.rs` lines 1566–1573) (MHR5; MH38, MH39 and their corollaries; MH test
`mh21_try_into_cancelled`); the elicitation wire conversion `TryFrom<ElicitRequestParamsWire>`
(lines 3954–3982) never fails and checks nothing: `Form` and the mode-less `LegacyForm` both become
`FormElicitationParams`, `Url` becomes `UrlElicitationParams` with `url` and `elicitation_id` moved
unchecked, so a client host must check the URL a server asks the user to open (MHR6; MH06,
`try_from_legacyForm`; MH test `mh21_elicit_request_params_try_from`); identifiers are stored
unchecked: `Root::new`, `GetSkillRequestParams::new` and `ReadResourceDirectoryRequestParams::new`
accept any string as `uri` (`""` included; no `SKILL.md` check in `GetSkillRequestParams::new`,
unlike the server's `get_skill` gate, `handler/server.rs` lines 283–289), and `GetTaskParams::new`,
`UpdateTaskParams::new`, `CancelTaskParams::new` any task id, each stored exactly, every other field
`None` (`UpdateTaskParams::new` also stores `input_responses` as given, H64) (MHR9; MH01, MH17–MH19,
MH27, MH29; MH tests `mh21_roots`, `mh21_task_params`, `mh21_skill_and_directory_params`); the
setters replace without checks or merge: each `with_*` setter replaces its one field with
`Some(argument)` and touches no other, a later call replacing an earlier value, `with_meta` (MH03,
MH05, MH09, MH21, MH28, MH31) replaces a previous meta as a whole, dropping keys a host set earlier,
and cannot clear it, and `with_cursor` (MH30) takes the bare value, unlike RP01 (MHR10; the fourteen
setters and their `…_with_…` compositions; MH tests `mh21_roots`, `mh21_elicit_result`,
`mh21_paginated_results`, `mh21_get_prompt_result`, `mh21_task_status_notification_params`,
`mh21_skill_and_directory_params`); the `Default`s of `ListToolsResult`, `ListSkillsResult`
(`paginated_result!`, lines 1940–1944) and `GetPromptResult` (lines 4559–4563) are
`with_all_items(Vec::new())` and `new(Vec::new())`, so they carry `result_type: Some(COMPLETE)`, not
the `None` of a derived `Default` (MHR11; MH10, MH14, MH23 and the identities; MH tests
`mh21_paginated_results`, `mh21_get_prompt_result`); `ClientResult::empty(())` and
`ServerResult::empty(())` are `EmptyResult({})`, the argument ignored, and
`ServerResult::task_ack(())` is `TaskAckResult(TaskAckResult::new())`, with the documented
`COMPLETE` and no meta (MHR12; MH33–MH35; MH test `mh21_empty_results`); stripping is idempotent and
changes only the discriminator of the ten variants (MHR14; `strip_result_type_for_legacy_peer_idem`,
`strip_result_type_for_legacy_peer_eq_self_of_resultTypeField_eq_none`; MH test
`mh21_strip_result_type`); and on the seven cacheable variants a discriminator other than absent or
exactly `"complete"` leaves missing hints missing (lines 5133–5137: "Only complete results are
cacheable"), and filling is idempotent (stated in Lean only) (MHR15; MH37,
`fill_missing_cache_hints_idem`; MH test `mh21_fill_missing_cache_hints`).

In `model/annotated.rs` (decision ANS2; the spec owner classified ANR1 and ANR4 as bugs H65 and H66,
and ANR2, ANR3, ANR5, ANR6 and ANR7 as recorded behaviours): a non-finite priority serializes as
`"priority": null` (serde_json 1.0.158 `ser.rs` lines 155–166, `value/from.rs` lines 42–44; the
field is `Some`, so `skip_serializing_if`, `annotated.rs` line 23, does not skip it), and `null`
reads back as `None` (`json_float::option_f32` through `option_f64`, `serde_impl.rs` lines 30–43),
so `Some(NaN)` and `Some(±inf)` do not round-trip; a received `f64` of magnitude at least
`2^128 − 2^103` narrows to `±inf` (part of the receive side of H65), which re-serializes as `null`
and then reads as `None`, so the sender believes it set a priority and the receiver sees none (or an
infinite one, before re-serialization); an `f64` above `f32::MAX` and below that midpoint narrows to
`f32::MAX`, which serde_json writes `3.4028235e+38` (as a `to_value` result without
`arbitrary_precision`, `3.4028234663852886e+38`) and reads back as `f32::MAX`; the derived
`PartialEq` makes annotations with a NaN priority unequal to themselves, so equality-based
deduplication never matches them (ANR2; patch 02 `an_with_priority` for the stored NaN and
`PartialEq`; upstream test `optional_fields_read_absent_as_none` of `serde_impl.rs` for `null` and
an absent field reading as `None`; the serialization of a non-finite priority, `1e39` read as `inf`
and the `f32::MAX` texts rest on the sources and probes only, no repository test covers them,
decision ANS3); `with_audience(vec![])` stores `Some([])`, not `None`, which serializes as
`"audience": []`, distinct from an absent audience (`skip_serializing_if = "Option::is_none"`, line
18, skips only `None`), and duplicates are kept (`[User, Assistant, User]`); an empty audience is
ambiguous to a host (intended for nobody, or unrestricted) (ANR3; AN01, `with_audience_vec_new`,
`with_audience_default`; patch 02 `an_with_audience`; the serialization rests on the source and a
probe, no patch-02 test, decision ANS3); `with_timestamp` overwrites any earlier `last_modified`,
including a verbatim date-only or invalid string kept by `Deserialize` (upstream tests
`preserves_date_only_last_modified_verbatim`, lines 81–85, and
`invalid_last_modified_string_is_preserved`, lines 106–110), so a proxy or server that re-stamps
forwarded annotations erases the origin's freshness claim, and `lastModified` read from the wire is
unvalidated text, never a checked date (ANR5; AN03, `with_timestamp_with_timestamp`; patch 02
`an_with_timestamp`); `with_timestamp` writes second `60` whenever the `DateTime` carries chrono's
leap-second representation (nanoseconds at least `10^9`; chrono 0.4.46 `format/formatting.rs` lines
529–533), which chrono allows at second 59 of any minute (`naive/time/mod.rs` lines 429–431) and
which `parse_from_rfc3339` produces from `:60` at any minute (`format/parse.rs` lines 229–232), so
the text can have `:60` at an instant that is not a leap second (e.g.
`2025-01-12T15:00:60.500+00:00`), which RFC 3339 allows only at a leap second; `with_timestamp_now`
and `From<SystemTime>` cannot reach it (their nanoseconds stay below `10^9`), only a value built by
the caller or peer text parsed by chrono; by the spec owner's decision of 2026-12-06 it is recorded
under ANR4 and is not part of H66 (Rust evidence only: the chrono sources and a reviewer probe
outside the repository; no patch-02 test, decision ANS3); a strict RFC 3339 validator may reject
such a `lastModified`, and a server that re-stamps timestamps it parsed from peer text with chrono
relays the `:60` unchanged (low); `with_timestamp_now` reads the wall clock
(`Utc::now`, `SystemTime::now()`, not monotonic; chrono `offset/utc.rs` lines 95–99) and panics if
the clock is before 1970 or outside chrono's range (lines 96–98), which is not modelled (inherited
exception (K) of AN04; the model has one reading for every call); `lastModified` is only the
server's clock claim (skewed, stepped back or forged), not a basis for ordering, expiry or security
decisions, and a server with a pre-1970 clock panics when building annotations (ANR6;
`Annotations.with_timestamp_now`; patch 02 `an_with_timestamp_now`, between two readings, assuming
the clock does not step back); and no setter can clear its field: AN01–AN03 always store `some …`
(lines 49, 54, 60), and AN04 through AN03; the routes to `None` are none of them a setter:
deserializing an absent or `null` field (upstream tests `missing_last_modified_is_none` and
`null_last_modified_is_none`, lines 94–104), `for_resource` (`audience: None`, line 44; not a
target), assigning the `pub` field (`#[non_exhaustive]`, line 16, forbids a struct literal outside
the crate, not an assignment), `Option::take` or `mem::take`, and `Default` (AN05); so code that
sanitizes annotations from an untrusted server must use one of these, as replacing the audience with
`vec![]` gives `Some([])` (ANR7, precedents ZR11 and RPR5; AN01–AN03 and the `with_*_default`
compositions; patch 02 `an_with_audience`, `an_with_priority`, `an_with_timestamp`).

In the targeted `transport/` code (decision TRD20, 2026-12-10; the spec owner classified TRSR-A1,
TRSR-A3, TRSR-A4, TRSR-A9 and TRSR-B1 as bugs H77–H81 and the others as recorded behaviours; the
trailing-dot behaviour below is decision TRD22): `EventId::from_str` accepts texts that its
`Display` (`session/local.rs` lines 189–197) never writes, `+5`, `007`, `+1/+2`, `1/02`, while
`1/2/3` fails (the request id `2/3` is not a number) and `/5` and `5/` fail with `Empty` (TRSR-A2;
TR08 `Theorems.local.EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str`);
`validate_custom_header` rejects only `accept`, `mcp-session-id` and `last-event-id` up to ASCII
case: `MCP-Protocol-Version` is reserved but allowed through, as documented (`http_header.rs` line
29), and the SEP-2243 headers `Mcp-Method`, `Mcp-Name` and the prefix `Mcp-Param-` are not reserved
(TRSR-A5; TR01 `Theorems.http_header.validate_custom_header`); cross-reference, found by reading
untranslated code (the client worker is not a target), between TRSR-A5 and TRSR-B7: a user-set
custom `MCP-Protocol-Version` header passes `validate_custom_header` and is sent unchanged on the
initialization requests posted with the custom headers (startup, `streamable_http_client.rs` lines
1231–1240; the fallback, lines 1620–1652; the re-initialization after a session-expired 404, lines
1398–1405 and 1145), while a later initialization request from the handler gets the header of
`request_version_headers` (lines 1704–1709, 79–90); after an initialization response the client
passes its custom headers as the `base` of `negotiate_version_headers` (TR43; lines 1158, 1291,
1679–1682), which replaces the entry only when the server's version text is a valid header value
(lines 129–131), so otherwise the user's value is kept until a request whose `_meta` carries a
version with a valid header text replaces it (lines 79–90, 1698–1718), and the non-legacy startup
takes its headers from `request_version_headers` instead (lines 1239–1248, 1290–1294) (TRSR-B7; TR43
`Theorems.streamable_http_client.negotiate_version_headers`); `quality_is_acceptable` refuses only
the weights `0`, `0.`, `0.0`, `0.00`, `0.000`, so a malformed or out-of-range weight (`0.0000`,
`00`, `+0`, `-0`, `0e0`, `.0`, `2`, `abc`) is acceptable, as the comment of `tower.rs` lines 97–100
intends (TRSR-A6; TR11 `Theorems.tower.quality_is_acceptable`); `accepted_media_types` keeps an
empty entry as an empty essence (`a,,b`, `a,`), neither lowercases an essence nor checks it is
`type/subtype` (`text/html foo` is an item), accepts a parameter without `=`, recognises a `q`
parameter after trimming and in either case (`Q=0` excludes), requires every `q` parameter of an
entry to be acceptable, and skips an `Accept` value with a byte that is not valid header text (a
control byte other than tab, DEL, or a byte from 0x80, obs-text) entirely (TRSR-A7; TR13
`Theorems.tower.accepted_media_types`); `validate_protocol_version_header` rejects a value that is
not valid header text even when `allow_unknown` is set (the encoding check comes first, lines
439–449), inspects only the first `MCP-Protocol-Version` value, compares exactly (no trimming,
case-sensitive) and treats an empty value as unknown (TRSR-A8; TR14
`Theorems.tower.validate_protocol_version_header`); `jsonrpc_http_status` sends every JSON-RPC error
with status 200 unless it is `UNSUPPORTED_PROTOCOL_VERSION`, `MISSING_REQUIRED_CLIENT_CAPABILITY`,
`HEADER_MISMATCH` (400), `METHOD_NOT_FOUND` (404) or `INVALID_PARAMS` with malformed `_meta` (400),
so `INVALID_REQUEST`, `PARSE_ERROR`, `INTERNAL_ERROR` and `INVALID_PARAMS` with well-formed `_meta`
get 200, and legacy requests bypass it (the comment of line 796) (TRSR-A10; TR19
`Theorems.tower.jsonrpc_http_status`); without `max_delay` the exponential delay grows to the base
times `u32::MAX`, saturated at `Duration::MAX`, about 136 years for the default base of one second,
and the `Default` sets no `max_delay` (TRSR-B2; TR31, TR33
`Theorems.client_side_sse.ExponentialBackoff.Insts.CoreDefaultDefault.default`); `max_times =
Some(0)` never retries and `None`, the `Default` of both policies, retries forever (TRSR-B3; TR30,
TR31, TR33, TR34); `HttpStatusError::new` keeps a `Retry-After` text of at most 128 bytes, drops a
longer one, does not otherwise check it, and does not restrict the status (TRSR-B4; TR35
`Theorems.streamable_http_client.HttpStatusError.new`); `json_rpc_body_preview` gives the same
preview text, `<empty>`, for an empty body (`Borrowed`) and for a body of those seven bytes
(`Owned`) (TRSR-B5), and the `String::from_utf8_lossy` text of a non-JSON server body cut to its
longest prefix of whole chars of at most 256 bytes (TRSR-B6; TR38
`Theorems.streamable_http_client.json_rpc_body_preview`); `normalize_host` removes every leading and
trailing `[`, then every leading and trailing `]`, so both trims act at both ends (TRSR-B8; TR20
`Theorems.tower.normalize_host`, `Defs.Tower.normalizeHost`); `parse_allowed_authority` falls back
to the whole trimmed entry as a host without port when `Authority::try_from` refuses it (TRSR-B9;
TR22 `Theorems.tower.parse_allowed_authority`); `host_is_allowed` admits every host for an empty
list (TRSR-B10), and an entry with a port never admits a host without one, no default port being
applied (TRSR-B13) (TR23 `Theorems.tower.host_is_allowed`); a `Host` with a trailing dot
(`localhost.`) is refused by the entry `localhost` (an empty list admits it, TRSR-B10), as host
matching is exact after the normalisation of TR20, which removes no trailing dot, and origin
matching likewise (TR26); this fails closed (decision TRD22; TR23, TR26); `parse_origin_value` does
not look at the path, query or user information of the value (TRSR-B11; TR24
`Theorems.tower.parse_origin_value`); `parse_allowed_origin` trims the entry and strips one `:*`,
then parses the rest with TR24, which trims again, and gives `None` for `null:*` and for a rest with
a port (TRSR-B12; TR25 `Theorems.tower.parse_allowed_origin`); and `origin_is_allowed` admits
nothing for an empty list, while its caller `validate_origin_header` (lines 1357–1363; HV04
`Theorems.tower.validate_origin_header`, about the copy with patch 27) accepts every request for an
empty list unless `config.validate_empty_origin_allowlist` is set (TRSR-B14; TR26
`Theorems.tower.origin_is_allowed`).

In the `Host` and `Origin` checks of `transport/streamable_http_server/tower.rs` (decisions HVD7,
2026-12-17, and HVD10, 2026-12-18; the spec owner classified O4 of translation patch 27, but for its
second half (HVD10), as bug H91, the `Host` half of O1 as H92, O2 as H93 and the user-information
half of O9 as H94, and the following as recorded behaviours; the observations with their sources are
in `trusted/evidence/README.md`, "Observations for the owner (patch 27)"): of several `Origin`
headers only the first is read (O1; HV04; a browser sends one); an empty `allowed_hosts` lets every
well-formed host pass, with no warning, and a list of blank entries lets none (O3; HV05, HV07,
HV08); `null` is compared with the entry `null` only (O5; HV04); a request without an `Origin`
passes also when the check is on, with a non-empty list or the enforcement flag (lines 1364–1366, as
the field's documentation says, line 257; the second half of O4, decision HVD10; C3
`Theorems.tower.validate_origin_header_spec_of_firstHeaderValue_eq_none`; the MCP specification
requires the 403 for an `Origin` that is present and invalid); a `Host` entry without a port lets
every port pass and one with a port refuses a `Host` without one, while an `Origin` without a port
gets the scheme's default (O6; TR23, TR26); names and addresses are compared as text, so a trailing
dot or another spelling of an IPv6 address is refused (O7, O8); a comma is part of a host name (O9);
a missing, undecodable or malformed `Host` gets a 400 with a content type, every other refusal a 403
without one (O10; HV01, HV02, HV05); an `Origin` that names the request's own host is not excused
(O11; HV05); the "encoding" refusals cover valid UTF-8 outside ASCII (O12; HV03, HV04); and the
setters store every text without an error (O13; HV07, HV09).

In the protocol-header checks of `transport/streamable_http_server/tower.rs` (decisions PHD13,
2026-12-19, and PHD28, 2026-12-20; the spec owner classified the observation O1 of the PH hunks of
translation patch 27 as bug H97, O9 with O10 as H98 and O12 as H99, and the following as recorded
behaviours; the observations with their sources are in `trusted/evidence/README.md`, "Observations
for the owner (PH hunks of patch 27)"; the statements are internal, `Theorems.tower.…`): a first
`MCP-Protocol-Version` value that is not visible ASCII counts as absent in PH02 and PH11 and as
present in PH03, and is refused by PH01 and by TR14, which PH08 runs first (O2; PH01, PH02, PH03,
PH08, PH11); PH01 says "not valid UTF-8" also for valid UTF-8 outside visible ASCII (O3; PH01); a
`server/discover` request without a `_meta` version needs the `_meta` protocol fields in PH02
whatever the header, is exempt from PH04 and needs the header in PH03 when
`stateless_protocol_metadata_required` is set, and with a `_meta` version its version is compared
with the header like any request's and its client capabilities are not checked (O4; PH02, PH03,
PH04); notifications, responses and errors are exempt from PH02 and PH04, the `_meta` version of a
notification is never compared with the header, and PH11 checks notifications, with no id in its
error (O5; PH02, PH04, PH09, PH11); `ClientJsonRpcMessage` has no batch variant, and how a batch
body fails before these checks was not measured (O6, from reading); PH02 compares the `_meta`
version of a request with the header text whatever the version, and the messages of PH02, PH01 and
PH11's `initialize` branch (lossily) repeat the header text (O7; PH01, PH02, PH11); header names
match in any ASCII case, values byte for byte (O8; PH01, PH02, PH11); the version of an `initialize`
request is checked against its header only by PH01, which accepts any version the header repeats,
also an unknown one (TR14 admits it when the request has a `_meta` version, as PH09 reads the
`_meta` of an `initialize` request too), and PH11 checks only its `Mcp-Method` values (O11; PH01,
PH08, PH09, PH11; the two modes of `handle_post` from reading); PH08 finds every `initialize`
request that passes TR14 and PH01 legacy, whatever its version, and for another request the `_meta`
version decides before the header, with 2025-03-26 when there is neither (O13; PH08, PHC5); in
stateless mode PH11, PH02 and PH04 run after `get_service`, and with `legacy_session_mode` TR14 and
PH02 run twice on some paths (O14, from reading); a JSON-RPC error body has no `id` member when the
id is `None` (O15; PH05–PH07); a request whose `_meta` lacks no key required for 2026-07-28 (a text
version and capabilities that decode) is not legacy, even with the `_meta` version `2025-06-18`
(O16; PH08); the order of PH02 and PH11 depends on the mode, so one request can get the refusal of
either (O17, from reading); a notification with the method `tools/call` gets the checks of the tail
of PH11 like a request of that method, and a refusal has no id (O18; PH11 for every outcome of the
opaque `ExtModel.toolsCallName`; test `ph_standard_headers`); a `tools/call` request whose
`params.name` is not text deserializes as a `CustomRequest`, PH11 looks up no schema for it, and it
passes PH11 above the gate with `Mcp-Method` alone (O19; the lookup from `ph_standard_headers`, the
rest from reading); a request with the method `initialize` or `server/discover` whose `params`
deserialize only as a `CustomRequest` is not that request for the checks: no PH01, none of the rules
and exemptions of PH02–PH04 and PH08 for the handshake or the discover request, and PH11 sends it to
the tail (O20, from reading, decisions PHD23, PHD25; the mechanism of O19); above the gate of PH11 a
client response or error passes with no check (O21, from reading; case 3 of PH11); and PH11 passes,
without calling the schema closure or checking the headers, a message whose `serde_json::to_value`
fails, which fails open but is probably unreachable for a message parsed from JSON (O22, from
reading, not measured, decision PHD27; in the statements the `none` outcome of the opaque
`ExtModel.toolsCallName` and `ExtModel.standardHeadersOutcome`).

In the enterprise-managed checks of `transport/auth/enterprise.rs` (decision EMD17, 2026-12-23; no
bug was found: the spec owner classified the observations O1–O5, O8–O15 and O25 of translation patch
28 as recorded behaviours, and O6, O7 and O16–O24, which concern code outside the covered targets,
stay neutral facts, EMD9, EMD17; the observations with their sources are in
`trusted/evidence/README.md`, "Observations for the owner (patch 28)"; the statements are internal,
`Theorems.enterprise.…`): EM01 checks the URL after parsing, so the scheme is compared after the
parser lowercased it (O1; EM01, the lowercasing from a test); the only loopback domain is
`localhost`, in any letter case and also in the fullwidth letters that the parser maps to it, while
`localhost.`, subdomains and other names are not loopback (O2; EM01, EMC1, `isEndpointLoopback`, the
parser's mapping from a test); every IPv4 address of 127.0.0.0/8 is loopback, also in the parser's
other notations, and `0.0.0.0` is not (O3; EM01, EMC1, the parser's notations from a test); the only
loopback IPv6 address is `::1`; the IPv4-mapped and IPv4-compatible forms of the IPv4 loopback
address are not loopback (O4; EM01, EMC1, the parser's part from a test); some repairs of the `url`
parser are accepted (O5; from a test, the parser being opaque); any username, any password and any
fragment, also an empty fragment, are refused, while an empty userinfo is dropped by the parser and
accepted (O8; EM01, the parser's part from a test); a query and any port are accepted (O9; EM01);
`is_scope_token` accepts exactly the non-empty strings of the bytes 0x21, 0x23–0x5B and 0x5D–0x7E,
the `NQCHAR` of RFC 6749 section 3.3 (O10; EM02); `parse_scope` returns `None` for the empty string
and for leading, trailing or doubled spaces, so an empty `scope` value is malformed rather than an
empty set (O11; EM03, EMC4), when a part repeats (O12; EM03), and for a part with a byte outside
`NQCHAR`, such as a tab, a newline or a no-break space (only the space separates) (O13; EM03);
`Resource::is_exact` of `Multiple` holds only for a list of exactly one element equal to the
expected text (O14; EM04, EMC5), and both arms compare bytes, nothing trimmed or case-folded (O15;
EM04); and EM01 does not restrict the host of an `https` URL (O25; EM01, EMC2).

In the synchronous helpers of `handler/server/skill_catalog.rs` (decision SCD15, 2026-12-25; no bug
was found: the spec owner classified the observations O1–O3, O5–O9 and O11 of translation patch 29
as recorded behaviours, and O4, O10 and O12–O15, which concern code outside the covered targets (but
for the clause of O13 that SC07 states: the message of `check_walked` names the first `Unsupported`
entry; the walk part of O13 rests on reading, SCD18), stay neutral facts, SCD7, SCD8, SCD15; the
observations with their sources are in `trusted/evidence/README.md`, "Observations for the owner
(patch 29)"; the statements are internal, `Theorems.skill_catalog.…`): `parent` and `file_name`
split at the last `/` only, and a path without `/` is its own file name (O1; SC01, SC02, SCC1);
`uri_of` keeps the ASCII letters and digits and `-`, `.`, `_`, `~`, `/` and writes every other byte
as `%` and two upper-case hexadecimal digits, each byte of a multi-byte UTF-8 character separately
(O2; SC03, SCC3); `uri_of` is injective: a kept byte is never `%`, so the URI determines the path
byte by byte (O3; SCC2, SCC3); `mime_type_of` uses only the text after the last `.` of the file
name, lowered in ASCII only (O5; SC05); `is_textual` compares case-sensitively and without
parameters, so `application/json;charset=utf-8` is not textual (O6; SC04); `is_manifest` holds for
any entry that is not a directory, also an `Unsupported` one, whose file name is exactly `SKILL.md`
(O7; SC06); both limits of `check_walked` are inclusive (512 files and 16777216 bytes are accepted),
directories are neither counted nor summed, and an `Unsupported` entry is refused before the limits
(O8; SC07); the byte total of `check_walked` is a `u64` sum, and in the translated configuration
(overflow checks on) sizes whose total exceeds `u64::MAX` make it panic (O9; SCC4 and the premise
`h_sum` of SC07, decisions SCD10, SCD13); and `directory_child` gives a file the size of the bytes
held in the snapshot, not the size the walk recorded (O11; SC08, SCC5).

In the x-mcp-header annotation checks and request helpers of `transport/common/mcp_headers.rs`
(decision PAD19, 2026-12-28; no bug was found: the spec owner classified the observations O1–O9, O12
and O15 of translation patch 30 as recorded behaviours, and O10, O11, O13 and O14, which concern
code outside the covered targets, stay neutral facts, PAD19; O4 gained one neutral sentence, PAD20;
the observations with their sources are in `trusted/evidence/README.md`, "Observations (patch 30)";
the statements are internal, `Theorems.mcp_headers.…`): the off-chain scan treats the values of
`$defs`, `definitions`, `dependencies`, `dependentSchemas` and `patternProperties`, when they are
objects, as maps whose member values are subschemas off the chain (the member names are not tested),
skips the values of `default`, `const`, `enum`, `examples` and `dependentRequired`, and scans the
value of every other key, also of unknown keys and of keys that differ from `x-mcp-header` only in
case, as a subschema off the chain; only `properties` keeps the chain, and a value of `properties`
that is not an object is not scanned, so an annotation inside it is neither refused by PA01 nor
collected by PA02 (O1; PA05–PA07, PAC3, PA02, PA03, PA01, PAC4, and through PA02 PA04 and PAC5); an
annotation inside `$defs` or `definitions` is refused with the off-chain message whether or not a
property refers to it, and a `$ref` is not followed (O2; PA05–PA07, PAC3, PA01, PAC4); PA02 and PA03
collect an annotation whatever its JSON value, PA01 refuses a value that is not a string and the
empty string, PA04 keeps exactly the annotations whose value is a non-empty string, without the
token, duplicate and type checks of PA01, and no value is trimmed (O3; PA02, PA03, PA04, PA01, PAC4,
PAC5); the duplicate check compares the annotations after `to_ascii_lowercase`, after the token
check, so every compared annotation is ASCII, and its message names the later annotation as written
(O4; PA01, PAC4); PA01 uses one `seen` set for the whole schema, filled in the order of PA02 (each
`properties` map in ascending byte order of its keys, `Map` being a `BTreeMap` in the translated
configuration, a property before the properties nested in it), so of two annotations equal up to
ASCII case the later one is reported, with its full path, the property names joined with `.` as
written (O5; PA02, PA03, PA01, PAC4, and through PA02 PA04 and PAC5); the type check accepts exactly
the `type` texts `string`, `integer` and `boolean` (case-sensitive), refuses any other text, a list
of types, another JSON value and a missing `type`, and consults no other keyword of the property
schema (O6; PA01, PAC4); PA01 checks the root annotation, then the off-chain scan, then each
annotation in the order of PA02 (string, non-empty, token, duplicate, type), and returns the first
failure (O7; PA01, with PAC4 for context); PA08 reads `params.name` for `tools/call` and
`prompts/get`, `params.uri` for `resources/read`, `resources/subscribe` and `resources/unsubscribe`
and `params.taskId` for `tasks/get`, `tasks/update` and `tasks/cancel`, compares the method exactly
(case and spaces included), gives `None` for every other method, for absent `params`, `params` that
are not an object, a missing key and a value that is not a string, and returns a string as it is,
its letter case and spaces kept (O8; PA08); PA09 writes a string as it is, a boolean as `true` or
`false` and a number by `Display` of `serde_json::Number`, in the translated configuration (without
`arbitrary_precision`) from the `u64`, `i64` or `f64` the number holds, and gives `None` for `null`,
arrays and objects (O9; PA09); PA01 bounds neither the number of annotations nor the length of an
annotation, of a property name or of a path (O12; PA01, PAC4); and PA10 follows object members only,
each step by its exact key (case and spaces at the ends included): the empty path gives the
arguments themselves, a missing key gives `None`, and a step into an array or into a scalar gives
`None` (O15; PA10, PAC1, PAC2). For a schema that PA01 accepts, PAC5 states that PA04 keeps every
annotation of PA02, in order, as its path and its header as written, and that these headers are
pairwise distinct up to ASCII case (PAD17); the header name that `standard_request_headers` builds
is `Mcp-Param-` followed by the annotation as written (O4), and `http::HeaderName::from_bytes` (http
1.6.0) lower-cases it, so header names compare case-insensitively (O4, PAD20). Neutral facts outside
the covered targets: neither `standard_request_headers` nor `validate_request_headers` compares an
argument with the `type` of its property, and an array or object at the annotated path gives no
header (O10); `standard_request_headers` leaves a header out without an error when
`HeaderName::from_bytes` refuses its name or `HeaderValue::from_str` its value (O11); the client
checks tool schemas only for protocol versions from `STANDARD_HEADERS` on: it removes from a
`tools/list` result every tool whose input schema PA01 refuses, caches by name the schema of every
tool it accepts, and builds the `Mcp-Param-*` headers of a `tools/call` from the cached schema of
the named tool, and from none when no schema is cached (O13); the server checks the headers of a
`tools/call` against the input schema of its own tool, on which PA01 is not run, and
`validate_request_headers` treats a `null` argument as an absent one (O14).

Agent-safety notes on the `transport/` cycle (notes from the reviews, not findings, and not
classified): server-chosen text reaches the client's error values, a `Retry-After` text of up to 128
bytes (TR35, TRSR-B4) and up to 256 bytes of a non-JSON body (TR38, TRSR-B6), where a host may show
it to an LLM; the SSE retry policies retry forever with no limit by default (TR33, TR34, TRSR-B3);
the client takes the server's `protocolVersion` from the initialization response as given
(`negotiate_version_headers`, line 127), not checked against `ProtocolVersion::KNOWN_VERSIONS`, and
sends it as its `MCP-Protocol-Version` header when it is a valid header value (TR43); session
recovery after a session-expired 404 re-initializes with the saved initialize request and the
configured custom headers and replaces the negotiated version and headers by those of the new
response (`streamable_http_client.rs` lines 1398–1405, 1425–1427; TR43), so a version a request set
through `_meta` (lines 1698–1718) is dropped; and TR03 says nothing about whether session ids are
unpredictable (the model has one opaque value, `ExtModel.uuidRandomBits`; that Rust's ids differ and
that their random bits vary is tested in Rust only, the quality of the random source is not
covered).

In the `Router` code of `handler/server/router.rs` (decision RTD11, 2026-12-13; the spec owner
classified RTD3 items 1 and 5–8 with the `resultType` half of RTSR-1 as bug H83, RTD3 item 9 as H84,
RTD3 item 3 as H85, and the following as recorded behaviours): the `tools/list` and `prompts/list`
arms of `Router::handle_request` do not read the request's parameters (the patterns
`ClientRequest::ListToolsRequest(_)` and `ClientRequest::ListPromptsRequest(_)`, upstream lines 119
and 142), so a cursor sent by the client is ignored, and their answer has `next_cursor: None`, the
whole list as one page (RTSR-2, from reading; RT01 `Theorems.router.list_tools_result` and RT02
`Theorems.router.list_prompts_result` state `next_cursor` `None` for the helpers of patch 24);
`Router`'s `Service::get_info` (lines 153–160) always returns the tools capability with
`list_changed: Some(true)`, also when the handler's `get_info` declares none or `Some(false)`, and
leaves the prompts capability as the handler set it (RTSR-3, RTD3 item 2; RT03
`Theorems.router.mark_tools_list_changed` for the helper of patch 24; patch-02 test
`rt_get_info_marks_tools_list_changed`); and no SDK serving path shows that value to a client (RTD3
item 4, from reading): `initialize` and `discover` are forwarded to the handler (`router.rs` line
149) and answered from the handler's own `get_info` (`handler/server.rs` lines 135–138 and 139–140;
the default methods at lines 384–385, 427–431 and 454–462), `service/server.rs` has no call of
`get_info`, `serve_directly` passes it only to the no-op default `configure_direct_peer`
(`service.rs` lines 1331 and 134), and the SDK's streamable HTTP server cannot serve a `Router`:
`StreamableHttpService` requires `S: ServerHandler` (`transport/streamable_http_server/tower.rs`
lines 1495–1498 and 1549–1551), which `Router<S>` does not implement (in a reviewer's scratch
session the routed server answered `initialize` with `"capabilities":{}`, and a reviewer's scratch
compile of `StreamableHttpService::new` with a `Router` fails with E0277).

In the `ToolRouter` registration code of `handler/server/router/tool.rs` (decisions TRRD10,
2026-12-14, and TRRD17, 2026-12-15; the spec owner classified the observations O1 and O5 of
translation patch 25 as bugs H87 and H88, the spec-stage finding TRRSR-2 as part of H87, and the
following as recorded behaviours): `merge` (lines 442–447), and through it `Add` (610–613) and
`AddAssign` (620–622), takes the other router's routes and disabled names but keeps self's
`notifier` and `transparent_when_not_found` (O2; patch-02 tests `trr_merge_unions_and_replaces` for
`merge` and, in part, `trr_add_and_add_assign_merge` for `Add` and `AddAssign`; TRR04, TRR15,
TRR16); `disable_route` calls the notifier before it inserts the name into the disabled set (lines
474–478) and `enable_route` after it removes the name (484–487), so a callback that inspected the
router synchronously would see the old state on disable and the new one on enable; the SDK's
callbacks only spawn a task, and the router is mutably borrowed during the call (O3, from reading);
and `with_disabled` (503–506) hides a tool like `disable_route` but never calls the notifier (O4;
patch-02 test `trr_with_disabled_hides_without_notifying`; TRR10
`Theorems.tool.ToolRouter.with_disabled`); and, found at the spec stage (TRRSR-1, decision TRRD17,
from reading; cross-reference H85), `a + b` keeps the left operand's notifier (a consequence of O2),
so `other + router.tool_router`, or assigning to the public field `router.tool_router` a router that
does not carry its notifier, drops the deferred notifier that `Router::new` installs (`router.rs`
lines 32–34), while `router.tool_router += other` and `router.tool_router + other` keep it; later
changes of the tool list are then notified by the router only through the notifier the result
carries, if any (cited in the docstrings of TRR04 `Theorems.tool.ToolRouter.merge`, TRR11
`Theorems.tool.ToolRouter.set_notifier`, TRR12 `Theorems.tool.ToolRouter.clear_notifier`, TRR15
`Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add` and TRR16
`Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign`).

In the `PromptRouter` registration code of `handler/server/router/prompt.rs` (decision PRRD12,
2026-12-16; the spec owner classified the observations O1 and O11 of translation patch 26 as bug
H90, O2 and O3 as bug H89, and the following as recorded behaviours): `list_all` sorts by
`String::cmp`, byte order and case-sensitive (line 193; O4; patch-02 test
`prr_list_all_sorted_by_name_bytes`; PRR07), and `Router`'s `prompts/list` returns the whole list
(`router.rs` 142–147, from reading); `has_route` and `remove_route` match the key byte for byte, and
removing a name that is no key reports nothing (168–174; O5; `prr_remove_route_and_has_route`;
PRR05, PRR06); adding, removing or merging prompts sends no `notifications/prompts/list_changed`:
`PromptRouter` has no notifier field (108–113), and nothing promises it by default: clients see the
handler's own `get_info`, whose default (`handler/server.rs` 664–666) and macro-generated form
(`rmcp-macros/src/tool_handler.rs` 140–142) leave `prompts.list_changed` unset, and
`Router::get_info` sets only `tools.list_changed` (`router.rs` 153–160); a handler that declares it
(`enable_prompts_list_changed`) must send the notification itself, with
`Peer::notify_prompt_list_changed` (`service/server.rs` line 958) or, on a `subscriptions/listen`
stream, `SubscriptionSink::notify_prompt_list_changed` (lines 275–283), or its clients keep a stale
prompt list (O6, from reading; cross-reference H85); the not-found error of `get_prompt` echoes the
requested name at any length and lists every registered prompt name (lines 180–187; O7, from
reading); the `Debug` of `PromptRoute` prints only `name`, `description` and `arguments` (16–24; O8,
from reading); clones of a router share the handlers (lines 29, 126; O9, from reading); and
`IntoIterator` yields the routes in the unspecified order of the hash table (131–138; O10, from
reading). O7–O10 concern functions that are not targets.
