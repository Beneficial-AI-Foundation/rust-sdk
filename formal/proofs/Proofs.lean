/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Proofs.Model.RequestStateWire.Common
public import Proofs.Model.RequestStateWire.B64Len
public import Proofs.Model.RequestStateWire.KeyLengthOk
public import Proofs.Model.RequestStateWire.CheckKidLen
public import Proofs.Model.RequestStateWire.BytesEq
public import Proofs.Model.RequestStateWire.NextDot
public import Proofs.Model.RequestStateWire.ComponentCount
public import Proofs.Model.RequestStateWire.VersionOf
public import Proofs.Model.RequestStateWire.ParseRs1
public import Proofs.Model.RequestStateWire.ParseRs2
public import Proofs.Model.RequestStateWire.TranscriptV1
public import Proofs.Model.RequestStateWire.TranscriptV2
public import Proofs.Model.RequestStateWire.DecodeExpiry
public import Proofs.Model.RequestStateWire.IsExpired
public import Proofs.Model.RequestStateWire.OpenFrame
public import Proofs.Model.RequestStateWire.Frame
public import Proofs.External.Base64
public import Proofs.External.String
public import Proofs.External.Option
public import Proofs.External.Net
public import Proofs.External.IntParse
public import Proofs.External.Prim
public import Proofs.External.Skill
public import Proofs.External.MetadataResolver
public import Proofs.External.Auth
public import Proofs.External.Base64Std
public import Proofs.External.ElicitationSchema
public import Proofs.External.Std
public import Proofs.External.Iter
public import Proofs.External.Byte
public import Proofs.External.WP
public import Proofs.External.Cow
public import Proofs.External.Sort
public import Proofs.External.Meta
public import Proofs.External.Task
public import Proofs.External.Resource
public import Proofs.External.Vec
public import Proofs.External.Json
public import Proofs.External.Chrono
public import Proofs.External.CharUtf8
public import Proofs.External.Http
public import Proofs.External.Enterprise
public import Proofs.Model.RequestState.Common
public import Proofs.Model.RequestState.OpenAuthenticatedBody
public import Proofs.Model.RequestState.ValidateKeyLength
public import Proofs.Model.RequestState.ValidateConfigKid
public import Proofs.Model.RequestState.B64Len
public import Proofs.Model.RequestState.OpenAt
public import Proofs.Model.RequestState.SealRs1
public import Proofs.Model.RequestState.SealRs2
public import Proofs.Model.RequestState.OpenRs1At
public import Proofs.Model.RequestState.Rs1FallbacksVerify
public import Proofs.Model.RequestState.OpenRs2At
public import Proofs.Model.RequestState.Roundtrip
public import Proofs.Model.RequestState.Public
public import Proofs.Model.RequestState.Keyring
public import Proofs.Model.RequestState.Seal
public import Proofs.Model.RequestState.OpenJson
public import Proofs.Model.RequestState.NewWithKeyring
public import Proofs.Model.JsonRpcMessage
public import Proofs.Model.NumberOrString
public import Proofs.Model.Task
public import Proofs.Model.SamplingContent
public import Proofs.Model.Reference
public import Proofs.Model.Skill.Common
public import Proofs.Model.Skill.Basic
public import Proofs.Model.Skill.Verify
public import Proofs.Model.Skill.Model
public import Proofs.Model.Skill.ValidateHelpers
public import Proofs.Model.Skill.Validate
public import Proofs.Model.ElicitationSchema.Common
public import Proofs.Model.ElicitationSchema.Primitive
public import Proofs.Model.ElicitationSchema.Enum
public import Proofs.Model.ElicitationSchema.Schema
public import Proofs.Model.Meta.Common
public import Proofs.Model.Meta.MetaObject
public import Proofs.Model.Meta.RequestMetaObject
public import Proofs.Model.Meta.NotificationMetaObject
public import Proofs.Model.Task.Common
public import Proofs.Model.Task.Builders
public import Proofs.Model.Task.DetailedTask
public import Proofs.Model.Task.Results
public import Proofs.Model.Tool
public import Proofs.Model.Resource
public import Proofs.Model.Content
public import Proofs.Model.Prompt
public import Proofs.Model.Mrtr
public import Proofs.Model.Capabilities
public import Proofs.Model.Completion
public import Proofs.Model.Subscriptions
public import Proofs.Model.Initialization
public import Proofs.Model.Sampling
public import Proofs.Model.ToolCall
public import Proofs.Model.ReqParams
public import Proofs.Model.ModelRest
public import Proofs.Model.Annotated
public import Proofs.Model.ErrorData
public import Proofs.Handler.Server.ToolNameValidation
public import Proofs.Handler.Server.Tool
public import Proofs.Handler.Server.Prompt
public import Proofs.Handler.Server.Router.Tool
public import Proofs.Handler.Server.Router.Prompt
public import Proofs.Handler.Server.Router
public import Proofs.Handler.Server.SkillCatalog
public import Proofs.Service.Server
public import Proofs.Transport.ClientSideSse
public import Proofs.Transport.AsyncRw
public import Proofs.Transport.Tower
public import Proofs.Transport.Auth
public import Proofs.Transport.MetadataResolver.Common
public import Proofs.Transport.MetadataResolver
public import Proofs.Transport.AuthMetadata.Common
public import Proofs.Transport.AuthMetadata
public import Proofs.Transport.McpHeaders.Common
public import Proofs.Transport.McpHeaders
public import Proofs.Transport.McpHeaders.ParamHeaders
public import Proofs.Transport.TransportServer
public import Proofs.Transport.TransportClient
public import Proofs.Transport.TowerChecks
public import Proofs.Transport.TowerProtocol
public import Proofs.Transport.Enterprise
public import Proofs.Defs.Sse
public import Proofs.Defs.Net
public import Proofs.Defs.MetadataResolver
public import Proofs.Defs.AuthMetadata
public import Proofs.Defs.McpHeaders
public import Proofs.Defs.Methods
public import Proofs.Defs.Tower
public import Proofs.Defs.Text
public import Proofs.Defs.HttpHeader
public import Proofs.Defs.TowerHttp
public import Proofs.Defs.TowerAllowlist
public import Proofs.Defs.TowerChecks
public import Proofs.Defs.TowerProtocol
public import Proofs.Defs.Enterprise
public import Proofs.Defs.TransportClient
public import Proofs.Defs.ElicitationSchema
public import Proofs.Defs.Meta
public import Proofs.Defs.Task
public import Proofs.Defs.Handler
public import Proofs.Defs.ToolRouter
public import Proofs.Defs.SkillCatalog
public import Proofs.Defs.ParamHeaders
public import Proofs.Internal.External
public import Proofs.Internal.Model
public import Proofs.Internal.Model.RequestState
public import Proofs.Internal.Model.RequestStateWire
public import Proofs.Internal.Model.Skill
public import Proofs.Internal.Model.ElicitationSchema
public import Proofs.Internal.Model.Meta
public import Proofs.Internal.Model.Task
public import Proofs.Internal.Model.Content
public import Proofs.Internal.Model.Prompt
public import Proofs.Internal.Model.Mrtr
public import Proofs.Internal.Model.Capabilities
public import Proofs.Internal.Model.Annotated
public import Proofs.Internal.Handler.Server.ToolNameValidation
public import Proofs.Internal.Service.Server
public import Proofs.Internal.Handler.Server.Router.Tool
public import Proofs.Internal.Handler.Server.Router.Prompt
public import Proofs.Internal.Handler.Server.Router
public import Proofs.Internal.Handler.Server.SkillCatalog
public import Proofs.Internal.Transport.Common.ClientSideSse
public import Proofs.Internal.Transport.AsyncRw
public import Proofs.Internal.Transport.StreamableHttpServer.Tower
public import Proofs.Internal.Transport.Auth
public import Proofs.Internal.Transport.Auth.MetadataResolver
public import Proofs.Internal.Transport.Auth.AuthMetadata
public import Proofs.Internal.Transport.Auth.Enterprise
public import Proofs.Internal.Transport.Common.McpHeaders
public import Proofs.Internal.Transport.Common.HttpHeader
public import Proofs.Internal.Transport.StreamableHttpClient

@[expose] public section

/-!
# Proofs

Root of the `Proofs` library: spec theorems and the laws of the external models (plan Section 5).
Maintained by hand; a proof module is added here only once its proof is complete
(formal/CONTRIBUTING.md, "Library roots"). Imports the `request_state_wire`
proofs (S06, S10): `Common` and the 15 target modules; the laws of the
external models (S08, S09: `Proofs.External.*`); and the `request_state` proofs of E01–E04
(S07), E07/E08 (S11), E09a/E09/E10 (S13), E11 (S14) and the round trips (S15, `Roundtrip`), with the
slice-iterator helper `Proofs.External.Iter`.

Phase 2 (2026-11-24, S28–S32): `Proofs.Model.{JsonRpcMessage, NumberOrString, Task,
SamplingContent, Reference}` (M01–M14, the joint lemmas, C03), `Proofs.Transport.{ClientSideSse,
AsyncRw, Tower, Auth}` (T01–T08, A01–A03, C01, C02, C04, C05); the S27 law relating the integer
parser model to `Defs.parseI64` is in `Proofs.External.IntParse`.

Skills (2026-11-25): `Proofs.Model.Skill.{Common, Basic, Verify, Model, ValidateHelpers,
Validate}` (K01–K20 of `skill.rs`, their corollaries, compositions and model consequences; specs
and proofs signed off / reviewed 2026-11-25), with the external-model laws in
`Proofs.External.Skill`.

OAuth metadata address policy (2026-11-26): `Proofs.Transport.MetadataResolver.Common` and
`Proofs.Transport.MetadataResolver` (N01, N03–N11 of `transport/auth/metadata_resolver.rs`, the
laws of `Defs.MetadataResolver` and the compositions; statements signed off 2026-11-26), restated
in `Proofs.Internal.Transport.Auth.MetadataResolver`.

OAuth metadata URL and issuer checks (2026-11-27): `Proofs.Transport.AuthMetadata.Common` and
`Proofs.Transport.AuthMetadata` (A04–A10 of `transport/auth.rs` through patch 06, the laws of
`Defs.AuthMetadata` and the compositions; statements signed off 2026-11-27), restated in
`Proofs.Internal.Transport.Auth.AuthMetadata`, with their definitions in
`Proofs.Defs.AuthMetadata`; the law `trimWhitespace_utf8Bytes` of the `str::trim` model is in
`Proofs.External.Auth`, restated in `Proofs.Internal.External`.

SEP-2243 header-value encoding (2026-11-28): `Proofs.Transport.McpHeaders.Common` and
`Proofs.Transport.McpHeaders` (G01–G04 of `transport/common/mcp_headers.rs` through patch 07, the
laws of `Defs.McpHeaders` and the compositions; statements signed off 2026-11-28), restated in
`Proofs.Internal.Transport.Common.McpHeaders`, with their definitions in `Proofs.Defs.McpHeaders`;
the laws of the Base64 and string models are in `Proofs.External.Base64Std`.

Elicitation schema builders (2026-11-28): `Proofs.Model.ElicitationSchema.{Common, Primitive,
Enum, Schema}` (X01–X75 of `model/elicitation_schema.rs`, 65 of them `ORIGINAL` and 10 through
patch 08, the `Default` impl of `EnumSchemaBuilder<SingleSelect>`, the builder invariants, the
consistency of built schemas and the laws of `Defs.ElicitationSchema`; statements signed off
2026-11-28), with the external-model laws in `Proofs.External.ElicitationSchema`. The 86
top-level statements are restated in `Specs.Model.ElicitationSchema`, the 23 others in
`Proofs.Internal.Model.ElicitationSchema`, with their internal-only definitions in
`Proofs.Defs.ElicitationSchema`.

`_meta` helpers (2026-11-29): `Proofs.External.Meta` proves the laws of the patch-09 models of
`model/meta.rs` (the `serde_json::Value` and `Number` mirrors, `Map::get`, `Value::as_str`, the
`str` order, the `NumberOrString` and `LoggingLevel` codecs); none is about an opaque constant,
and they are not restated. `Proofs.Model.Meta.{Common, MetaObject, RequestMetaObject,
NotificationMetaObject}` prove Y01–Y27 of `model/meta.rs` (Y01, Y09, Y24 `ORIGINAL`, the others
through patch 09) and their compositions (statements signed off 2026-11-29, decision YS1). The 27
top-level statements are restated in `Specs.Model.Meta`, the 17 others in
`Proofs.Internal.Model.Meta` (Y01 since 2026-12-04, decision RPD5: the request/notification
parameter builders of `model.rs` call it), with their internal-only definitions in
`Proofs.Defs.Meta`.

Tasks API (2026-11-29): `Proofs.External.Task` proves the laws of the patch-10 models reached by
Q01–Q16 of `model/task.rs` (`Option::ok_or_else`, `PartialEq<&str>` of `Cow<str>`, the three
`task::prim` messages; human decision QD2); all exact, none about an opaque constant, and they are
not restated. `Proofs.Model.Task.{Common, Builders, DetailedTask, Results}` prove Q01–Q16 of
`model/task.rs` and `ResultType::{is_complete, is_task}` of `model.rs` (Q09 through patch 10, the
others `ORIGINAL`), the failure companions of Q01, the compositions and the corollaries (statements
signed off 2026-11-29, decision QS1). The 15 top-level statements are restated in `Specs.Model.Task`
(after M08), the 13 others in `Proofs.Internal.Model.Task` (Q14, Q15 and the compositions Q12+Q15,
Q14+Q15 since 2026-12-05, decision MHD8: the second half of `model.rs` calls Q14 and Q15), with
their internal-only definitions in `Proofs.Defs.Task`.

Tool model (2026-11-30): `Proofs.Model.Tool` proves L01–L18 of `model/tool.rs` (L18 through patch
11, the others `ORIGINAL`), the failure companions of L03, L10, L11, L12 and the compositions
(statements signed off 2026-11-30, decision LS1); all 34 statements are top-level and restated in
`Specs.Model.Tool`.

Resource model (2026-11-30): `Proofs.Model.Resource` proves U01–U19 of `model/resource.rs` (all
`ORIGINAL`), the failure companions of U01–U04, U09–U12, U16–U18 and the compositions of U16 and
U17 with U18 (statements signed off 2026-11-30, decision US1); all 36 statements are top-level
and restated in `Specs.Model.Resource`; the law `into_toStr` of the `From<&str> for String`
model is in `Proofs.External.Resource`.

Content model (2026-11-30): `Proofs.Model.Content` proves B01–B30 of `model/content.rs` (B21
through patch 12, the others `ORIGINAL`), the failure companions of B01, B04, B07, B14–B19, B21
and the compositions `as_text_text`, `as_text_image` and `embedded_text_eq_resource_text`
(statements signed off 2026-11-30, decision BS1), with the laws `to_owned_toStr` (in
`Proofs.External.ElicitationSchema`) and `into_toStr` (in `Proofs.External.Resource`). The 30
top-level statements are restated in `Specs.Model.Content`, the 19 about the intermediate
functions B01, B04, B07, B10, B14, B15, B17, B23 in `Proofs.Internal.Model.Content` (B14 and B15
since 2026-12-03, decision OD8: the sampling API of `model.rs` calls them; B23 with the composition
`as_text_image` since 2026-12-04, decision DD6: the tool-call API of `model.rs` calls it).

Prompt model (2026-11-30): `Proofs.Model.Prompt` proves P01–P14 of `model/prompt.rs` (P01, P02
through patch 13, the others `ORIGINAL`), the failure companions of P01–P03, P06–P08, P11, P13
and the compositions `from_raw_eq_new`, `new_text_eq_new_contentBlock_text`,
`new_text_with_meta_none_eq_new_text` and `new_resource_link_eq_new_contentBlock_resource_link`
(statements signed off 2026-11-30, decision PS1), with the `String::new` model and the content
specs of B17 (`Proofs.Model.Content`). The 27 top-level statements are restated in
`Specs.Model.Prompt`, the composition with the intermediate B17 in
`Proofs.Internal.Model.Prompt`.

MRTR model (2026-12-01): `Proofs.Model.Mrtr` proves V01–V14 of `model/mrtr.rs` (all `ORIGINAL`):
the ten `From` impls of `CallToolResponse`, `GetPromptResponse`, `ReadResourceResponse` and
`ServerResult` (V01–V10) and `InputRequiredResult::{new, from_input_requests, from_request_state,
with_meta}` (V11–V14), the failure companion of V13 and nine compositions (statements signed off
2026-12-01, decision VS1), with no external model. The 13 top-level statements are restated in
`Specs.Model.Mrtr`, the 11 that mention the intermediate V11 or, since decision HSS2 (2026-12-08),
V01, V02, V05, V06 in `Proofs.Internal.Model.Mrtr` (21 and 3 when signed off).

Capability builders (2026-12-01): `Proofs.Model.Capabilities` proves J01–J47 of
`model/capabilities.rs` (J30, J44 `enable_tasks` through translation patch 14, the others
`ORIGINAL`): the elicitation capability constructors and setters (J01–J06), `supports_tasks` of
both capability types (J07, J08), the `ServerCapabilities` and `ClientCapabilities` builders
(J09–J47) and 12 compositions (statements signed off 2026-12-01, decision JS1), with the models
of `Option::as_ref`, `Option::as_mut`, `Option::get_or_insert_with`, `BTreeMap::new`,
`BTreeMap::contains_key` and `Default` of `PhantomData`. The 45 top-level statements are restated
in `Specs.Model.Capabilities`, the 14 that mention the intermediate J10, J32 `build` in
`Proofs.Internal.Model.Capabilities`.

Annotations (2026-12-06): `Proofs.Model.Annotated` proves AN01–AN05 of `model/annotated.rs` (all
`ORIGINAL`): the derived `Default` of `Annotations`, the setters `with_audience`, `with_priority`,
`with_timestamp` and `with_timestamp_now`, the corollary `with_audience_vec_new` and six
compositions (statements signed off 2026-12-06); of the ten unrestated chrono model lemmas of
`Proofs.External.Chrono` the proofs use only `chrono.datetime.DateTime.to_rfc3339_spec` (AN03) and
`chrono.offset.utc.Utc.now_spec` (AN04); the ten exist by human decisions AND7b (`now_spec`) and
ANSD2 (the other nine). The 9 top-level statements are restated in `Specs.Model.Annotated`, the 3
that mention the intermediate AN03 `with_timestamp` in `Proofs.Internal.Model.Annotated`.

`handler/server` (2026-12-08): `Proofs.Handler.Server.ToolNameValidation`,
`Proofs.Handler.Server.Tool`, `Proofs.Handler.Server.Prompt`, `Proofs.Handler.Server.Router.Tool`,
`Proofs.Service.Server` and `Proofs.Model.ErrorData` prove HS01–HS15 and HS04a–HS04d of the
synchronous `handler/server` code, `negotiate_protocol_version` (bug H50) and
`ErrorData::unsupported_protocol_version` (HS01, HS02, HS04, HS04a–HS04d, HS05 and HS15 through
translation patch 22, HS03 and HS06–HS14 `ORIGINAL`), with the failure companions, the `Ok`-branch
equations of HS10 and HS14 and the three corollaries of HS04 (statements signed off 2026-12-08,
decision HSS1); the definitions used only by internal statements are in `Proofs.Defs.Handler`. The
12 top-level statements are restated in `Specs.Handler.Server.{Tool, Prompt}`, the 20 others in
`Proofs.Internal.Handler.Server.ToolNameValidation`, `Proofs.Internal.Model` (HS05),
`Proofs.Internal.Service.Server` and `Proofs.Internal.Handler.Server.Router.Tool`. HS04 calls I03
and HS15 calls D03, so their statements (with the compositions that mention them) moved unchanged to
`Proofs.Internal.Model`, and those of V01, V02, V05, V06 (called by HS06, HS07, HS10–HS13, HS15) to
`Proofs.Internal.Model.Mrtr` (decision HSS2). HS01 was restated in
`Specs.Handler.Server.ToolNameValidation` until the `ToolRouter` cycle: TRR03 `add_route` calls it,
so its statement moved unchanged to `Proofs.Internal.Handler.Server.ToolNameValidation` (decision
TRRD11); its definitions stay in `Defs.Handler` (an exception, as `TranscriptV1Fits`).

`Router` helpers (2026-12-13): `Proofs.Handler.Server.Router` proves RT01–RT03, the three private
helpers `list_tools_result`, `list_prompts_result` and `mark_tools_list_changed` that translation
patch 24 creates in `handler/server/router.rs` (patch-only; statements signed off 2026-12-13,
decision RTD8). The 3 statements are internal, restated in
`Proofs.Internal.Handler.Server.Router`. RT01 calls MH10 and RT02 calls RP32, so their statements,
with the composition MH37 ∘ MH10 that names MH10, moved unchanged from `Specs.Model` to
`Proofs.Internal.Model` (decision RTD7).

`ToolRouter` registration and visibility (2026-12-14): `Proofs.Handler.Server.Router.Tool` also
proves TRR01–TRR17 and TRR07a, `ToolRoute::name` and the registration and visibility API of
`ToolRouter` in `handler/server/router/tool.rs`, all eighteen through translation patch 25, whose
ghost counter models the notifier calls, with the order-free companions of `merge`, `Add` and
`AddAssign`: 21 statements, signed off 2026-12-14 (decision TRRD16). The laws of `Cow<'static, str>`
and of the maps and sets keyed by it are in `Proofs.External.Cow`, those of the `slice::sort_by`
model in `Proofs.External.Sort` (both since 2026-12-16, shared with `PromptRouter`, not restated);
they rest on the association-list and list laws of `Proofs.External.Std` (`Proofs.External.HashMap`,
`Proofs.External.List`), the UTF-8 facts of `Proofs.External.String`, the `Deref` law
`deref_str_spec` and the byte order laws of `Proofs.External.Skill`, and the byte order laws of
`Proofs.External.ElicitationSchema`. The definition used only by TRR03 (`insertRoute`) is in
`Proofs.Defs.ToolRouter`. The 16 top-level statements are restated in
`Specs.Handler.Server.Router.Tool`, the 5 others in `Proofs.Internal.Handler.Server.Router.Tool`.

`PromptRouter` registration (2026-12-16): `Proofs.Handler.Server.Router.Prompt` proves PRR01–PRR12,
`PromptRoute::name`, the identity `IntoPromptRoute` of `PromptRoute` and the registration API of
`PromptRouter` in `handler/server/router/prompt.rs` (PRR01, PRR02, PRR05, PRR06 and PRR12
`ORIGINAL`, the others through translation patch 26), with the order-free companions of `merge`,
`Add` and `AddAssign`: 15 statements, signed off 2026-12-16 (decision PRRD8). It uses the laws of
`Proofs.External.{Cow, Sort, String, ElicitationSchema}` and the order on names of
`Proofs.Model.Initialization`; the definitions are in `Defs.PromptRouter`. The 12 top-level
statements are restated in `Specs.Handler.Server.Router.Prompt`, the 3 others in
`Proofs.Internal.Handler.Server.Router.Prompt`.

`transport/` (2026-12-10): `Proofs.Transport.TransportServer` and `Proofs.Transport.TransportClient`
prove the 33 targets TR01–TR14, TR19–TR26, TR30–TR38, TR43, TR44 of the targeted `transport/` code
with the 5 patch-created helpers TR12a, TR12b, TR13a–TR13c (18 targets `ORIGINAL`; the other 15
targets and the 5 helpers through translation patch 23), with the `Into` equations of
`ServerSseMessage::{new, priming}` and the failure companions: 48 statements, signed off 2026-12-10
(decision TRD16). The char-level lemmas they share are in `Proofs.External.CharUtf8`; the
definitions used only by internal statements are in `Proofs.Defs.{Text, HttpHeader, TowerHttp,
TowerAllowlist, TransportClient}`. The 19 top-level statements are restated in
`Specs.Transport.{Common.ServerSideHttp, StreamableHttpServer.Session.Local,
StreamableHttpServer.Session.Store, Common.ClientSideSse, StreamableHttpClient}`, the 29 others in
`Proofs.Internal.Transport.{Common.HttpHeader, StreamableHttpServer.Tower, StreamableHttpClient}`.

HTTP `Host` and `Origin` checks (2026-12-18): `Proofs.Transport.TowerChecks` proves HV01–HV11 of
`transport/streamable_http_server/tower.rs`, all eleven through translation patch 27: the two
response builders, `parse_host_header`, `validate_origin_header` and
`validate_dns_rebinding_headers` (private), and the `Default` and five setters of
`StreamableHttpServerConfig`, with the failing cases and the companions C1–C6: 25 statements, signed
off 2026-12-18 (decision HVD8). The two laws of the exact `http` `Authority` model signed off with
them (AL1, AL2) are in `Proofs.External.Http`; the definitions are in `Proofs.Defs.TowerChecks`. The
12 top-level statements (HV06–HV11) are restated in `Specs.Transport.StreamableHttpServer.Tower`,
the 13 others in `Proofs.Internal.Transport.StreamableHttpServer.Tower`, the laws in
`Proofs.Internal.External`.

Enterprise-managed authorization (2026-12-22, translation stage, decision EMD6; signed off, EMD12):
`Proofs.External.Enterprise` proves that the restated predicate `ExtModel.isScopeToken` of the
model of `prim::all_scope_tokens` (patch 28) agrees with the translated `is_scope_token` (EM02),
restated in `Proofs.Internal.External`.

Enterprise-managed authorization checks (2026-12-23): `Proofs.Transport.Enterprise` proves EM01–EM04
of `transport/auth/enterprise.rs`, the private `validate_endpoint`, `Resource::is_exact`,
`parse_scope` and `is_scope_token` (EM01 and EM03 through translation patch 28, EM02 and EM04
`ORIGINAL`), with the companions EMC1–EMC6: 10 statements, signed off 2026-12-23 (decision EMD16).
The definitions are in `Proofs.Defs.Enterprise`; all 10 statements are internal, restated in
`Proofs.Internal.Transport.Auth.Enterprise`.

Skill-catalog helpers (2026-12-25): `Proofs.Handler.Server.SkillCatalog` proves SC01–SC08 of
`handler/server/skill_catalog.rs`, the private `parent`, `file_name`, `uri_of`, `is_textual`,
`mime_type_of`, `is_manifest`, `check_walked` and `directory_child` (all eight through translation
patch 29), with the companions SCC1–SCC5: 13 statements, signed off 2026-12-25 (decision SCD14).
The definitions are in `Proofs.Defs.SkillCatalog`; all 13 statements are internal, restated in
`Proofs.Internal.Handler.Server.SkillCatalog`.

x-mcp-header annotation checks (2026-12-28): `Proofs.Transport.McpHeaders.ParamHeaders` proves
PA01–PA10 of `transport/common/mcp_headers.rs`, the private `extract_name`, `primitive_to_string`,
`property_annotations`, `collect_property_annotations`, `param_header_annotations`, `value_at`,
`has_off_chain_annotation`, `schema_map_has_off_chain_annotation` and
`subschema_has_off_chain_annotation` and the `pub(crate)` `validate_param_header_annotations` (all
ten through translation patch 30), with the companions PAC1–PAC5: 15 statements, signed off
2026-12-28 (decision PAD18). The definitions are in `Proofs.Defs.ParamHeaders`; all 15 statements
are internal, restated in `Proofs.Internal.Transport.Common.McpHeaders` after G01–G04.

Since 2026-11-24 it also imports the definitions used only by internal statements
(`Proofs.Defs.*`) and the internal spec files (`Proofs.Internal.*`: statements about intermediate
public functions (called by another verified function; since 2026-11-28), private, crate-internal
and patch-only functions and the model laws, in the format of `formal/specs/Specs/`).
-/
