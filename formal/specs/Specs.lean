/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Specs.Model
public import Specs.Model.Task
public import Specs.Model.RequestState
public import Specs.Model.Skill
public import Specs.Model.ElicitationSchema
public import Specs.Model.Meta
public import Specs.Model.Tool
public import Specs.Model.Resource
public import Specs.Model.Content
public import Specs.Model.Prompt
public import Specs.Model.Mrtr
public import Specs.Model.Capabilities
public import Specs.Model.Annotated
public import Specs.Handler.Server.Router.Tool
public import Specs.Handler.Server.Router.Prompt
public import Specs.Handler.Server.Tool
public import Specs.Handler.Server.Prompt
public import Specs.Transport.Common.ServerSideHttp
public import Specs.Transport.StreamableHttpServer.Session.Local
public import Specs.Transport.StreamableHttpServer.Session.Store
public import Specs.Transport.StreamableHttpServer.Tower
public import Specs.Transport.Common.ClientSideSse
public import Specs.Transport.StreamableHttpClient

@[expose] public section

/-!
# Specs

Root of the `Specs` library: the specifications of the top-level public rmcp API (functions `pub` in
upstream rmcp that no other verified function calls; human decision 2026-11-28), one spec file per
Rust source file, each statement restated as a `theorem` in the `Theorems` namespace and checked
with `#guard_msgs` on `#print axioms` (plan Section 5; human decision 2026-11-24). Maintained by
hand; nothing imports this library. Start at `formal/specs/README.md`. Spec files: `Specs.Model`
(M01–M05, M09–M14, the Section 16.1 joint lemmas, C03, and the top-level statements of the
completion, subscription filter, initialization and discovery, sampling and tool-call APIs, of the
request/notification parameter builders RP01–RP43 of `model.rs` (59 statements, signed off and
proved 2026-12-04, decision RPS1; 65 until five compositions moved to `Proofs.Internal.Model`,
decision MHD9a, 60 until RP32 moved there, decision RTD7) and of the second half of `model.rs`
MH01–MH39 (70 statements, signed off and proved 2026-12-05, decision MHS1; 72 until MH10 and the
composition MH37 ∘ MH10 moved to `Proofs.Internal.Model`, decision RTD7; the I16 ∘ I18 composition
of the initialization API also moved to `Proofs.Internal.Model`, decision MHD9a; the four I03
statements of the initialization API and D03 with the composition D07 ∘ D03 of the tool-call API
moved there in the `handler/server` cycle, decision HSS2); see its module docstring) and
`Specs.Model.Task` (M08), and `Specs.Model.RequestState` (the top-level public `request_state.rs`
functions R01–R04, R06, R07, R09, R11–R13, R15), and `Specs.Model.Skill` (the top-level public
`skill.rs` functions K01–K03, K05, K06, K08–K11, K16–K20, with their corollaries and compositions;
signed off 2026-11-25), and `Specs.Model.ElicitationSchema` (the 64 top-level elicitation schema
builders of `elicitation_schema.rs` among X01–X75, with their failing cases and the compositions of
top-level functions: 86 statements; signed off and proved 2026-11-28), and `Specs.Model.Meta` (the
18 top-level `_meta` helpers of `meta.rs` among Y01–Y27 and the 9 compositions of top-level
functions: 27 statements; signed off and proved 2026-11-29; Y01 `MetaObject::new`, called by RP23,
moved to `Proofs.Internal.Model.Meta`, decision RPD5), and, in `Specs.Model.Task` after M08, the
Tasks API of `task.rs` (the 10 top-level functions among Q01–Q16, the 3 failure companions of Q01
and the 2 compositions of top-level functions: 15 statements; signed off and proved 2026-11-29,
decision QS1; Q14, Q15 and the compositions Q12+Q15, Q14+Q15, called or reached by MH35–MH37, moved
to `Proofs.Internal.Model.Task`, decision MHD8), and `Specs.Model.Tool` (the tool model of
`tool.rs`, L01–L18, all top-level, with the failure companions of L03, L10, L11, L12 and the
compositions: 34 statements; signed off and proved 2026-11-30, decision LS1), and
`Specs.Model.Resource` (the resource model of `resource.rs`, U01–U19, all top-level, with the
failure companions of U01–U04, U09–U12, U16–U18 and the compositions: 36 statements; signed off and
proved 2026-11-30, decision US1), and `Specs.Model.Content` (the content model of `content.rs`, the
22 top-level targets among B01–B30, with the failure companions of B16, B18, B19, B21 and the
composition `embedded_text_eq_resource_text`: 30 statements; signed off and proved 2026-11-30,
decision BS1; the 19 statements about the intermediate B01, B04, B07, B10, B14, B15, B17, B23 (B14
and B15 since decision OD8, B23 since decision DD6), with their failure companions and the
compositions `as_text_text` and `as_text_image`, are in `Proofs.Internal.Model.Content`), and
`Specs.Model.Prompt` (the prompt model of `prompt.rs`, P01–P14, all top-level, with the failure
companions of P01–P03, P06–P08, P11, P13 and the compositions `from_raw_eq_new`,
`new_text_with_meta_none_eq_new_text` and `new_resource_link_eq_new_contentBlock_resource_link`: 27
statements; signed off and proved 2026-11-30, decision PS1; the composition
`new_text_eq_new_contentBlock_text`, which mentions the intermediate B17, is in
`Proofs.Internal.Model.Prompt`), and `Specs.Model.Mrtr` (the MRTR model of `mrtr.rs`, the 9
top-level targets among V01–V14, with the failure companion of V13 and the three compositions
through `ServerResult` that name only top-level functions: 13 statements; signed off and proved
2026-12-01, decision VS1; the 3 statements about the intermediate V11 and, since decision HSS2, the
8 about the intermediate V01, V02, V05, V06 are in `Proofs.Internal.Model.Mrtr`), and
`Specs.Model.Capabilities` (the capability builders of `capabilities.rs`, the 45 top-level targets
among J01–J47: 45 statements; signed off and proved 2026-12-01, decision JS1; the 14 statements
about the intermediate J10, J32 `build` and the 12 compositions are in
`Proofs.Internal.Model.Capabilities`), and `Specs.Model.Annotated` (the annotations of
`annotated.rs`, AN01, AN02, AN04, AN05, with the corollary `with_audience_vec_new` and the
compositions of top-level functions: 9 statements; signed off and proved 2026-12-06; the 3
statements about the intermediate AN03 are in `Proofs.Internal.Model.Annotated`), and
`Specs.Handler.Server.Tool` and `Specs.Handler.Server.Prompt` (the synchronous `handler/server`
code: the five `IntoCallToolResult` impls HS06–HS10 and the four `IntoGetPromptResult` impls
HS11–HS14 (`ORIGINAL`), with the failure companion of HS10 and the `Ok`-branch equations of HS10 and
HS14: 12 statements; signed off and proved 2026-12-08, decision HSS1; the 20 statements about the
intermediate HS01 `validate_and_warn_tool_name` (restated in
`Specs.Handler.Server.ToolNameValidation` until TRR03 `add_route`, which calls it, was restated,
decision TRRD11) and HS05 and the private, crate-internal or patch-only HS02–HS04, HS04a–HS04d and
HS15 are in `Proofs.Internal.Handler.Server.ToolNameValidation`, `Proofs.Internal.Model`,
`Proofs.Internal.Service.Server` and `Proofs.Internal.Handler.Server.Router.Tool`; the 3 statements
about the private patch-only RT01–RT03 of `handler/server/router.rs` (patch 24; signed off and
proved 2026-12-13, decision RTD8) are in `Proofs.Internal.Handler.Server.Router`), and
`Specs.Handler.Server.Router.Tool` (the registration and visibility API of `ToolRouter` with
`ToolRoute::name` in `handler/server/router/tool.rs`, TRR01 and TRR05–TRR17 (patch 25), with the
order-free companions of `Add` and `AddAssign`: 16 statements; signed off and proved 2026-12-14,
decision TRRD16; the 5 statements about the intermediate TRR02–TRR04 (with the order-free companion
of `merge`) and the private TRR07a are in `Proofs.Internal.Handler.Server.Router.Tool`), and
`Specs.Handler.Server.Router.Prompt` (the registration API of `PromptRouter` with
`PromptRoute::name` and the identity `IntoPromptRoute` in `handler/server/router/prompt.rs`, PRR01,
PRR02 and PRR05–PRR12 (PRR01, PRR02, PRR05, PRR06, PRR12 `ORIGINAL`, the others patch 26), with the
order-free companions of `Add` and `AddAssign`: 12 statements; signed off and proved 2026-12-16,
decision PRRD8; the 3 statements about the intermediate PRR03 and PRR04 (with the order-free
companion of `merge`) are in `Proofs.Internal.Handler.Server.Router.Prompt`), and
`Specs.Transport.Common.ServerSideHttp`, `Specs.Transport.StreamableHttpServer.Session.Local`,
`Specs.Transport.StreamableHttpServer.Session.Store`, `Specs.Transport.Common.ClientSideSse` and
`Specs.Transport.StreamableHttpClient` (the top-level functions of the targeted `transport/` code:
TR03–TR10, TR30–TR37, TR44, with the `Into` equations of `ServerSseMessage::{new, priming}`: 19
statements; signed off and proved 2026-12-10, decision TRD16; the 29 statements about the
crate-internal, private and patch-only TR01, TR02, TR11–TR14, TR12a, TR12b, TR13a–TR13c, TR19–TR26,
TR38, TR43 are in `Proofs.Internal.Transport.{Common.HttpHeader, StreamableHttpServer.Tower,
StreamableHttpClient}`), and `Specs.Transport.StreamableHttpServer.Tower` (the default configuration
of the Streamable HTTP server and the five setters of its `Host` and `Origin` checks in
`tower.rs`, HV06–HV11 (patch 27), with the failing cases of HV07 and HV09: 12 statements; signed off
and proved 2026-12-18, decision HVD8; the 13 statements about the private HV01–HV05 with the
companions C1–C6 are in `Proofs.Internal.Transport.StreamableHttpServer.Tower`).
Statements about intermediate public functions (called by another verified
function: R05, R08, R10, R14, K04, K07, K12–K15, X01, X02, X14, X16, X22, X25, X30, X46, X47, X48,
X74, Y01, Y08, Y09, Y13–Y15, Y17–Y19, Q05, Q13, Q14, Q15, B01, B04, B07, B10, B14, B15, B17, B23,
V01, V02, V05, V06, V11, J10, J32, F07, F14, I01, I02, I03, I16, I17, I31, O05, O11–O14, O23, O35,
D03, RP06, RP10, RP23, RP28, RP32, RP33, MH10, MH11, MH15, MH20, MH24, AN03, HS01, HS05,
TRR02–TRR04, PRR03, PRR04) and the compositions that mention them, the trait impls of the private
`DetailedTaskWire` (Q08, Q09) and `ElicitRequestParamsWire` (MH06), the consequences of the
`Defs.Skill` and `Defs.ElicitationSchema` models, private, crate-internal and patch-only functions
and the laws of the external models are in `formal/proofs/Proofs/Internal/`, imported from `Proofs`.
-/
