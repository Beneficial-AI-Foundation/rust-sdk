/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Defs.Bytes
public import Defs.IntParse
public import Defs.JsonRpc
public import Defs.Wire
public import Defs.RequestState
public import Defs.CodecState
public import Defs.Skill
public import Defs.ElicitationSchema
public import Defs.Meta
public import Defs.Task
public import Defs.Sampling
public import Defs.ToolCall
public import Defs.ModelRest
public import Defs.Annotated
public import Defs.Handler
public import Defs.ToolRouter
public import Defs.PromptRouter
public import Defs.TransportServer
public import Defs.TransportClient

@[expose] public section

/-!
# Defs

Root of the `Defs` library: the definitions used by the public spec statements (plan Section 5).
Maintained by hand (formal/CONTRIBUTING.md, "Library roots"). Imports `Defs.Bytes`, `Defs.IntParse`
and `Defs.JsonRpc` (signed off at S24, 2026-11-24) and `Defs.Wire`, `Defs.RequestState`,
`Defs.CodecState` (signed off at S05; back here since the public `request_state.rs` statements use
them; `Defs.RequestState` since R09–R15, 2026-11-25, with the R09–R15 definitions added to
`Defs.CodecState`), `Defs.Skill` (the `skill.rs` model, signed off 2026-11-25),
`Defs.ElicitationSchema` (the elicitation schema builders, signed off 2026-11-28, decision XS6),
`Defs.Meta` (the `meta.rs` `_meta` helpers Y01–Y27, signed off 2026-11-29, decision YS1),
`Defs.Task` (the `task.rs` Tasks API Q01–Q16, signed off 2026-11-29, decision QS1; its internal-only
definitions are in `Proofs.Defs.Task`), `Defs.Sampling` (the validation of the sampling API of
`model.rs` O01–O45, signed off 2026-12-03, decision OS1), `Defs.ToolCall` (the size premise of the
tool-call API of `model.rs` D01–D11, signed off 2026-12-04, decision DS1), `Defs.ModelRest` (the
method name, result-type discriminator and caching hints of the second half of `model.rs` MH01–MH39,
signed off 2026-12-05, decision MHS1), `Defs.Annotated` (`utcNow`, the value of the `Utc::now`
model, for AN04 of `model/annotated.rs`, signed off 2026-12-06, decision ANS1) and `Defs.Handler`
(`toolNameChars`, `isValidToolName`, the valid tool names of HS01 of the synchronous
`handler/server` code, signed off 2026-12-08, decision HSS1; its internal-only definitions are in
`Proofs.Defs.Handler`; since HS01 is internal, decision TRRD11, these two are used only by internal
statements and stay here as an exception, as `TranscriptV1Fits`), `Defs.ToolRouter` (the routes,
visible tools, merge and notifier-count definitions of TRR01–TRR17 of
`handler/server/router/tool.rs`, signed off 2026-12-14, decision TRRD16; `insertRoute`, used only by
TRR03, is in `Proofs.Defs.ToolRouter`), `Defs.PromptRouter` (the routes, listed prompts and merge
definitions of PRR01–PRR12 of `handler/server/router/prompt.rs`, signed off 2026-12-16, decision
PRRD8), `Defs.TransportServer` (`isSessionIdText`, `parseUnsigned`, `eventIdOf`, `seconds`, for
TR03, TR08 and TR09 of the targeted `transport/` code) and
`Defs.TransportClient` (`retryLimitReached`, `durationNanos`, `maxDurationNanos`,
`backoffMultiplier`, `backoffDelayNanos`, for TR30 and TR31), signed off 2026-12-10, decision TRD16;
the internal-only `transport/` definitions are in `Proofs.Defs.{Text, HttpHeader, TowerHttp,
TowerAllowlist, TowerChecks, TransportClient}`. The definitions used only by internal statements
(`Defs.Methods`, `Defs.Tower` at S24; `Defs.Sse`, `Defs.Net` at S25) live in modules `Proofs.Defs.*`
under `formal/proofs/Proofs/Defs/`, with their Lean names unchanged (human decision 2026-11-24).
-/
