/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal
public import Defs.Bytes
public import Defs.Task

@[expose] public section

/-!
# Definitions for the statements of the second half of `model.rs` (MH01–MH39)

Signed off by the spec owner (Hoang Le Truong) on 2026-12-05 (decision MHS1) together with the 82
statements (the signed-off file had sha256
`8dae83edf9ec09ed10866d464ba9ab82cc16da7c8cfff59610a438548e6540d8`; only this paragraph has changed
since); drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) for the specification stage of the
second half of `model.rs` (round 2, after two review rounds and a follow-up). Imported by the root
`Defs.lean`. The statements are in `formal/specs/Specs/Model.lean` (top-level, section "Second half
of `model.rs` (MH01–MH39)") and `formal/proofs/Proofs/Internal/Model.lean` (internal); the proofs in
`formal/proofs/Proofs/Model/ModelRest.lean`.

The vocabulary of the top-level statements MH32 `ClientRequest::method`, MH36
`ServerResult::strip_result_type_for_legacy_peer` and MH37 `ServerResult::fill_missing_cache_hints`
and of their corollaries and compositions: the method name a client request carries
(`clientRequestMethod`), the optional result-type discriminator of the ten `ServerResult` variants
that MH36 touches (`resultTypeField`, `stripComplete`, `legacyStripped`) and the caching hints of
the seven variants that MH37 touches (`isCacheable`, `cacheHints`, `fillCacheHints`,
`hintsFilled`).

**Strings.** A Rust `String` is a Lean `String`; a `&str` (`Str`) is compared through its UTF-8
bytes (`Defs.utf8Bytes`). The text of a `ResultType` (`Cow<'static, str>`) is
`Defs.Task.resultTypeBytes`, and `"complete"` is `Defs.Task.resultTypeComplete` (both signed off
with the Tasks API, decision QS1).

**Line citations.** Upstream `crates/rmcp/src/model.rs` at `7caec76`; "patched" lines are those of
the copy with translation patches 01–21 (`.llbc/work/crates/rmcp/src/model.rs`), which are the
`Source:` lines of `Rmcp/Funs.lean`.
-/

namespace Defs.ModelRest

open Aeneas.Std
open rmcp

/-- **The MCP method name of the set-up request**, the literal of
`const_string!(InitializeResultMethod = …)` (upstream line 1219), spelt here as the concatenation of
two literals because the source guard (`scripts/lean_guard.py`) rejects the whole word, a Lean
keyword, outside generated files (decision MHD10); its value is the ten-character name. The same
literal is `Defs.Methods.handshakeRequest` (`formal/proofs/Proofs/Defs/Methods.lean` line 101),
which this public definition cannot reuse: `formal/specs/Defs/` may not import `formal/proofs/`
(library layering). -/
def initializeMethod : String := "initiali" ++ "ze"

/-- **The method name of a client request** (MH32, upstream lines 4930–4956; patched 5075–5101): for
each typed variant of `ClientRequest` (the `ts_union!` at upstream lines 4904–4928) the literal of
its method marker type (`const_string!`, the `VALUE` that `ConstString::as_str` returns, line 81):
`PingRequest` `"ping"` (line 1789), `InitializeRequest` `initializeMethod` (line 1219),
`DiscoverRequest` `"server/discover"` (1441), `CompleteRequest` `"completion/complete"` (3795),
`SetLevelRequest` `"logging/setLevel"` (2750), `GetPromptRequest` `"prompts/get"` (2647),
`ListPromptsRequest` `"prompts/list"` (2638), `ListResourcesRequest` `"resources/list"` (1977),
`ListResourceTemplatesRequest` `"resources/templates/list"` (1986), `ReadResourceRequest`
`"resources/read"` (1995), `SubscriptionsListenRequest` `"subscriptions/listen"` (2400),
`SubscribeRequest` `"resources/subscribe"` (2130), `UnsubscribeRequest` `"resources/unsubscribe"`
(2169), `CallToolRequest` `"tools/call"` (4404), `ListToolsRequest` `"tools/list"` (4394),
`GetTaskRequest` `"tasks/get"` (4587), `UpdateTaskRequest` `"tasks/update"` (4619),
`CancelTaskRequest` `"tasks/cancel"` (4658), `ListSkillsRequest` `"skills/list"` (4749),
`GetSkillRequest` `"skills/get"` (4757), `ReadResourceDirectoryRequest` `"resources/directory/read"`
(4796); for `CustomRequest` the stored `method` string itself (line 4954, `r.method.as_str()`),
whatever it is (`""` and standard names included). -/
def clientRequestMethod : model.ClientRequest → String
  | .PingRequest _ => "ping"
  | .InitializeRequest _ => initializeMethod
  | .DiscoverRequest _ => "server/discover"
  | .CompleteRequest _ => "completion/complete"
  | .SetLevelRequest _ => "logging/setLevel"
  | .GetPromptRequest _ => "prompts/get"
  | .ListPromptsRequest _ => "prompts/list"
  | .ListResourcesRequest _ => "resources/list"
  | .ListResourceTemplatesRequest _ => "resources/templates/list"
  | .ReadResourceRequest _ => "resources/read"
  | .SubscriptionsListenRequest _ => "subscriptions/listen"
  | .SubscribeRequest _ => "resources/subscribe"
  | .UnsubscribeRequest _ => "resources/unsubscribe"
  | .CallToolRequest _ => "tools/call"
  | .ListToolsRequest _ => "tools/list"
  | .GetTaskRequest _ => "tasks/get"
  | .UpdateTaskRequest _ => "tasks/update"
  | .CancelTaskRequest _ => "tasks/cancel"
  | .ListSkillsRequest _ => "skills/list"
  | .GetSkillRequest _ => "skills/get"
  | .ReadResourceDirectoryRequest _ => "resources/directory/read"
  | .CustomRequest r => r.method

/-- **A result-type discriminator with `"complete"` removed** (MH36, upstream line 5082,
`result_type.take_if(|result_type| result_type.is_complete())`; patched lines 5227–5234, hunk T1 of
translation patch 21): `None` if the discriminator is present and its text is exactly the bytes of
`"complete"` (`ResultType::is_complete`, lines 1048–1050, borrowed or owned, case-sensitive, no
trimming), otherwise the discriminator unchanged (absent stays absent; any other text, e.g.
`"input_required"`, `"task"`, `"Complete"`, `""` or a custom value, is kept). -/
def stripComplete : Option model.ResultType → Option model.ResultType
  | some t => if Defs.Task.resultTypeBytes t = utf8Bytes Defs.Task.resultTypeComplete then none
    else some t
  | none => none

/-- **The optional result-type discriminator of a server result, for the ten variants MH36 touches**
(upstream lines 5069–5080): `some r.result_type` for `CompleteResult`, `GetPromptResult`,
`ListPromptsResult`, `ListResourcesResult`, `ListResourceTemplatesResult`, `ReadResourceResult`,
`ListToolsResult`, `CallToolResult`, `ListSkillsResult` and `GetSkillResult` (each has a field
`result_type : Option<ResultType>`); `none` for the ten other variants (`DiscoverResult`,
`InitializeResult`, `SubscriptionsListenResult`, `ElicitResult`, `CreateTaskResult`,
`GetTaskResult`, `InputRequiredResult`, `TaskAckResult`, `EmptyResult`, `CustomResult`; the `_ =>
return` arm, line 5080), whether or not they carry a discriminator. -/
def resultTypeField : model.ServerResult → Option (Option model.ResultType)
  | .CompleteResult r => some r.result_type
  | .GetPromptResult r => some r.result_type
  | .ListPromptsResult r => some r.result_type
  | .ListResourcesResult r => some r.result_type
  | .ListResourceTemplatesResult r => some r.result_type
  | .ReadResourceResult r => some r.result_type
  | .ListToolsResult r => some r.result_type
  | .CallToolResult r => some r.result_type
  | .ListSkillsResult r => some r.result_type
  | .GetSkillResult r => some r.result_type
  | _ => none

/-- **A server result in the shape for a peer on a protocol version before `2026-07-28`** (MH36,
upstream lines 5068–5083; patched 5213–5235): for the ten variants of `resultTypeField` the same
result with `result_type := stripComplete result_type` and every other field unchanged; every other
variant unchanged. -/
def legacyStripped : model.ServerResult → model.ServerResult
  | .CompleteResult r => .CompleteResult { r with result_type := stripComplete r.result_type }
  | .GetPromptResult r => .GetPromptResult { r with result_type := stripComplete r.result_type }
  | .ListPromptsResult r =>
    .ListPromptsResult { r with result_type := stripComplete r.result_type }
  | .ListResourcesResult r =>
    .ListResourcesResult { r with result_type := stripComplete r.result_type }
  | .ListResourceTemplatesResult r =>
    .ListResourceTemplatesResult { r with result_type := stripComplete r.result_type }
  | .ReadResourceResult r =>
    .ReadResourceResult { r with result_type := stripComplete r.result_type }
  | .ListToolsResult r => .ListToolsResult { r with result_type := stripComplete r.result_type }
  | .CallToolResult r => .CallToolResult { r with result_type := stripComplete r.result_type }
  | .ListSkillsResult r =>
    .ListSkillsResult { r with result_type := stripComplete r.result_type }
  | .GetSkillResult r => .GetSkillResult { r with result_type := stripComplete r.result_type }
  | s => s

/-- **A result is cacheable by its discriminator** (MH37, upstream lines 5133–5137: "Only complete
results are cacheable; the spec treats an absent `resultType` as complete"): `true` when the
discriminator is absent or its text is exactly the bytes of `"complete"` (`ResultType::is_complete`,
lines 1048–1050), `false` for any other text. -/
def isCacheable : Option model.ResultType → Bool
  | none => true
  | some t => decide (Defs.Task.resultTypeBytes t = utf8Bytes Defs.Task.resultTypeComplete)

/-- **The caching hints of a server result, for the seven variants MH37 touches** (upstream lines
5113–5132): `some (result_type, ttl_ms, cache_scope)` for `ListToolsResult`, `ListPromptsResult`,
`ListResourcesResult`, `ListResourceTemplatesResult`, `ReadResourceResult`, `ListSkillsResult` and
`GetSkillResult`; `none` for the thirteen other variants (the `_ => return` arm, line 5131),
including `DiscoverResult`, whose `ttl_ms` and `cache_scope` are not optional, and `CompleteResult`,
`GetPromptResult` and `CallToolResult`, which carry no hints. -/
def cacheHints :
    model.ServerResult → Option (Option model.ResultType × Option U64 × Option model.CacheScope)
  | .ListToolsResult r => some (r.result_type, r.ttl_ms, r.cache_scope)
  | .ListPromptsResult r => some (r.result_type, r.ttl_ms, r.cache_scope)
  | .ListResourcesResult r => some (r.result_type, r.ttl_ms, r.cache_scope)
  | .ListResourceTemplatesResult r => some (r.result_type, r.ttl_ms, r.cache_scope)
  | .ReadResourceResult r => some (r.result_type, r.ttl_ms, r.cache_scope)
  | .ListSkillsResult r => some (r.result_type, r.ttl_ms, r.cache_scope)
  | .GetSkillResult r => some (r.result_type, r.ttl_ms, r.cache_scope)
  | _ => none

/-- **Missing caching hints filled** (MH37, upstream lines 5135–5139): if the discriminator is
cacheable (`isCacheable`), a missing `ttl_ms` becomes `Some(0)` and a missing `cache_scope`
`Some(CacheScope::Private)` (`get_or_insert(0)`, `get_or_insert(CacheScope::Private)`), a present
one is kept, whatever its value (`Public` included); otherwise the hints are unchanged. The
discriminator itself is never changed. -/
def fillCacheHints :
    Option model.ResultType × Option U64 × Option model.CacheScope →
      Option model.ResultType × Option U64 × Option model.CacheScope
  | (rt, ttl, scope) =>
    if isCacheable rt then (rt, some (ttl.getD 0#u64), some (scope.getD .Private))
    else (rt, ttl, scope)

/-- **A server result with its missing caching hints filled** (MH37, upstream lines 5112–5140;
patched 5264–5292): for the seven variants of `cacheHints`, when `isCacheable result_type`, the same
result with `ttl_ms := Some(ttl_ms.unwrap_or(0))` and `cache_scope :=
Some(cache_scope.unwrap_or(CacheScope::Private))` and every other field unchanged, and the result
unchanged otherwise; every other variant unchanged. -/
def hintsFilled : model.ServerResult → model.ServerResult
  | .ListToolsResult r =>
    if isCacheable r.result_type then
      .ListToolsResult
        { r with
          ttl_ms := some (r.ttl_ms.getD 0#u64)
          cache_scope := some (r.cache_scope.getD .Private) }
    else .ListToolsResult r
  | .ListPromptsResult r =>
    if isCacheable r.result_type then
      .ListPromptsResult
        { r with
          ttl_ms := some (r.ttl_ms.getD 0#u64)
          cache_scope := some (r.cache_scope.getD .Private) }
    else .ListPromptsResult r
  | .ListResourcesResult r =>
    if isCacheable r.result_type then
      .ListResourcesResult
        { r with
          ttl_ms := some (r.ttl_ms.getD 0#u64)
          cache_scope := some (r.cache_scope.getD .Private) }
    else .ListResourcesResult r
  | .ListResourceTemplatesResult r =>
    if isCacheable r.result_type then
      .ListResourceTemplatesResult
        { r with
          ttl_ms := some (r.ttl_ms.getD 0#u64)
          cache_scope := some (r.cache_scope.getD .Private) }
    else .ListResourceTemplatesResult r
  | .ReadResourceResult r =>
    if isCacheable r.result_type then
      .ReadResourceResult
        { r with
          ttl_ms := some (r.ttl_ms.getD 0#u64)
          cache_scope := some (r.cache_scope.getD .Private) }
    else .ReadResourceResult r
  | .ListSkillsResult r =>
    if isCacheable r.result_type then
      .ListSkillsResult
        { r with
          ttl_ms := some (r.ttl_ms.getD 0#u64)
          cache_scope := some (r.cache_scope.getD .Private) }
    else .ListSkillsResult r
  | .GetSkillResult r =>
    if isCacheable r.result_type then
      .GetSkillResult
        { r with
          ttl_ms := some (r.ttl_ms.getD 0#u64)
          cache_scope := some (r.cache_scope.getD .Private) }
    else .GetSkillResult r
  | s => s

end Defs.ModelRest
