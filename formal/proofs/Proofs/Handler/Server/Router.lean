/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Model.ReqParams
public import Proofs.Model.ModelRest

@[expose] public section

/-!
# Spec theorems for the `Router` helpers of `handler/server/router.rs` (RT01–RT03)

RT01 `list_tools_result`, RT02 `list_prompts_result` and RT03 `mark_tools_list_changed`: the three
private synchronous helpers that translation patch 24 (`formal/trusted/patches/24-router.patch`,
hunks L1, L2, G1) creates in `crates/rmcp/src/handler/server/router.rs` (patched lines 159–164,
168–173, 180–188; linkage `patch-24`). RT01 and RT02 hold the expressions of the `tools/list` and
`prompts/list` arms of `Router::handle_request` (the answer built from the `Default` of the
paginated result), RT03 the update of the tools capability in `Router::get_info`
(`list_changed: Some(true)`); that the two methods answer with or use these values is the patch's
argument and the patch-02 RT tests, not a Lean theorem. All 3 statements are internal and restated
in `formal/proofs/Proofs/Internal/Handler/Server/Router.lean`.

Statements and theorem docstrings as signed off by the spec owner (Hoang Le Truong) on 2026-12-13 in
the final draft (`formal/specs/Drafts/Router.lean` at `18bfe8b`, removed at incorporation; decision
RTD8), copied from it (checked mechanically, byte for byte). Line citations: upstream `7caec76`
unless marked "patched" (the copy with translation patches 01–24).

Proved by unfolding the translated bodies: RT01 and RT02 with MH10 and RP32 (the `Default`s of
`ListToolsResult` and `ListPromptsResult`, through their spec theorems), RT03 by cases on the
handler's tools capability, with the model of `Option::get_or_insert_with`, the closure of hunk G1
and the derived `Default` of `ToolsCapability`.

The spec owner classified the recorded behaviours after sign-off (RTD11): the `resultType` half of
RTSR-1 (the candidate finding RPS8) is, with the observations RTD3 items 1 and 5–8, the bug H83 (the
`Router` bypasses `ServerHandler`'s request and response steps), and its cache-hint half stays part
of the bug H58; RTSR-2 and RTSR-3 (RTD3 item 2) are recorded behaviours, not bugs. Of the other
observations, RTD3 item 9 (a repeated handshake request stores the client's requested protocol
version as peer info, unnegotiated and unchecked) is the bug H84, item 3 (`add_route`, `merge` and
`remove_route` of `ToolRouter` send no tools list-changed notification) the bug H85, and item 4 a
recorded behaviour; see `formal/docs/FINDINGS.md`. Nothing about H83–H85 is stated here: the
statements give the helpers' values only. The theorem docstrings that leave RTSR-1..3 to the owner's
classification are signed-off text (RTD8) and are not changed for it.
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full

namespace rmcp.handler.server.router

/-! ## RT01: the `tools/list` answer (upstream `router.rs` lines 119–125; patched 159–164) -/

/-- **Spec theorem for `rmcp::handler::server::router::list_tools_result`** (RT01)

For every vector of tools (empty allowed, contents and order not checked):
`ServerResult::ListToolsResult` of the struct whose `tools` is the given vector, moved unchanged,
and whose other fields are those of `ListToolsResult::default()` (the functional update
`ListToolsResult { tools, ..Default::default() }`, upstream lines 121–124, patched 160–163; MH10,
the `fn default` of the `paginated_result!` `Default` of `model.rs`, upstream lines 1941–1943,
patched 1958–1960, and `with_all_items`, upstream 1947–1956, patched 1964–1973): `result_type`
`Some(ResultType::COMPLETE)`, `meta`, `next_cursor`, `ttl_ms` and `cache_scope` all `None`. The
answer depends on nothing but `tools`; in particular it does not depend on the requesting peer's
protocol version (the function has no such argument).

Recorded behaviour RTSR-1 (candidate finding RPS8, scope the two list arms, human decision RTD5; for
the owner to classify): by the patch's argument ("Why the behaviour is unchanged", hunk L1) and the
patch-02 RT tests, not by a Lean theorem, `Router::handle_request` returns this value as `Ok` for a
`tools/list` request (upstream lines 119–125, patched 119–122). The arm does not call
`ServerHandler`'s `handle_request`, so neither its legacy strip nor its cache-hint fill runs
(`handler/server.rs` lines 317–320, chosen by `RequestContext::protocol_version`, the request's
`_meta` version, else the peer info's: `service.rs` lines 1259–1265; `handler/server.rs` lines
88–92): the answer keeps `result_type: Some(COMPLETE)` (serialized `"resultType": "complete"`) for a
peer on a version older than 2026-07-28 and for a peer with no version
(`RequestContext::protocol_version` is `None`), and carries no `ttl_ms` and no `cache_scope` for a
2026-07-28 peer. That the handler strips for a peer with no version is from reading
(`handler/server.rs` lines 90–92: `None` is not 2026-07-28 or later, so line 320 runs); the contrast
test below has no context without a version. The absent cache hints are already part of bug H58
(`formal/docs/FINDINGS.md`); the legacy strip not running is what RPS8 adds. Outside RPS8 (RTD5),
the arm also answers `Ok` where the handler's `_meta` checks (`handler/server.rs` lines 95–102 and
115–131) return an error (RTD3 item 7). Patch-02 tests `rt_list_tools_result_unstripped` (each
version older than 2026-07-28 and 2026-07-28, through peer info and inline, no version, and the
inline contexts the handler rejects) and `rt_handler_without_router_strips_for_legacy_peer` (the
handler alone strips and fills; each version, through peer info and inline, and the rejected inline
contexts, none without a version).

Further observation RTSR-2 (from reading, outside RPS8 as RTD2 and RTD5 define it; an observation of
this stage, not an RTD3 item; for the owner to classify): `next_cursor` is `None`, so the whole list
is one page, and the arm ignores the request's parameters (the pattern
`ClientRequest::ListToolsRequest(_)`, upstream and patched line 119), so a cursor sent by the client
is not read.

No premise. Placement: internal (private, patch-only; called by the async `Router::handle_request`,
not a target). Restated as `Theorems.router.list_tools_result`. -/
@[step]
theorem list_tools_result_spec (tools : alloc.vec.Vec model.tool.Tool) :
    list_tools_result tools ⦃ (result : model.ServerResult) =>
      result = .ListToolsResult
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, tools := tools } ⦄ := by
  unfold list_tools_result
  step with rmcp.model.ListToolsResult.Insts.CoreDefaultDefault.default_spec as ⟨r, hr⟩
  subst hr
  rfl

/-! ## RT02: the `prompts/list` answer (upstream `router.rs` lines 142–148; patched 168–173) -/

/-- **Spec theorem for `rmcp::handler::server::router::list_prompts_result`** (RT02)

For every vector of prompts (empty allowed, contents and order not checked):
`ServerResult::ListPromptsResult` of the struct whose `prompts` is the given vector, moved
unchanged, and whose other fields are those of `ListPromptsResult::default()` (the functional update
`ListPromptsResult { prompts, ..Default::default() }`, upstream lines 144–147, patched 169–172;
RP32, the `fn default` of the `paginated_result!` `Default` of `model.rs`, upstream lines 1941–1943,
patched 1958–1960, and `with_all_items`, upstream 1947–1956, patched 1964–1973): `result_type`
`Some(ResultType::COMPLETE)`, `meta`, `next_cursor`, `ttl_ms` and `cache_scope` all `None`. The
answer depends on nothing but `prompts`; in particular it does not depend on the requesting peer's
protocol version.

Recorded behaviour RTSR-1 (candidate finding RPS8, as RT01; for the owner to classify): by the
patch's argument (hunk L2) and the patch-02 RT tests, not by a Lean theorem,
`Router::handle_request` returns this value as `Ok` for a `prompts/list` request (upstream lines
142–148, patched 139–142), without the legacy strip and the cache-hint fill of `ServerHandler`'s
`handle_request` (`handler/server.rs` lines 317–320, chosen by `RequestContext::protocol_version` as
in RT01: `service.rs` lines 1259–1265; `handler/server.rs` lines 88–92): `"resultType": "complete"`
for a peer on a version older than 2026-07-28 and for a peer with no version (that the handler
strips then is from reading, as in RT01), no `ttl_ms` and no `cache_scope` for a 2026-07-28 peer.
The absent cache hints are already part of bug H58 (`formal/docs/FINDINGS.md`); the legacy strip not
running is what RPS8 adds. Outside RPS8 (RTD5), the arm also answers `Ok` where the handler's
`_meta` checks (`handler/server.rs` lines 95–102 and 115–131) return an error (RTD3 item 7).
Patch-02 tests `rt_list_prompts_result_unstripped` (the contexts of RT01) and
`rt_handler_without_router_strips_for_legacy_peer` (as in RT01, none without a version).

Further observation RTSR-2 (from reading, outside RPS8 as RTD2 and RTD5 define it; an observation of
this stage, not an RTD3 item; for the owner to classify): `next_cursor` is `None` and the request's
parameters are not read (the pattern `ClientRequest::ListPromptsRequest(_)`, upstream line 142,
patched 139).

No premise. Placement: internal (private, patch-only; called by the async `Router::handle_request`,
not a target). Restated as `Theorems.router.list_prompts_result`. -/
@[step]
theorem list_prompts_result_spec (prompts : alloc.vec.Vec model.prompt.Prompt) :
    list_prompts_result prompts ⦃ (result : model.ServerResult) =>
      result = .ListPromptsResult
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, prompts := prompts } ⦄ := by
  unfold list_prompts_result
  step with rmcp.model.ListPromptsResult.Insts.CoreDefaultDefault.default_spec as ⟨r, hr⟩
  subst hr
  rfl

/-! ## RT03: the tools capability of `get_info` (upstream `router.rs` lines 153–160; patched
180–188) -/

/-- **Spec theorem for `rmcp::handler::server::router::mark_tools_list_changed`** (RT03)

For every server info (`<RoleServer as ServiceRole>::Info`, that is `ServerConfig`, an alias of
`InitializeResult`: `service/server.rs` line 41, `model.rs` upstream line 1343, patched 1357): the
same info with `capabilities.tools` set to `Some(ToolsCapability { list_changed: Some(true) })` and
every other field unchanged (`protocol_version`, `server_info`, `instructions`, `meta`, and the
capabilities `experimental`, `extensions`, `logging`, `completions`, `prompts`, `resources`). The
statement `info.capabilities.tools.get_or_insert_with(|| ToolsCapability::default()).list_changed =
Some(true); info` (patched lines 183–187; upstream lines 155–159 with `Default::default`) gives, by
the case of the handler's value:
- `None`: the default `ToolsCapability { list_changed: None }` (the closure, called only here;
  `model/capabilities.rs` lines 55–62), then `list_changed` set to `Some(true)`;
- `Some(c)`: `c` with `list_changed` set to `Some(true)`, whatever `c.list_changed` was (`None`,
  `Some(false)` or `Some(true)`).

Both cases give the value of the statement, because `ToolsCapability` has the single field
`list_changed` (`model/capabilities.rs` lines 59–62; the struct is `#[non_exhaustive]`, line 58,
which does not restrict the crate itself): nothing of the handler's tools capability survives.

Recorded behaviour RTSR-3 (RTD3 item 2; public, human decision RTD6; the owner classifies it at the
records stage): by the patch's argument (hunk G1) and the patch-02 RT test, not by a Lean theorem,
`Router`'s `Service::get_info` (upstream lines 153–160, patched 147–150) always returns the tools
capability with `list_changed: Some(true)`, also when the handler's `get_info` declares none or
`Some(false)`; the prompts capability is left as the handler set it (`PromptRouter`,
`router/prompt.rs`, has no notifier; `ToolRouter`'s is its field `notifier`, `router/tool.rs`
upstream line 333, patched 340). Reach (RTD3 item 4, from reading): no SDK serving path sends this
value to a client, for a handler that keeps the default methods named here.
`ClientRequest::InitializeRequest` and `ClientRequest::DiscoverRequest` are forwarded to the handler
(`router.rs` line 149, patched 143) and answered by the handler's default methods from its own
`get_info` (`handler/server.rs` lines 135–142; the default methods at lines 384–385, 427–431 and
454–462). `ClientRequest::SubscriptionsListenRequest` (2026-07-28) is forwarded the same way, and
its filter does not use this value either, whatever the handler overrides: the handler's
`accepted_subscription_filter` (default `None`, lines 522–527) is intersected with what the
capabilities of the handler's own `get_info` advertise (lines 188–191;
`SubscriptionFilter::supported_by`, `model.rs` upstream lines 2320–2327, patched 2352–2359, keeps
`tools_list_changed` only if `tools.list_changed == Some(true)`). `serve_directly` passes this value
only to the no-op default `configure_direct_peer` (`service.rs` lines 1331 and 134, not overridden
for `RoleServer`); the forwarding wrappers of RTD3 item 4 only pass it on. Patch-02 test
`rt_get_info_marks_tools_list_changed` (the four cases above, every other field unchanged).

No premise. Placement: internal (private, patch-only; called by `Router::get_info`, not a target).
Restated as `Theorems.router.mark_tools_list_changed`. -/
@[step]
theorem mark_tools_list_changed_spec (info : model.InitializeResult) :
    mark_tools_list_changed info ⦃ (result : model.InitializeResult) =>
      result =
        { info with
          capabilities :=
            { info.capabilities with tools := some { list_changed := some true } } } ⦄ := by
  unfold mark_tools_list_changed
  cases h : info.capabilities.tools <;>
    simp only [core.option.Option.get_or_insert_with,
      mark_tools_list_changed.closure.Insts.CoreOpsFunctionFnOnceTupleToolsCapability.call_once,
      model.capabilities.ToolsCapability.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, bind_ok, uncurry_apply_pair, WP.spec_ok]

end rmcp.handler.server.router
