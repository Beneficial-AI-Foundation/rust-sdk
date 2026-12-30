/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Handler.Server.Router

@[expose] public section

/-!
# Internal spec file for the `Router` helpers of `handler/server/router.rs` (RT01–RT03)

| ID | Function | Statement | Guarantee | Premises |
|---|---|---|---|---|
| RT01 | `list_tools_result` (private, patch-only) | `list_tools_result_spec` | `ServerResult::ListToolsResult { result_type: Some(COMPLETE), meta, next_cursor, ttl_ms, cache_scope: None, tools }` | none |
| RT02 | `list_prompts_result` (private, patch-only) | `list_prompts_result_spec` | `ServerResult::ListPromptsResult { result_type: Some(COMPLETE), meta, next_cursor, ttl_ms, cache_scope: None, prompts }` | none |
| RT03 | `mark_tools_list_changed` (private, patch-only) | `mark_tools_list_changed_spec` | `info` with `capabilities.tools = Some(ToolsCapability { list_changed: Some(true) })`, every other field unchanged | none |

Each row says that the call does not panic and that its result is the value given; every
postcondition is an equation that determines the result uniquely. None of the three functions
returns a Rust `Result`, and none has a premise.

## Targets

The three private synchronous functions that translation patch 24
(`formal/trusted/patches/24-router.patch`, hunks L1, L2, G1; human decisions RTD1, RTD4) creates in
`crates/rmcp/src/handler/server/router.rs`; linkage `patch-24` (none exists in the unmodified
source). They are not upstream functions: each holds, moved unchanged (G1: but for the closure that
replaces the function item `Default::default`), an expression of the `Router` code at `7caec76`.
RT01 holds `ServerResult::ListToolsResult(ListToolsResult { tools, ..Default::default() })`, the
struct expression that the `ClientRequest::ListToolsRequest` arm of the async
`Router::handle_request` wraps in `Ok` (upstream lines 121–124 of the arm at lines 119–125); the
arm's `self.tool_router.list_all()` (line 120) stays in the arm, and its value becomes the helper's
argument. RT02 holds the same for the `ClientRequest::ListPromptsRequest` arm (lines 144–147 of the
arm at lines 142–148; `self.prompt_router.list_all()` at line 143). RT03 holds the body of the
synchronous `Router::get_info` after the handler's `get_info` (lines 155–159 of the method at lines
153–160). The statements give the values of the `Router` list answers and tools capability as
these three helpers, proved about the patched copy; they are not about the `Router` methods that
call them: that `Router::handle_request` and `Router::get_info` return these values is the patch's
argument ("Why the behaviour is unchanged") backed by the patch-02 RT tests, not a Lean theorem.
All three are private and patch-only, so the statements are internal; their callers, the async
`Router::handle_request` and the synchronous `Router::get_info`, are not targets. The spec owner
(Hoang Le Truong) signed off the statements and their theorem docstrings of the final draft
(`formal/specs/Drafts/Router.lean` at `18bfe8b`, removed at incorporation) on 2026-12-13 (decision
RTD8); both are reproduced here byte for byte.

**Line citations.** "Upstream" lines are those of `7caec76`; "patched" lines are those of the copy
with translation patches 01–24, which are the `Source:` lines of `Rmcp/Funs.lean` (RT01 `router.rs`
159–164, RT02 168–173, RT03 180–188; the `fn default` of the `paginated_result!` `Default`, cited
in the theorem docstrings, at patched `model.rs` 1958–1960, upstream 1941–1943, inside the
`impl Default` block at patched 1957–1961, upstream 1940–1944; `with_all_items` at patched
1964–1973, upstream 1947–1956). The lines cited of `handler/server.rs` and `service.rs` (files no
patch changes), of `service/server.rs` (line 41) and of `model/capabilities.rs` (lines 55–62) are
the same upstream and patched.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (the feature list
of plan Section 15, human decision H1), with `overflow-checks=true` and `debug-assertions=true`;
Charon 0.1.343, Aeneas `nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas
`nightly-2026.12.08-0a8562f`); the copy with translation patches 01–24.

Definitions used: none (no `Defs`).

## What the statements rely on

RT01 and RT02 call MH10 `ListToolsResult::default` and RP32 `ListPromptsResult::default` (both
`ORIGINAL`, signed off and proved:
`rmcp.model.ListToolsResult.Insts.CoreDefaultDefault.default_spec`,
`rmcp.model.ListPromptsResult.Insts.CoreDefaultDefault.default_spec`). RT03 calls the reviewed model
of `Option::get_or_insert_with` (`formal/trusted/Rmcp/FunsExternal.lean`, decision JD2, patch 14)
with the closure of hunk G1, whose `call_once` calls the translated derived `Default` of
`ToolsCapability` (`model/capabilities.rs` lines 55–62: `ToolsCapability { list_changed: None }`,
through the `Option` `Default` model). No new model or opaque constant is involved, and nothing new
is postulated.

Human decision RTD7: since RT01 and RT02 call them, MH10
(`Theorems.model.ListToolsResult.Insts.CoreDefaultDefault.default`) and RP32
(`Theorems.model.ListPromptsResult.Insts.CoreDefaultDefault.default`) are intermediate, so their
restatements and the composition that names MH10,
`Theorems.model.ServerResult.fill_missing_cache_hints_listToolsResult_default`, moved unchanged from
`formal/specs/Specs/Model.lean` to `formal/proofs/Proofs/Internal/Model.lean`
(`formal/CONTRIBUTING.md`, "Spec files").

## Recorded behaviours

RTSR-1: the RPS8 values of RT01 and RT02 (what `Router::handle_request` answers for `tools/list` and
`prompts/list`). RTSR-2: the arms do not read the request's cursor. RTSR-3: RT03's tools capability.
RTSR-3 is RTD3 item 2, which human decision RTD6 made public and left to the owner to classify at
the records stage. RTSR-1 (candidate finding RPS8; RTD2, RTD5) and RTSR-2 (an observation of the
specification stage, not an RTD3 item) were left to the owner to classify, as every recorded
behaviour is (`CLAUDE.md`, "Specs, not tests"; `formal/docs/FINDINGS.md`). None of the three is a
premise or a claim of the statements, which state the helpers' values only. The absent cache hints
of the two list answers are already part of bug H58 (`formal/docs/FINDINGS.md`, which names these
two `Router` answers); what RPS8 adds is that the legacy strip does not run for them.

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

## Not covered

The items of `router.rs` that are not translated (plan Section 2.3; patch 24 header: "not
targets"): the struct `Router<S>` (upstream line 20), `Router::new`, `with_tool`, `with_tools`,
`with_prompt`, `with_prompts` (lines 27–72) and, of `impl Service<RoleServer> for Router<S>` (lines
74–165), `handle_notification`, `handle_request`, `get_info` and `supported_protocol_versions`; the
submodules `prompt` and `tool` are files of their own; the upstream `mod tests` is test code.

**No concrete vectors.** A `rfl` or `decide +kernel` vector (for example RT03 on a closed info whose
tools capability is `None`) cannot be checked here: Aeneas' `Result` is `@[irreducible]`, its `bind`
does not reduce by unfolding (`rfl`, also under `with_unfolding_all`, fails on
`list_tools_result (Vec.new _)`), and `Result model.InitializeResult` has no `DecidableEq`; the same
limit is recorded in `formal/specs/Specs/Model/Tool.lean` ("Compositions on concrete inputs"). The
general statements cover every concrete case, including the four of the patch-02 test
`rt_get_info_marks_tools_list_changed`.

## Provenance

*Proofs.* Each statement is restated as the theorem named in its docstring ("Restated as …"), proved
by the spec theorem in `formal/proofs/Proofs/Handler/Server/Router.lean` and followed by the
assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`. The restatements
stay in the namespace of the function (`theorem _root_.Theorems.…`), so that the statement text is
unchanged; the statements are those of the signed-off draft (decision RTD8; checked mechanically,
byte for byte).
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
theorem _root_.Theorems.router.list_tools_result (tools : alloc.vec.Vec model.tool.Tool) :
    list_tools_result tools ⦃ (result : model.ServerResult) =>
      result = .ListToolsResult
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, tools := tools } ⦄ :=
  rmcp.handler.server.router.list_tools_result_spec tools

/--
info: 'Theorems.router.list_tools_result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.router.list_tools_result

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
theorem _root_.Theorems.router.list_prompts_result (prompts : alloc.vec.Vec model.prompt.Prompt) :
    list_prompts_result prompts ⦃ (result : model.ServerResult) =>
      result = .ListPromptsResult
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, prompts := prompts } ⦄ :=
  rmcp.handler.server.router.list_prompts_result_spec prompts

/--
info: 'Theorems.router.list_prompts_result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.router.list_prompts_result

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
theorem _root_.Theorems.router.mark_tools_list_changed (info : model.InitializeResult) :
    mark_tools_list_changed info ⦃ (result : model.InitializeResult) =>
      result =
        { info with
          capabilities :=
            { info.capabilities with tools := some { list_changed := some true } } } ⦄ :=
  rmcp.handler.server.router.mark_tools_list_changed_spec info

/--
info: 'Theorems.router.mark_tools_list_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.router.mark_tools_list_changed

end rmcp.handler.server.router
