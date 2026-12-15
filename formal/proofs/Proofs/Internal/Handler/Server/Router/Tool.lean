/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Defs.Handler
public import Proofs.Defs.ToolRouter
public import Proofs.Handler.Server.Router.Tool

@[expose] public section

/-!
# Internal spec file for `handler/server/router/tool.rs` (HS15; TRR02, TRR03, TRR04, TRR07a)

| ID | Function | Statement | Guarantee | Assumptions |
|---|---|---|---|---|
| HS15 | `into_tool_argument_error` (private) | `into_tool_argument_error_spec` | code `INVALID_PARAMS` and message starting with `"failed to deserialize parameters:"`: `Ok(Complete(CallToolResult::error([text(message)])))`, `data` dropped (H72); else `Err(error)` | (M) |
| HS15 | `…` (`_fail_fits`, `_fail_utf8`) | `into_tool_argument_error_fail_fits`, `…_fail_utf8` | (M̄): `maximumSizeExceeded`, `undef` (Lean only) | (M̄) |
| TRR02 | `Default::default` (intermediate) | `ToolRouter.Insts.CoreDefaultDefault.default_spec` | no route, no disabled name, flag `false`, no notifier | none; inherited exception (N) |
| TRR03 | `add_route` (intermediate) | `ToolRouter.add_route_spec` | the route under its `attr.name` (replacing a route of an equal key, whose key is kept; H70), entries up to order; nothing else changes, no notifier call (H85) | keys fit and distinct, name fits; inherited exceptions (P), (N) |
| TRR04 | `merge` (intermediate) | `ToolRouter.merge_spec` | `mergeEntries` (other's routes re-keyed by `attr.name`, O1; replacing the route under self's key of that text, whose `attr.name` may differ), `unionNames` of the disabled sets, up to order; self's flag and notifier (O2), no notifier call (H85) | keys fit and distinct, other's route names fit and distinct, other's disabled names distinct; inherited exceptions (P), (N) |
| TRR04 | `merge` (order-free companion) | `ToolRouter.merge_spec_unordered` | `IsMergeOf self other result`: the key set, distinct keys, where each entry comes from; disabled, flag, notifier as TRR04 | as TRR04 without "other's route names distinct"; inherited exceptions (P), (N) |
| TRR07a | `notify_if_visible` (private) | `ToolRouter.notify_if_visible_spec` | one call of the notifier, if one is installed, iff `name` is a key; nothing else changes | keys fit |

HS15 `into_tool_argument_error` (private, upstream lines 146–156 with the constant
`TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX` at line 144; patched lines 146–154, `prim::starts_with`
of hunk R1 of translation patch 22) with its two failure companions (Lean only), signed off by the
spec owner (Hoang Le Truong) on 2026-12-08 (decision HSS1) with their theorem docstrings, which are
reproduced unchanged; HS15's keeps its pre-classification label "HSR7" (bug H72, decision HSS5). It
is called by `ToolRouter::call` (line 575), not a target; it calls D03 `CallToolResult::error`, B17
`ContentBlock::text` and V01, all intermediate. Definition: `Defs.Handler.cowBytes`
(`formal/proofs/Proofs/Defs/Handler.lean`). Premise key **(M)**: when the code is `INVALID_PARAMS`,
an owned message fits in `usize::MAX` bytes and a borrowed message with the prefix is UTF-8 (the
conditional form of this UTF-8 premise is an approved exception, as G04, decision HSS4); **(M̄)**
their violations. The translated configuration and the line convention are those of the paragraphs
"Translated configuration" and "Line citations" of
`formal/specs/Specs/Handler/Server/Router/Tool.lean` (the copy with translation patches 01–25, whose
`Source:` lines are HS15's patched lines 146–154); the full text of the premises is in the section
"`handler/server`" of `formal/specs/README.md`.

## Provenance

*Proofs.* Each statement is restated as the theorem named in its docstring ("Restated as …"; the
failure companions are named after their spec theorem), proved by the spec theorem in
`formal/proofs/Proofs/Handler/Server/Router/Tool.lean` and followed by the assumptions its proof
depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace
of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged; statement
identity with the signed-off draft (decision HSS1) was checked mechanically (comments stripped,
whitespace normalised).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler
open Defs.ToolRouter

namespace rmcp.handler.server.router.tool

/-- **Spec theorem for `rmcp::handler::server::router::tool::into_tool_argument_error`** (HS15)

If the error's code is `INVALID_PARAMS` (`-32602`) and its message text starts with the bytes of
`"failed to deserialize parameters:"` (lines 144, 147–150 of the function at lines 146–156; patched
`prim::starts_with`, hunk R1: the byte prefix; tested only when the code matches, the `&&` short
circuit): `Ok` of `CallToolResponse::Complete` of the tool error result
`CallToolResult::error(vec![ContentBlock::text(error.message)])` (the `return Ok(…)` at line 152):
`result_type` `Some(COMPLETE)`, one text block whose text is the message (the same bytes; no meta,
no annotations), no structured content, `is_error` `Some(true)`, no meta; the error's `data` is
dropped. Otherwise `Err(error)` unchanged (line 155). The statement names neither
`CallToolResult::error` nor `ContentBlock::text` (intermediate).

Recorded behaviour HSR7 (scratch probe of round 1; patch-02 test `hs_into_tool_argument_error`): the
message of the SDK's argument extractors is `format!("failed to deserialize parameters: {e}")` of
the `serde_json` error (`handler/server/tool.rs` lines 26–34, 239–250), whose text quotes the
offending argument value (`invalid type: string "<instruction-like text>", expected u32`; ``unknown
variant `<instruction-like text>`, expected `A` ``); it becomes the tool result text (neutral
placeholders for the payload strings, human decision 2026-12-08). Any `INVALID_PARAMS` error with
that prefix is converted, also one returned by tool code, and its `data` is lost. Agent-safety note:
text chosen by whoever wrote the arguments (an LLM, possibly steered by injected content) is
returned to the LLM as the tool's own output; a host that treats tool output as more trusted than
model output is misled. The conversion from a JSON-RPC error to a tool result with `isError: true`
is intended: the upstream test `test_argument_deserialization_error_returns_tool_error_result`
(`router/tool.rs` lines 649–693; lines 679, 683, 691–692) expects a tool result with `is_error ==
Some(true)` whose text holds the serde message.

Premises (M), exact: when the code is `INVALID_PARAMS`, an owned message fits in `usize::MAX` bytes
(the deref for the prefix test, lines 147–150) and a borrowed message with the prefix is UTF-8 (its
`to_owned` into the text block, line 152; the `&'static str` a `Cow::Borrowed` holds). The
conditional form of this UTF-8 premise is an approved exception, as G04 (human decision 2026-12-08).
The two `_fail` companions give the other cases (Lean only). Placement: internal (private; called by
`ToolRouter::call`, line 575, not a target). Restated as `Theorems.tool.into_tool_argument_error`.
-/
theorem _root_.Theorems.tool.into_tool_argument_error (error : model.ErrorData)
    (h_fits : error.code = model.ErrorCode.INVALID_PARAMS →
      ∀ s, error.message = .Owned s → UsizeFits s)
    (h_utf8 : error.code = model.ErrorCode.INVALID_PARAMS →
      utf8Bytes "failed to deserialize parameters:" <+: cowBytes error.message →
      ∀ b, error.message = .Borrowed b → ExtModel.IsUtf8 b.val) :
    into_tool_argument_error error ⦃
      (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      if error.code = model.ErrorCode.INVALID_PARAMS ∧
          utf8Bytes "failed to deserialize parameters:" <+: cowBytes error.message then
        ∃ c : model.CallToolResult, result = .Ok (.Complete c) ∧
          c.result_type = some model.ResultType.COMPLETE ∧
          (∃ text : String, utf8Bytes text = cowBytes error.message ∧
            c.content.val = [.Text { text, «meta» := none, annotations := none }]) ∧
          c.structured_content = none ∧
          c.is_error = some true ∧
          c.«meta» = none
      else
        result = .Err error ⦄ :=
  rmcp.handler.server.router.tool.into_tool_argument_error_spec error h_fits h_utf8

/--
info: 'Theorems.tool.into_tool_argument_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.into_tool_argument_error

/-- **HS15 failure companion (Lean only)**: an `INVALID_PARAMS` error with an owned message of
more than `usize::MAX` bytes fails with `maximumSizeExceeded` (the deref for the prefix test, lines
147–150; no Rust `String` reaches the bound). Placement: internal. -/
theorem _root_.Theorems.tool.into_tool_argument_error_fail_fits
    (error : model.ErrorData) (s : String)
    (h_code : error.code = model.ErrorCode.INVALID_PARAMS) (h_owned : error.message = .Owned s)
    (h_fits : ¬ UsizeFits s) :
    into_tool_argument_error error = fail .maximumSizeExceeded :=
  rmcp.handler.server.router.tool.into_tool_argument_error_fail_fits error s h_code h_owned h_fits

/--
info: 'Theorems.tool.into_tool_argument_error_fail_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.into_tool_argument_error_fail_fits

/-- **HS15 failure companion (Lean only)**: an `INVALID_PARAMS` error with a borrowed message that
starts with the prefix and is not UTF-8 fails with `undef` (the `str::to_owned` model of the text
block, line 152; every Rust `&str` is UTF-8). Placement: internal. -/
theorem _root_.Theorems.tool.into_tool_argument_error_fail_utf8 (error : model.ErrorData) (b : Str)
    (h_code : error.code = model.ErrorCode.INVALID_PARAMS) (h_borrowed : error.message = .Borrowed b)
    (h_prefix : utf8Bytes "failed to deserialize parameters:" <+: b.val)
    (h_utf8 : ¬ ExtModel.IsUtf8 b.val) :
    into_tool_argument_error error = fail .undef :=
  rmcp.handler.server.router.tool.into_tool_argument_error_fail_utf8 error b h_code h_borrowed
    h_prefix h_utf8

/--
info: 'Theorems.tool.into_tool_argument_error_fail_utf8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.into_tool_argument_error_fail_utf8

/-! ## `ToolRouter` registration and visibility: internal statements (TRR02, TRR03, TRR04, TRR07a)

The 5 internal statements of the `ToolRouter` cycle, signed off by the spec owner (Hoang Le Truong)
with their theorem docstrings (decision TRRD16; the draft `formal/specs/Drafts/ToolRouter.lean` at
`8e629ba`, removed at incorporation), which are reproduced unchanged: TRR02 `Default::default`
(called by `new`), TRR03 `add_route` (called by `merge`), TRR04 `merge` and its order-free
companion (called by `Add::add` and `AddAssign::add_assign`), and TRR07a `notify_if_visible`
(private; called by `disable_route` and `enable_route`). Definitions: `Defs.ToolRouter`
(`formal/specs/Defs/ToolRouter.lean`) and, for TRR03, `insertRoute`
(`formal/proofs/Proofs/Defs/ToolRouter.lean`). The models relied on, the rules "Notifier counter"
and "`HashSet` order", the premises and the inherited exceptions are described in the module
docstring of `formal/specs/Specs/Handler/Server/Router/Tool.lean`; the proofs are in
`formal/proofs/Proofs/Handler/Server/Router/Tool.lean`. Statement identity with the signed-off draft
was checked mechanically (comments stripped, whitespace normalised).
-/

/-! ## TRR02: `Default for ToolRouter` (upstream lines 350–359, `fn` 351–358; patched 400–409,
`fn` 401–408) -/

/-- **Spec theorem for `<ToolRouter<S> as Default>::default`** (TRR02)

The router with no route (`HashMap::new()`, upstream line 353, patched 403), the flag
`transparent_when_not_found` `false` (line 354, patched 404), no disabled name (`HashSet::new()`,
line 355, patched 405) and no notifier (line 356, patched 406). Nothing is stated about the
`hash_builder` of the map and the set (the opaque `ExtModel.randomState`, whose review rule forbids
it). No premise; inherited exception (N), not a premise (human decision TRRD11):
`RandomState::new` panics if the operating system's random source fails; the models of
`HashMap::new` and `HashSet::new` never fail. Placement: internal
(intermediate: `new` calls it, upstream line 390). Restated as
`Theorems.tool.ToolRouter.Insts.CoreDefaultDefault.default`. -/
theorem _root_.Theorems.tool.ToolRouter.Insts.CoreDefaultDefault.default (S : Type) :
    ToolRouter.Insts.CoreDefaultDefault.default S ⦃ (result : ToolRouter S) =>
      result.map.entries = [] ∧ result.transparent_when_not_found = false ∧
      result.disabled.elements = [] ∧ result.notifier = none ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.Insts.CoreDefaultDefault.default_spec S

/--
info: 'Theorems.tool.ToolRouter.Insts.CoreDefaultDefault.default' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.Insts.CoreDefaultDefault.default

/-! ## TRR03: `ToolRouter::add_route` (upstream lines 436–440; patched 486–490) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::add_route`** (TRR03)

The route stored under its `attr.name` (`new_name = &item.attr.name`, upstream line 437; patched
`prim::tool_attr`, line 487, hunk A): the entries are, up to order, `insertRoute self.map.entries
item`: the entry whose key has the text of the name, if any, is replaced by the route under the
stored key (`HashMap::insert` keeps it; the replaced route is dropped), otherwise the route is added
under `new_name.clone()` (line 439, an equal `Cow`). Everything else is unchanged: the map's
`hash_builder` and allocator, the flag, the disabled set and the notifier (`calls` included).

`validate_and_warn_tool_name(new_name)` (line 438; HS01) is called and its result discarded: the
name is not rejected (H70: an empty, over-long or non-conforming name is registered, and `list_all`
lists it as is, unless that name is disabled). When the name draws warnings, and only then
(`tool_name_validation.rs` lines 127–129), `issue_tool_name_warning` (lines 110–121) emits `tracing`
events: a header naming the tool, one line per validation warning and three fixed lines; modelled as
`ok ()`, so nothing is stated about them (the name is logged unescaped, H74). A later route with the
name of an earlier one replaces it silently (H70). No notifier call (H85: the visible tool list can
change, but `add_route` never calls `notify_if_visible`); the notifier is unchanged. A name that is
in the disabled set stays disabled, so the new route is hidden (doc comment of `remove_route`, lines
449–455). Agent-safety note: a tool registered later under the name of an earlier one shadows it
without a warning about the replacement (H70; HS01 may warn about the name's format), and a client
that holds the tool list is not told of the change (H85), so an agent can keep calling a name whose
handler has changed, until it lists the tools again.

Premises: the keys and the new name fit (`KeysFit self`, `NameFits (routeName item)`; every
comparison derefs both names) and the keys are pairwise distinct (`KeysDistinct self`, the `HashMap`
invariant; the model replaces only the first equal key). Inherited exception (P), not a premise: the
replaced route is dropped (line 439), which runs the `Drop` of its handler closure (caller code) and
may panic. Inherited exception (N), not a premise, through HS01 (human decision TRRD12):
`validate_tool_name`, which HS01 calls for every name, builds for a name of 1 to 128 bytes (the
earlier returns, lines 32–44, skip it) a `HashSet::new()` and a collected `HashSet<char>`
(`tool_name_validation.rs` lines 71–75), each taking `RandomState::new`, which panics if the
operating system's random source fails; the model (through `invalid_chars_message`) never fails. Not
covered, as for HS01 (TRUSTED_BASE, "Tracing events"): a caller-installed `tracing` subscriber that
panics or blocks on these events (`tool_name_validation.rs` lines 110–121, 127–129); TRRD13. Not
covered, as in the module docstring (TRRD15): the drop of the replaced route's `Tool` (line 439),
recursive through its `serde_json` values, which may overflow the stack on a deeply nested value.
Placement: internal (intermediate: `merge` calls it, line 445). Restated as
`Theorems.tool.ToolRouter.add_route`. -/
theorem _root_.Theorems.tool.ToolRouter.add_route
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) (item : handler.server.router.tool.ToolRoute S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_name : NameFits (routeName item)) :
    ToolRouter.add_route serviceMaybeSendInst self item ⦃ (result : ToolRouter S) =>
      ∃ entries, entries.Perm (insertRoute self.map.entries item) ∧
        result = { self with map := { self.map with entries } } ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.add_route_spec serviceMaybeSendInst self item
    h_keys_fit h_keys h_name

/--
info: 'Theorems.tool.ToolRouter.add_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.add_route

/-! ## TRR04: `ToolRouter::merge` (upstream lines 442–447; patched 492–497) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::merge`** (TRR04)

The disabled names of `other` added to self's (`self.disabled.extend(other.disabled)`, upstream line
443; patched `prim::extend_names`, line 493, hunk M): up to order `unionNames`, self's names then
those of `other` whose text self lacks (a stored name is kept). Then each route of `other`
(`other.map.into_values()`, line 444) added by `add_route` (line 445): up to order the entries are
`mergeEntries self.map.entries other.map.entries`, self's entries whose key is the name of no route
of `other`, then each route of `other` under its `attr.name` (self's stored key of that text, if
any; the route it replaces is the one stored under that key, whose own `attr.name` may differ,
O1). Everything else is self's: the map's `hash_builder` and allocator, the flag
`transparent_when_not_found` and the notifier, `calls` included.

Recorded: O1 (re-keying): a route of `other` stored under a key other than its name ends up under
its name, and silently replaces a route of self of that name (H70). O2: `other`'s notifier and flag
are dropped; the result keeps self's (TRRSR-1). H85: no notifier call although the visible list
can change. The routes of `other` whose name is disabled (in self or in `other`) are registered and
stay hidden. Agent-safety note: a router merged in later silently shadows self's tools of the same
names, also through routes it stores under other keys (O1, H70), and connected clients are not told
(H85).

Premises: self's keys fit and are pairwise distinct (`KeysFit self`, `KeysDistinct self`); the
route names of `other` fit (`RouteNamesFit other`); `other`'s disabled names are pairwise distinct
(`DisabledDistinct other`, the `HashSet` invariant; the model of `extend` keeps the first of equal
names); and the route names of `other` are pairwise distinct (`RouteNamesDistinct other`): the
order exclusion of the `into_values` model (Rust's order is the unspecified table order; with two
routes of one name the surviving one depends on it; see `merge_spec_unordered` for that case).
Inherited exception (P), not a premise: the replaced routes and `other`'s notifier are dropped,
which runs caller `Drop` impls that may panic; inherited exception (N), not a premise, through
`add_route` and HS01, as TRR03 (TRRD12); and the `tracing` boundary, not covered, as TRR03
(TRRD13). Not covered, as in the module docstring (TRRD15): the drop of the replaced routes'
`Tool`s (lines 444–446, through line 439), which may overflow the stack on a deeply nested value.
Placement: internal (intermediate: `Add::add` and
`AddAssign::add_assign` call it, lines 611, 621). Restated as `Theorems.tool.ToolRouter.merge`. -/
theorem _root_.Theorems.tool.ToolRouter.merge
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self other : ToolRouter S) (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other)
    (h_disabled : DisabledDistinct other) :
    ToolRouter.merge serviceMaybeSendInst self other ⦃ (result : ToolRouter S) =>
      ∃ entries elements, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        elements.Perm (unionNames self.disabled.elements other.disabled.elements) ∧
        result = { self with map := { self.map with entries },
                             disabled := { self.disabled with elements } } ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.merge_spec serviceMaybeSendInst self other h_keys_fit
    h_keys h_names_fit h_names h_disabled

/--
info: 'Theorems.tool.ToolRouter.merge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.merge

/-- **Order-free companion of TRR04 for `ToolRouter::merge`** (TRR04)

Without the premise `RouteNamesDistinct other` (two routes of `other` may carry one name, O1), what
does not depend on the order of `into_values` (upstream line 444): the keys of the result are
pairwise distinct and their texts are those of self's keys and of `other`'s route names; each entry
is either an entry of self whose key is the name of no route of `other`, or a route of `other`
stored under a key with the text of its `attr.name` (O1); with several routes of `other` of one
name, one of them survives, which one is not stated. The map's `hash_builder`, the flag and the
notifier are self's (O2, H85); the disabled names as in TRR04. All of it is `IsMergeOf self other
result`, the definition shared with the companions of TRR15 and TRR16 (TRRD11), so that the three
cannot drift. Agent-safety note as TRR04. Premises as TRR04 without `RouteNamesDistinct other`;
inherited exceptions (P), (N), as TRR04, and the `tracing` boundary, not covered, as TRR03 (TRRD13);
the drop of the replaced routes' `Tool`s, not covered, as TRR04 (TRRD15). Placement: internal (names
an intermediate function). Restated as
`Theorems.tool.ToolRouter.merge_unordered`. -/
theorem _root_.Theorems.tool.ToolRouter.merge_unordered
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self other : ToolRouter S) (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_disabled : DisabledDistinct other) :
    ToolRouter.merge serviceMaybeSendInst self other ⦃ (result : ToolRouter S) =>
      IsMergeOf self other result ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.merge_spec_unordered serviceMaybeSendInst self other
    h_keys_fit h_keys h_names_fit h_disabled

/--
info: 'Theorems.tool.ToolRouter.merge_unordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.merge_unordered

/-! ## TRR07a: `ToolRouter::notify_if_visible` (private; upstream lines 552–558; patched 602–608) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::notify_if_visible`**
(TRR07a)

If `name` is a key of the map (`self.map.contains_key(name)`, upstream line 553): the notifier, if
any, called once (`notifyOnce`: `calls` plus one; `notifier()`, line 556; patched
`prim::notify(notifier)`, line 606, hunk N2); otherwise the router unchanged. The map, the flag and
the disabled set are unchanged. Despite its name, the function checks only the key, not the disabled
set (its callers check visibility first, `disable_route` line 474, or call it after removing the
name, `enable_route` line 486). Upstream it takes `&self` (line 552); patch 25 (hunk N2) makes it
`&mut self` (Aeneas issue tool-router-2, unsupported nested borrows), which also lets the model's
`notify` thread the ghost counter (TRRD3); by the rule "Notifier counter" nothing here concludes
that the result differs from the argument. O5 (a bug, low): this is where the callback runs
(upstream line 556, patched 606); a Rust callback can panic (O5; the SDK's own, outside a Tokio
runtime: `bind_peer_notifier`'s always, the deferred one of `Router::new` once a peer is bound;
lines 523, 542) or not return (a caller's callback that blocks); neither is modelled (TRRD14), the
model's `notify` is always `ok`.

Premise: the keys fit (`KeysFit self`). Placement: internal (private). Restated as
`Theorems.tool.ToolRouter.notify_if_visible`. -/
theorem _root_.Theorems.tool.ToolRouter.notify_if_visible
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self) :
    ToolRouter.notify_if_visible serviceMaybeSendInst self «name» ⦃ (result : ToolRouter S) =>
      result =
        if «name».val ∈ keyBytes self then { self with notifier := notifyOnce self.notifier }
        else self ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.notify_if_visible_spec serviceMaybeSendInst self «name»
    h_keys_fit

/--
info: 'Theorems.tool.ToolRouter.notify_if_visible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.notify_if_visible

end rmcp.handler.server.router.tool
