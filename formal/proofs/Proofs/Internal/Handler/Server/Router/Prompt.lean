/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Handler.Server.Router.Prompt

@[expose] public section

/-!
# Internal spec file for `handler/server/router/prompt.rs` (PRR03, PRR04)

| ID | Function | Linkage | Statement | Guarantee | Premises |
|---|---|---|---|---|---|
| PRR03 | `add_route` (intermediate) | `patch-26` | `PromptRouter.add_route_spec` | the route under its `attr.name`, silently replacing the route of an equal key, whose key is kept (O1); entries up to order | keys fit and distinct, name fits; exception (P) |
| PRR04 | `merge` (intermediate) | `patch-26` | `PromptRouter.merge_spec` | `mergeEntries` up to order: other's routes re-keyed by `attr.name` (O2), replacing the routes under self's keys of those texts (O1, O11) | self's keys fit and distinct, other's route names fit and distinct; exception (P) |
| PRR04 | `merge` (order-free companion) | `patch-26` | `PromptRouter.merge_spec_unordered` | `IsMergeOf self other result`: the key set, distinct keys, where each entry comes from and its key | as PRR04 without "other's route names distinct"; exception (P) |

The 3 internal statements of the `PromptRouter` cycle, signed off by the spec owner (Hoang Le
Truong) on 2026-12-16 with their theorem docstrings (decision PRRD8; the draft
`formal/specs/Drafts/PromptRouter.lean` at `2cb8d8d`, removed at incorporation), which are
reproduced unchanged: PRR03 `add_route` (called by `merge`, line 164, and `with_route`, line 154)
and PRR04 `merge` with its order-free companion (called by `Add::add`, line 205, and
`AddAssign::add_assign`, line 215). Definitions: `Defs.PromptRouter`
(`formal/specs/Defs/PromptRouter.lean`). The line convention, the translated configuration, the
models relied on, the rule "`HashSet` order", the premises, exception (P) and what is not covered
(decision PRRD9), the known gap about the kept key (decision PRRD10) and the observations O1–O11 are
described in the module docstring of `formal/specs/Specs/Handler/Server/Router/Prompt.lean`.

## Provenance

*Proofs.* Each statement is restated as the theorem named in its docstring ("Restated as …"), proved
by the spec theorem in `formal/proofs/Proofs/Handler/Server/Router/Prompt.lean` and followed by the
assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`. The restatements
stay in the namespace of the function (`theorem _root_.Theorems.…`), so that the statement text is
unchanged; statement identity with the signed-off draft (decision PRRD8) was checked mechanically
(whitespace normalised; the docstrings byte for byte).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` and `service.…` in the statements; theorems named in full
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)
open Defs.ToolRouter (nameBytes)
open Defs.PromptRouter

namespace rmcp.handler.server.router.prompt

/-! ## PRR03: `PromptRouter::add_route` (lines 158–160; patched 176–179) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::add_route`** (PRR03)

The route stored under its `attr.name` (`self.map.insert(item.attr.name.clone().into(), item)`, line
159; patched `prim::prompt_attr(&item).name.clone().into()`, lines 177–178, hunk A): the entries
are, up to order, `insertRoute self.map.entries item`: the entry whose key has the text of the name,
if any, is replaced by the route under the stored key (`HashMap::insert` keeps it; the replaced
route is dropped), otherwise the route is added under the name as an owned key. Every other entry is
unchanged, also one whose route has the same `attr.name` under another key (O2). The map's
`hash_builder` and allocator are unchanged.

Recorded: O1: the replacement is silent (no error, no log, no return value), and no name is
validated or warned about (unlike `ToolRouter::add_route`, tool.rs 436–440): an empty, over-long or
look-alike name is registered, and `list_all` lists it as it is. O6: no
`notifications/prompts/list_changed` is sent. Agent-safety note: a prompt registered later under the
name of an earlier one takes its place silently, so an agent or user who selects a known prompt name
can get another template, and a client that holds the prompt list is not told.

Premises: the keys and the new name fit (`KeysFit self`, `UsizeFits (routeName item)`; every
comparison derefs both names) and the keys are pairwise distinct (`KeysDistinct self`, the `HashMap`
invariant; the model replaces only the first equal key). Exception (P), not a premise: the replaced
route is dropped (line 159), which runs the `Drop` of its handler closure (caller code) and may
panic. Not covered, as in the module docstring: the drop of the replaced route's `Prompt`, recursive
through the `serde_json` values of its `_meta`, which may overflow the stack on a deeply nested
value. Linkage `patch-26`: a statement about the copy with translation patch 26. Placement: internal
(intermediate: `merge`, line 164, and `with_route`, line 154, call it). Restated as
`Theorems.prompt.PromptRouter.add_route`. -/
theorem _root_.Theorems.prompt.PromptRouter.add_route
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : PromptRouter S) (item : handler.server.router.prompt.PromptRoute S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_name : UsizeFits (routeName item)) :
    PromptRouter.add_route serviceMaybeSendInst self item ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (insertRoute self.map.entries item) ∧
        result = { map := { self.map with entries } } ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.add_route_spec serviceMaybeSendInst self item
    h_keys_fit h_keys h_name

/--
info: 'Theorems.prompt.PromptRouter.add_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.add_route

/-! ## PRR04: `PromptRouter::merge` (lines 162–166; patched 181–185) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::merge`** (PRR04)

Each route of `other` (`other.map.into_values()`, line 163) added by `add_route` (line 164): up to
order the entries are `mergeEntries self.map.entries other.map.entries`, self's entries whose key is
the name of no route of `other`, then each route of `other` under its `attr.name` (self's stored key
of that text, if any; the route it replaces is the one stored under that key, whose own `attr.name`
may differ, O2). The map's `hash_builder` and allocator are self's.

Recorded: O11 and O1: for a name in both routers `other`'s route wins, silently. O2 (re-keying): a
route of `other` stored under a key other than its name ends up under its name, also when self is
empty. O6: no `notifications/prompts/list_changed`. Agent-safety note: a router merged in later
silently shadows self's prompts of the same names, also through routes it stores under other keys,
and connected clients are not told.

Premises: self's keys fit and are pairwise distinct (`KeysFit self`, `KeysDistinct self`); the route
names of `other` fit (`RouteNamesFit other`) and are pairwise distinct (`RouteNamesDistinct other`):
the order exclusion of the `into_values` model (Rust's order is the unspecified table order; with
two routes of one name the surviving one depends on it, O3; see `merge_spec_unordered` for that
case). Nothing is needed of `other`'s keys, which the function does not read. Exception (P), not a
premise: the replaced routes are dropped, which runs caller `Drop` impls that may panic. Not
covered, as PRR03: the drop of the replaced routes' `Prompt`s, which may overflow the stack on a
deeply nested value. Linkage `patch-26`: a statement about the copy with translation patch 26.
Placement: internal (intermediate: `Add::add` and `AddAssign::add_assign` call it, lines 205, 215).
Restated as `Theorems.prompt.PromptRouter.merge`. -/
theorem _root_.Theorems.prompt.PromptRouter.merge
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self other : PromptRouter S) (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other) :
    PromptRouter.merge serviceMaybeSendInst self other ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        result = { map := { self.map with entries } } ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.merge_spec serviceMaybeSendInst self other
    h_keys_fit h_keys h_names_fit h_names

/--
info: 'Theorems.prompt.PromptRouter.merge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.merge

/-- **Order-free companion of PRR04 for `PromptRouter::merge`** (PRR04)

Without the premise `RouteNamesDistinct other` (two routes of `other` may carry one name, O3), what
does not depend on the order of `into_values` (line 163): the keys of the result are pairwise
distinct and their texts are those of self's keys and of `other`'s route names; each entry is either
an entry of self whose key is the name of no route of `other`, or a route of `other` stored under
self's key of the text of its `attr.name`, if any, or else under that name as an owned key
(`keyFor`, O2); with several routes of `other` of one name, one of them is stored under it, which
one is not stated. The map's `hash_builder` is self's. All of it is `IsMergeOf self other result`,
the definition shared with the companions of PRR08 and PRR09, so that the three cannot drift; it
fixes the key of an entry with a route of `other` whole, unlike the TRR04 companion (TRRD12 (2)).
Agent-safety note as PRR04; in the case this companion adds, which of `other`'s prompts of one name
is served can differ between runs. Premises as PRR04 without `RouteNamesDistinct other`; exception
(P) and the drop of the replaced routes' `Prompt`s, not covered, as PRR04. Linkage `patch-26`: a
statement about the copy with translation patch 26. Placement: internal (names an intermediate
function). Restated as `Theorems.prompt.PromptRouter.merge_unordered`. -/
theorem _root_.Theorems.prompt.PromptRouter.merge_unordered
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self other : PromptRouter S) (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) :
    PromptRouter.merge serviceMaybeSendInst self other ⦃ (result : PromptRouter S) =>
      IsMergeOf self other result ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.merge_spec_unordered serviceMaybeSendInst self
    other h_keys_fit h_keys h_names_fit

/--
info: 'Theorems.prompt.PromptRouter.merge_unordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.merge_unordered

end rmcp.handler.server.router.prompt
