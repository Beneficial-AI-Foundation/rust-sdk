/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Handler.Server.Router.Tool

@[expose] public section

/-!
# Public API of `crates/rmcp/src/handler/server/router/tool.rs` (TRR01, TRR05–TRR17)

The 16 top-level statements of `ToolRoute::name` and the registration and visibility API of
`ToolRouter<S>` in `crates/rmcp/src/handler/server/router/tool.rs`, signed off by the spec owner
(Hoang Le Truong) with their theorem docstrings (decision TRRD16; the draft
`formal/specs/Drafts/ToolRouter.lean` at `8e629ba`, sha256
`6fc269ebf81e32da4225ddfceaa96fe44f28d8b18f97118c23d6f5ad1fc438b9`, removed at incorporation),
which are reproduced unchanged; drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`), revised
in rounds 2 to 5 and after round 5 (findings S1–S12, U1, U4–U8, V1–V6, W1–W6, X1–X8, X10, TFc-1,
TFc-2; human decisions TRRD10–TRRD15). The table lists all 21 statements of the cycle; the 5
internal ones (TRR02, TRR03, TRR04 and its order-free companion, TRR07a) are restated in
`formal/proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`.

| ID | Function | Statement | Guarantee | Premises |
|---|---|---|---|---|
| TRR17 | `ToolRoute::name` | `ToolRoute.name_spec` | the bytes of the route's `attr.name` | name fits |
| TRR02 | `Default::default` (intermediate) | `ToolRouter.Insts.CoreDefaultDefault.default_spec` | no route, no disabled name, flag `false`, no notifier | none; inherited exception (N) |
| TRR01 | `new` | `ToolRouter.new_spec` | as TRR02 | none; inherited exception (N) |
| TRR03 | `add_route` (intermediate) | `ToolRouter.add_route_spec` | the route under its `attr.name` (replacing a route of an equal key, whose key is kept; H70), entries up to order; nothing else changes, no notifier call (H85) | keys fit and distinct, name fits; inherited exceptions (P), (N) |
| TRR04 | `merge` (intermediate) | `ToolRouter.merge_spec` | `mergeEntries` (other's routes re-keyed by `attr.name`, O1; replacing the route under self's key of that text, whose `attr.name` may differ), `unionNames` of the disabled sets, up to order; self's flag and notifier (O2), no notifier call (H85) | keys fit and distinct, other's route names fit and distinct, other's disabled names distinct; inherited exceptions (P), (N) |
| TRR04 | `merge` (order-free companion) | `ToolRouter.merge_spec_unordered` | `IsMergeOf self other result`: the key set, distinct keys, where each entry comes from; disabled, flag, notifier as TRR04 | as TRR04 without "other's route names distinct"; inherited exceptions (P), (N) |
| TRR05 | `remove_route` | `ToolRouter.remove_route_spec` | the entries without the key `name`, up to order; disabled set kept; no notifier call (H85) | keys fit and distinct; inherited exception (P) |
| TRR06 | `has_route` | `ToolRouter.has_route_spec` | `name` is a key and not disabled (O1: by key) | keys and disabled fit |
| TRR07 | `disable_route` | `ToolRouter.disable_route_spec` | `true` iff the name was not disabled; name inserted; one call of the notifier, if one is installed, iff it was a key and not disabled (O3) | caller code, fits; inherited exception (I) (TRRD13) |
| TRR08 | `enable_route` | `ToolRouter.enable_route_spec` | `true` iff the name was disabled; name removed; one call of the notifier, if one is installed, iff it was disabled and is a key (O3) | fits, disabled distinct |
| TRR09 | `is_disabled` | `ToolRouter.is_disabled_spec` | `name` is a key and disabled | keys and disabled fit |
| TRR10 | `with_disabled` | `ToolRouter.with_disabled_spec` | name inserted; no notifier call (O4) | caller code, fits; inherited exception (I) (TRRD13) |
| TRR11 | `set_notifier` | `ToolRouter.set_notifier_spec` | a notifier with `calls = 0` installed; nothing else changes | none; inherited exception (P) |
| TRR12 | `clear_notifier` | `ToolRouter.clear_notifier_spec` | no notifier; nothing else changes | none; inherited exception (P) |
| TRR07a | `notify_if_visible` (private) | `ToolRouter.notify_if_visible_spec` | one call of the notifier, if one is installed, iff `name` is a key; nothing else changes | keys fit |
| TRR13 | `list_all` | `ToolRouter.list_all_spec` | a permutation of `visibleTools` (filtered by `attr.name`, O1) sorted by name bytes | visible tools fit |
| TRR14 | `get` | `ToolRouter.get_spec` | `None` if `name` is disabled, else the `attr` of the route keyed `name` | keys and disabled fit, keys distinct |
| TRR15 | `Add::add` | `ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_spec` | as TRR04 | as TRR04; inherited exceptions (P), (N) |
| TRR15 | `Add::add` (order-free companion) | `ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_spec_unordered` | `IsMergeOf self other result`, as the TRR04 companion | as the TRR04 companion; inherited exceptions (P), (N) |
| TRR16 | `AddAssign::add_assign` | `ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_spec` | as TRR04 | as TRR04; inherited exceptions (P), (N) |
| TRR16 | `AddAssign::add_assign` (order-free companion) | `ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_spec_unordered` | `IsMergeOf self other result`, as the TRR04 companion | as the TRR04 companion; inherited exceptions (P), (N) |

**Targets** (human decision TRRD1, scope Medium; translation patch 25 signed off, TRRD9): the
registration and visibility API of `ToolRouter<S>` and `ToolRoute::name` in
`crates/rmcp/src/handler/server/router/tool.rs`, all eighteen with linkage `patch-25` (hunk N1
changes the type `ToolRouter` and hunk A the read of `attr` in `ToolRoute::name`, so none is
`ORIGINAL`). Not covered (TRRD1): `IntoIterator`, the `WithToolAttr` builders, `with_route`,
`with_sync_tool`, `with_async_tool`, `bind_peer_notifier`, `deferred_peer_notifier`, `call`, `Clone`
and `Debug` of `ToolRouter`; and, of this file, `ToolRoute::new` (upstream line 185),
`ToolRoute::new_dyn` (197), `Debug` and `Clone` of `ToolRoute` (165, 175), the trait `IntoToolRoute`
and its impls (216–250, 288–296; the impl for `WithToolAttr`) and `CallToolHandlerExt` with its impl
(252–276).

**Line citations.** "Upstream" lines are those of `7caec76`; "patched" lines are those of the copy
with translation patches 01–25, which are the `Source:` lines of `Rmcp/Funs.lean` (patch 02's hunk
of this file lies after them, so they are the same with or without it). The struct `ToolRouter` is
at upstream lines 324–334 (`map` 327, `transparent_when_not_found` 329, `disabled` 331, `notifier`
333), patched 374–384 (`notifier: Option<prim::Notifier>` 383); `ToolRoute` at upstream 158–163,
patched 208–213; the module `prim` at patched 159–206, created by translation patch 22 (hunk R1,
`starts_with`, lines 160–162), to which patch 25 adds lines 164–205 (`Notifier` 167, `notifier`
170–172, `notify` 176–178, `tool_attr` 182–184, `visible_tools` 188–196, `extend_names` 200–205).
Per statement (upstream, then patched; for the trait impls TRR02, TRR15, TRR16 the impl block, then
the `fn` lines that are the `Source:` lines of `Funs.lean`): TRR17 upstream 211–213, patched
261–263; TRR02 impl 350–359, patched 400–409, `fn default` 351–358, patched 401–408; TRR01
389–391, patched 439–441; TRR03 436–440, patched 486–490; TRR04 442–447, patched 492–497; TRR05
456–458, patched 506–508; TRR06 462–464, patched 512–514; TRR07 472–479, patched 522–529; TRR08
483–489, patched 533–539; TRR09 494–496, patched 544–546; TRR10 503–506, patched 553–556; TRR11
509–511, patched 559–561; TRR12 513–515, patched 563–565; TRR07a 552–558, patched 602–608; TRR13
581–590, patched 631–635; TRR14 596–601, patched 641–649; TRR15 impl 604–614, patched 652–662,
`fn add` 610–613, patched 658–661; TRR16 impl 616–623, patched 664–671, `fn add_assign` 620–622,
patched 668–670.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (the feature list
of plan Section 15, human decision H1), with `overflow-checks=true` and `debug-assertions=true`;
Charon 0.1.343, Aeneas `nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas
`nightly-2026.12.08-0a8562f`); the copy with translation patches 01–25.

**Models relied on** (`formal/trusted/Rmcp/{TypesExternal,FunsExternal}.lean`, sections
"`ToolRouter` registration and visibility"; human decisions TRRD2–TRRD8; evidence
`formal/trusted/evidence/README.md`, "`ToolRouter` externals"): the abstract `ToolRoute` with the
opaque projection `ExtModel.toolAttr` (TRRD2; used here only unopened, in `routeName`,
`visibleTools` and the result of `get`; the facts about the `attr` of the routes of a router enter
only as premises on those routes); the ghost notifier counter `prim::Notifier` (`notifier` gives
`calls := 0`, `notify` adds one; TRRD3); `HashMap::{new, insert, remove, contains_key, get,
into_values}` with `IntoValues::next`, `HashSet::{new, insert, contains, remove}` over association
lists (hashing not modelled; exact up to the order of entries and elements), `prim::visible_tools`
(exact up to that order and the clone of each `Tool`) and `prim::extend_names` (exact up to that
order); the `Cow` models (`Deref`, `Borrow`, `Clone`, `PartialEq`, `Ord`, and the `hash` method of
`Hash`; byte equality and byte order of the `str` a `Cow` derefs to), with the translated instances
`Eq` and `Hash` of `Cow` built over them; `slice::sort_by` as the stable insertion sort
`ExtModel.sortBy` (TRRD4); HS01 `validate_and_warn_tool_name` (patch 22; its `tracing` events are
`ok ()`).

**Rule "Notifier counter"** (TRRD3, TRRD5, TRRD8; `docs/TRUSTED_BASE.md`). The statements below only
say that an operation leaves the field `notifier` unchanged (`result = { self with … }` with no
`notifier` field), that it adds one to its `calls` (`Defs.ToolRouter.notifyOnce`), that the field is
`none` (TRR01, TRR02, TRR12), or that `set_notifier` installs a notifier with `calls = 0` (TRR11,
stated as "some notifier `n` with `n.calls = 0`"). None compares notifiers from different
`set_notifier` calls, relates the `calls` of two different notifiers, or concludes that two values
differ. **The statements hold for the ghost-counter model only** (O5, a bug, low, TRRD10): the
model's `notify` is always `ok`, while a Rust callback can panic (O5; the SDK's own callbacks call
`tokio::spawn`, which panics outside a Tokio runtime: `bind_peer_notifier`'s always, upstream lines
519–529, the deferred one of `Router::new` once a peer is bound, lines 531–550) or not return (a
caller's callback that blocks); neither is modelled (TRRD14). On a panic, `disable_route` panics
before its insert and leaves the tool enabled, and `enable_route` panics after its removal. What the
callback does is not modelled.

**Rule "`HashSet` order"** (extended to `HashMap` entries, decision of 2026-12-09). Every
changed entry list or element list is stated up to `List.Perm`, never as a list; `list_all` is
stated as a permutation of the visible tools that is sorted by name bytes, which leaves the order of
tools with equal names (possible only through the public field `map`, O1) to the model. The
`hash_builder` of a result map or set is stated only as that of the argument (it is part of
`{ self with … }`); the defaults TRR01, TRR02 state nothing about it (rule of
`ExtModel.randomState`). `merge`, `Add` and `AddAssign` add the other router's routes in the
model's order of `into_values`, which matters only when two of them carry equal `attr` names
(O1); `merge_spec` and the statements of TRR15, TRR16 exclude that case by a premise
(`RouteNamesDistinct other`); the three order-free companions `merge_spec_unordered`,
`add_spec_unordered` and `add_assign_spec_unordered` (TRRD11) state, through the one definition
`IsMergeOf`, only what does not depend on it.

**The comparator of `list_all`** (`|a, b| a.name.cmp(&b.name)`, upstream line 588, patched 633)
is, in the model, `Ord for Cow<str>` (`Deref` of both names, then `Ord for str`, the byte order
`ExtModel.bytesCmp`): a total order of the name bytes, so a total preorder of the tools that does
not fail once the names fit (`NameFits`) and has no state. The stated exception of the
`sort_by` model (TRRD4: comparators that are not total preorders) therefore does not apply.

**Premises.** Every premise is a Lean-only bound or a Rust invariant that every Rust value meets:
`NameFits`, `KeysFit`, `DisabledFit`, `RouteNamesFit` (an owned name has at most `usize::MAX` bytes,
the bound of the model of `String::as_bytes`, reached through `Deref`/`Borrow` of `Cow`),
`KeysDistinct`, `DisabledDistinct` (the `HashMap`/`HashSet` invariant, which the association lists
do not carry; the models of `insert` and `remove` touch only the first equal key), the length bound
of TRR13 (the size convention of `visible_tools` and `sort_by`), or a description of caller code
(**caller code**, TRR07, TRR10: the caller's `name.into()` returns `n`, `h_into`). One premise is
not a Rust invariant: `RouteNamesDistinct other` of TRR04, TRR15, TRR16 (the order exclusion above;
the routes of a map filled only through `add_route` meet it, as long as no `attr.name` is changed
afterwards through the public field `map`). TRR14 also takes `KeysDistinct`, which its model does
not need (TRRD11). Inherited exceptions, **not premises** (keys of `formal/specs/README.md`):
**(N)** TRR01, TRR02; through HS01 TRR03, TRR04, TRR15, TRR16 and their companions (TRRD11, TRRD12):
`HashMap::new` and `HashSet::new` (and the `HashSet`s that `validate_tool_name` builds,
`tool_name_validation.rs` lines 71–75) take `RandomState::new`, which panics if the operating
system's random source fails; the models never fail; **(P)** TRR03, TRR04 and its companion, TRR05,
TRR11, TRR12, TRR15, TRR16 and their companions: a caller `Drop` impl that panics, run when a route
(its handler closure) or a notifier callback is dropped (TRUSTED_BASE, "`ToolRouter` registration
and visibility", item (6)); next to (P), not covered (drop glue is not modelled; TRUSTED_BASE,
"`ToolRouter` registration and visibility", item (6); human decision TRRD15), for TRR03, TRR04,
TRR05, TRR15, TRR16 and the companions: the drop of a replaced or removed route's `Tool` (upstream
lines 439, 444–446, 457), recursive through the `serde_json` values of its `_meta` and, when the
last reference goes, of its schema maps, may overflow the stack on a deeply nested value; **(I)**
TRR07, TRR10: a caller conversion (`Into<Cow<'static, str>>`, `name.into()`, upstream lines 473,
504) with side effects outside its argument, which the premise `h_into` does not describe (human
decision TRRD13). Not covered, inherited through HS01 by TRR03, TRR04, TRR15, TRR16 and their
companions, as for HS01 (TRUSTED_BASE, "Tracing events"): a caller-installed `tracing` subscriber
that panics or blocks on these events (`tool_name_validation.rs` lines 110–121, 127–129); TRRD13.

**Known gap: the stored key and the stored name** (decision PRRD13). `keyFor`, `insertRoute` and
`mergeEntries` (TRR03, TRR04, TRR15, TRR16) rest on `HashMap::insert` keeping the stored key of an
equal one, and `insertName` and `unionNames` (TRR04, TRR07, TRR10, TRR15, TRR16) on
`HashSet::insert` keeping the stored element (`unionNames` through `HashSet::extend`, in hashbrown
0.17.1 a loop of `insert`, `src/map.rs` lines 4867–4882). No patch-02 test pins either: mutants that
replace them pass the `trr_*` tests. The evidence is the std documentation
(`std/src/collections/hash/map.rs` lines 1308–1311, `set.rs` lines 1016–1018) and reviewers' runs of
the Rust code (`formal/trusted/evidence/README.md`, "`ToolRouter` externals").

**Placement.** Top-level public (this file; restated as `Theorems.tool.<Type>.<function>`): TRR17
`Theorems.tool.ToolRoute.name`, TRR01 `Theorems.tool.ToolRouter.new`, TRR05 `…remove_route`, TRR06
`…has_route`, TRR07 `…disable_route`, TRR08 `…enable_route`, TRR09 `…is_disabled`, TRR10
`…with_disabled`, TRR11 `…set_notifier`, TRR12 `…clear_notifier`, TRR13 `…list_all`, TRR14 `…get`,
TRR15 `Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add` and
`…add_unordered`, TRR16 `Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign`
and `…add_assign_unordered`. Internal
(`formal/proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`, next to HS15): TRR02
`Theorems.tool.ToolRouter.Insts.CoreDefaultDefault.default` (called by `new`), TRR03 `…add_route`
(called by `merge`), TRR04 `…merge` and `…merge_unordered` (called by `Add`, `AddAssign`), TRR07a
`…notify_if_visible` (private; called by `disable_route`, `enable_route`). Consequence (human
decision TRRD11, as RTD7): HS01 `validate_and_warn_tool_name` is intermediate (`add_route` calls it,
upstream line 438, patched 488); its restatement, statement unchanged, has moved from
`formal/specs/Specs/Handler/Server/ToolNameValidation.lean` (removed) to
`formal/proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean`; its definitions stay in
`formal/specs/Defs/Handler.lean`. Definitions: `Defs.ToolRouter`
(`formal/specs/Defs/ToolRouter.lean`), except `insertRoute`, used only by TRR03
(`formal/proofs/Proofs/Defs/ToolRouter.lean`).

**Behaviours recorded.** Bugs: H70 (TRR03, TRR04, TRR15, TRR16: a later route of the same name
replaces the earlier one silently; names are not validated: HS01's result is discarded, so any name
is registered and listed, unless that name is disabled); H85 (TRR03, TRR04, TRR05, TRR15, TRR16: no
notifier call, `notifier` unchanged with its `calls`); O1 and O5 of the translation stage
(`trusted/evidence/README.md`), bugs, low (human decision TRRD10; H numbers assigned with the
records): O1 (TRR13 filters by `attr.name` and can list a name twice; TRR05, TRR06, TRR08, TRR09,
TRR14, TRR07, TRR07a check the key (TRR05: TRRD14); TRR04, TRR15, TRR16 re-key by `attr.name`), O5
(above). Recorded behaviours (TRRD10): O2 (TRR04, TRR15, TRR16 keep self's notifier and flag), O3
(TRR07's call, when there is one, comes before its insert, TRR08's after its removal: the order is
not visible in the model, whose `calls` only shows that one call happened), O4 (TRR10 never calls).
Found at this stage (from reading), for the owner to classify: TRRSR-1, a consequence of O2
(cross-reference H85): `a + b` keeps the notifier of the left operand `a`, so `router.tool_router +=
other` and `router.tool_router + other` keep the deferred notifier that `Router::new` installs
(`router.rs` lines 32–34; if `tool_router` still holds it), while `other + router.tool_router`, or
assigning to the public field `router.tool_router` a router that does not carry its notifier, drop
it (`router.tool_router = router.tool_router + other` keeps it), and later changes of the tool list
are notified by the router only through the notifier the result carries, if any; TRRSR-2, under O1
(TRR13): the relative order of listed tools with equal names follows the hash table, so it is
unspecified in Rust and may differ between runs.

A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and
that its result satisfies `P`. No target returns a Rust `Result`.

**No concrete vectors.** A `rfl` or `decide +kernel` vector cannot be checked here: a route exists
only as a value of the opaque carrier `ExtModel.ToolRouteCarrier`, whose `attr` is the opaque
`ExtModel.toolAttr` (no closed route has a known name), every map and set built by `new` holds the
opaque `ExtModel.randomState`, Aeneas' `Result` is `@[irreducible]` and `ToolRouter` has no
`DecidableEq` (as recorded for RT01–RT03). The general statements cover the concrete cases of the
patch-02 `trr_*` tests, except: the `Debug` output checked by `trr_new_and_default_are_empty`
(`Debug` is not a target); in `trr_notifier_set_clear_and_clone`, the clone of a router and the
callback that a second `set_notifier` replaces (`Clone` is not a target, and the rule "Notifier
counter" forbids relating two notifiers), and that the callback `clear_notifier` drops (`second`,
patched `tool.rs` lines 1119–1124) is not called afterwards; and the panicking callbacks of
`trr_panicking_notifier_on_disable_leaves_tool_enabled` and
`trr_panicking_notifier_on_enable_leaves_tool_enabled` (O5: the model's `notify` never fails); and
in `trr_merge_unions_and_replaces`, that the two dropped notifiers are never called, that of
`other` (`other_count`, patched `tool.rs` lines 1251 and 1263) and that of `noisy` (lines
1265–1270), which cannot be stated: the model keeps no
callback, and the rule "Notifier counter" forbids relating two notifiers.

## Provenance

*Proofs.* Each statement is restated as the theorem named in its docstring ("Restated as …"),
proved by the spec theorem in `formal/proofs/Proofs/Handler/Server/Router/Tool.lean` and followed by
the assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`. The
restatements stay in the namespace of the function (`theorem _root_.Theorems.…`), so that the
statement text is unchanged; statement identity with the signed-off draft (decision TRRD16) was
checked mechanically (comments stripped, whitespace normalised). The definitions are in
`formal/specs/Defs/ToolRouter.lean`.
-/

/-!
Note (records of the cycle, 2026-12-14 to 2026-12-16; the paragraph "Behaviours recorded" above is
the signed-off draft's text, unchanged): the owner's classification TRRD10 made O1 and O5 bugs,
numbered H87 (O1) and H88 (O5) with the records (`formal/docs/FINDINGS.md`); on 2026-12-15 the owner
classified TRRSR-1 as a recorded behaviour and TRRSR-2 as part of H87 (decision TRRD17). On
2026-12-16 the paragraph "Premises" gained the condition on `attr.name` and the paragraph "Models
relied on" the clone of each `Tool`, and the paragraph "Known gap" was added (signed off on that
day, decision TRRD18).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` and `service.…` in the statements; theorems named in full
open Defs.ToolRouter

namespace rmcp.handler.server.router.tool

/-! ## TRR17: `ToolRoute::name` (upstream lines 211–213; patched 261–263) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRoute::name`** (TRR17)

The text of the route's name: the bytes of `&self.attr.name` (upstream line 212; patched
`&prim::tool_attr(self).name`, line 262, hunk A, with `prim::tool_attr` the field read
`&route.attr`, lines 182–184), dereferenced from `Cow<'static, str>` to `&str` (`Deref for Cow`).
Premise: an owned name fits a slice (`NameFits`, the bound of the model of `String::as_bytes`;
every Rust `String` meets it). Placement: top-level (no target calls it; `add_route` and `get` read
`attr` through `prim::tool_attr`). Restated as `Theorems.tool.ToolRoute.name`. -/
theorem _root_.Theorems.tool.ToolRoute.name {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : handler.server.router.tool.ToolRoute S) (h_fits : NameFits (routeName self)) :
    ToolRoute.name serviceMaybeSendInst self ⦃ (result : Str) =>
      result.val = nameBytes (routeName self) ⦄ :=
  rmcp.handler.server.router.tool.ToolRoute.name_spec serviceMaybeSendInst self h_fits

/--
info: 'Theorems.tool.ToolRoute.name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRoute.name

/-! ## TRR01: `ToolRouter::new` (upstream lines 389–391; patched 439–441) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::new`** (TRR01)

As TRR02 (`Self::default()`, upstream line 390, patched 440): no route, flag `false`, no disabled
name, no notifier; nothing about the `hash_builder`s. The statement names no intermediate function.
No premise; inherited exception (N), as TRR02 (TRRD11). Placement: top-level. Restated as
`Theorems.tool.ToolRouter.new`. -/
theorem _root_.Theorems.tool.ToolRouter.new
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S) :
    ToolRouter.new serviceMaybeSendInst ⦃ (result : ToolRouter S) =>
      result.map.entries = [] ∧ result.transparent_when_not_found = false ∧
      result.disabled.elements = [] ∧ result.notifier = none ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.new_spec serviceMaybeSendInst

/--
info: 'Theorems.tool.ToolRouter.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.new

/-! ## TRR05: `ToolRouter::remove_route` (upstream lines 456–458; patched 506–508) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::remove_route`** (TRR05)

The entry whose key has the text `name` removed, if any (`self.map.remove(name)`, upstream line 457;
the removed route is dropped): up to order the other entries. Everything else is unchanged: the
map's `hash_builder` and allocator, the flag, the disabled set (a disabled `name` stays disabled, as
the doc comment, lines 449–455, says) and the notifier, `calls` included (H85: no notifier call when
a visible tool is removed). The key is matched, not the route's `attr.name` (O1, a bug, low;
TRRD14). Agent-safety note: a client that listed the removed tool is not told (H85), so an agent can
keep offering a tool that no longer exists, until it lists the tools again.

Premises: the keys fit and are pairwise distinct (`KeysFit self`, `KeysDistinct self`; the model
removes only the first equal key). Inherited exception (P), not a premise: the removed route is
dropped (line 457), which runs the `Drop` of its handler closure (caller code) and may panic. Not
covered, as in the module docstring (TRRD15): the drop of the removed route's `Tool` (line 457),
recursive through its `serde_json` values, which may overflow the stack on a deeply nested value.
Placement: top-level. Restated as
`Theorems.tool.ToolRouter.remove_route`. -/
theorem _root_.Theorems.tool.ToolRouter.remove_route
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_keys : KeysDistinct self) :
    ToolRouter.remove_route serviceMaybeSendInst self «name» ⦃ (result : ToolRouter S) =>
      ∃ entries, entries.Perm (self.map.entries.filter fun e => nameBytes e.1 ≠ «name».val) ∧
        result = { self with map := { self.map with entries } } ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.remove_route_spec serviceMaybeSendInst self «name»
    h_keys_fit h_keys

/--
info: 'Theorems.tool.ToolRouter.remove_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.remove_route

/-! ## TRR06: `ToolRouter::has_route` (upstream lines 462–464; patched 512–514) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::has_route`** (TRR06)

`true` exactly when `name` is a key of the map and not a disabled name
(`self.map.contains_key(name) && !self.disabled.contains(name)`, upstream line 463; texts compared
by bytes). The key is checked, not the route's `attr.name` (O1, a bug, low): a route stored under
another key is reported by its key, and disabling its `attr.name` does not change the result.
Agent-safety note: the name a client sees in `tools/list` (the `attr.name`) and the name this check
and `call` use (the key) can differ (O1), so `true` here does not mean the listed tool of that name
is the one that runs.

Premises: the keys and the disabled names fit (`KeysFit self`, `DisabledFit self`). Placement:
top-level. Restated as `Theorems.tool.ToolRouter.has_route`. -/
theorem _root_.Theorems.tool.ToolRouter.has_route
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_disabled_fit : DisabledFit self) :
    ToolRouter.has_route serviceMaybeSendInst self «name» ⦃ (result : Bool) =>
      result = decide («name».val ∈ keyBytes self ∧ «name».val ∉ disabledBytes self) ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.has_route_spec serviceMaybeSendInst self «name»
    h_keys_fit h_disabled_fit

/--
info: 'Theorems.tool.ToolRouter.has_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.has_route

/-! ## TRR07: `ToolRouter::disable_route` (upstream lines 472–479; patched 522–529) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::disable_route`** (TRR07)

With `n` the caller's conversion of `name` (`name.into()`, upstream line 473): the result is `true`
exactly when no disabled name had the text of `n` (`self.disabled.insert(name)`, line 478), and the
disabled names are, up to order, `insertName self.disabled.elements n` (`n` added unless its text
was there; the name is recorded also when no route has it, as the doc comment, lines 466–471, says).
The notifier, if one is installed, is called once (`calls` plus one, `notifyOnce`) exactly when `n`
was visible by key, i.e. a key of the map and not disabled (`was_visible`, line 474, then
`notify_if_visible`, line 476, whose own key check, line 553, holds again); otherwise it is
unchanged. The map and the flag are unchanged.

Recorded: O3 (recorded behaviour): when the notifier is called, it is before the insert (lines
475–478); in the model this order is not visible (`calls` only shows that one call happened). A Rust
callback can panic (the SDK's own outside a Tokio runtime: O5, a bug, low) or not return (a caller's
callback that blocks); neither is modelled (TRRD14). O1 (a bug, low): the check is by key, while
`list_all` filters by `attr.name`: disabling the `attr.name` of a route stored under another key
hides it from `list_all`, with a notifier call only if that name is also a key; disabling a key that
is not disabled calls the notifier (if one is installed) even when no route has that `attr.name`,
and then `list_all` is unchanged. Agent-safety note: disabling fails open: when the SDK callback
panics (outside a Tokio runtime, O5) the panic comes before the insert and the tool stays enabled
and callable, and disabling by a name that is not the route's key leaves `call` running it (O1).

Premises: caller code (`h_into`: the caller's `into()` returns `n`), and the texts fit (`NameFits
n`, `KeysFit self`, `DisabledFit self`). Inherited exception (I), not a premise: a caller conversion
with side effects outside its argument (line 473; human decision TRRD13). Placement: top-level (it
calls the private TRR07a). Restated as `Theorems.tool.ToolRouter.disable_route`. -/
theorem _root_.Theorems.tool.ToolRouter.disable_route
    {S T1 : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (coreconvertIntoT1CowStaticStrStringInst : core.convert.Into T1 (alloc.borrow.Cow Str String))
    (self : ToolRouter S) («name» : T1) (n : alloc.borrow.Cow Str String)
    (h_into : coreconvertIntoT1CowStaticStrStringInst.into «name» = ok n)
    (h_name : NameFits n) (h_keys_fit : KeysFit self) (h_disabled_fit : DisabledFit self) :
    ToolRouter.disable_route serviceMaybeSendInst coreconvertIntoT1CowStaticStrStringInst self
      «name» ⦃ (result : Bool × ToolRouter S) =>
      result.1 = decide (nameBytes n ∉ disabledBytes self) ∧
      ∃ elements, elements.Perm (insertName self.disabled.elements n) ∧
        result.2 = { self with
          disabled := { self.disabled with elements },
          notifier :=
            if nameBytes n ∈ keyBytes self ∧ nameBytes n ∉ disabledBytes self then
              notifyOnce self.notifier
            else self.notifier } ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.disable_route_spec serviceMaybeSendInst
    coreconvertIntoT1CowStaticStrStringInst self «name» n h_into h_name h_keys_fit h_disabled_fit

/--
info: 'Theorems.tool.ToolRouter.disable_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.disable_route

/-! ## TRR08: `ToolRouter::enable_route` (upstream lines 483–489; patched 533–539) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::enable_route`** (TRR08)

The result is `true` exactly when a disabled name had the text `name` (`self.disabled.remove(name)`,
upstream line 484), and the disabled names are, up to order, those without that text. The notifier,
if one is installed, is called once (`notifyOnce`) exactly when a name was removed and `name` is a
key of the map (`notify_if_visible(name)`, line 486, with its key check, line 553); otherwise it is
unchanged (a disabled name that is not a key gives `true` and no call). The map and the flag are
unchanged.

Recorded: O3 (recorded behaviour): when the notifier is called, it is after the removal (lines
484–487); the order is not visible in the model (`calls` only shows that one call happened). O1 (a
bug, low): the check is by key, while `list_all` filters by `attr.name`: enabling the `attr.name` of
a route stored under another key lists it again, with a notifier call only if that name is also a
key; enabling a disabled key calls the notifier (if one is installed) even when no route has that
`attr.name`. A Rust callback can panic (the SDK's own outside a Tokio runtime: O5, a bug, low) or
not return (a caller's callback that blocks); neither is modelled (TRRD14); a panic here follows the
removal, so the tool is enabled. Agent-safety note: enabling can expose a tool without telling
clients: under O1, enabling the `attr.name` of a route stored under another key lists it again (line
585), with no notifier call unless that name is also a key (line 553); under O5 a panicking callback
leaves the name removed, so the route stored under the key `name` is accepted by `call` (line 565)
and is listed unless its `attr.name` is disabled (line 585, O1), although `enable_route` panicked
and the router sent no `list_changed`.

Premises: the texts fit (`KeysFit self`, `DisabledFit self`) and the disabled names are pairwise
distinct (`DisabledDistinct self`, the `HashSet` invariant; the model removes only the first equal
name). Placement: top-level (it calls the private TRR07a). Restated as
`Theorems.tool.ToolRouter.enable_route`. -/
theorem _root_.Theorems.tool.ToolRouter.enable_route
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_disabled_fit : DisabledFit self) (h_disabled : DisabledDistinct self) :
    ToolRouter.enable_route serviceMaybeSendInst self «name» ⦃ (result : Bool × ToolRouter S) =>
      result.1 = decide («name».val ∈ disabledBytes self) ∧
      ∃ elements,
        elements.Perm (self.disabled.elements.filter fun d => nameBytes d ≠ «name».val) ∧
        result.2 = { self with
          disabled := { self.disabled with elements },
          notifier :=
            if «name».val ∈ disabledBytes self ∧ «name».val ∈ keyBytes self then
              notifyOnce self.notifier
            else self.notifier } ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.enable_route_spec serviceMaybeSendInst self «name»
    h_keys_fit h_disabled_fit h_disabled

/--
info: 'Theorems.tool.ToolRouter.enable_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.enable_route

/-! ## TRR09: `ToolRouter::is_disabled` (upstream lines 494–496; patched 544–546) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::is_disabled`** (TRR09)

`true` exactly when `name` is a key of the map and a disabled name
(`self.map.contains_key(name) && self.disabled.contains(name)`, upstream line 495): `false` for a
name disabled without a route, as the doc comment (lines 491–493) says. The key is checked, not the
route's `attr.name` (O1, a bug, low). Agent-safety note: this checks the key while `list_all`
filters by `attr.name` (O1), so `false` here does not mean the tool is listed, nor `true` that it
is hidden from the list.

Premises: the keys and the disabled names fit (`KeysFit self`, `DisabledFit self`). Placement:
top-level. Restated as `Theorems.tool.ToolRouter.is_disabled`. -/
theorem _root_.Theorems.tool.ToolRouter.is_disabled
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_disabled_fit : DisabledFit self) :
    ToolRouter.is_disabled serviceMaybeSendInst self «name» ⦃ (result : Bool) =>
      result = decide («name».val ∈ keyBytes self ∧ «name».val ∈ disabledBytes self) ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.is_disabled_spec serviceMaybeSendInst self «name»
    h_keys_fit h_disabled_fit

/--
info: 'Theorems.tool.ToolRouter.is_disabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.is_disabled

/-! ## TRR10: `ToolRouter::with_disabled` (upstream lines 503–506; patched 553–556) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::with_disabled`** (TRR10)

With `n` the caller's conversion of `name` (`name.into()`, upstream line 504): the router with the
disabled names, up to order, `insertName self.disabled.elements n` (`self.disabled.insert(..)`, line
504, result discarded); everything else unchanged, the notifier included (O4, a recorded behaviour:
no notifier call, also when `n` hides a visible tool of a router that has a notifier;
`disable_route` would call it when `n` is a visible key (lines 474–476), not when `n` is only the
`attr.name` of a route stored under another key (O1)). Agent-safety note: hiding a visible tool this
way does not notify (O4), so a client that has listed the tools can keep a stale list until it
lists the tools again, as for H85.

Premises: caller code (`h_into`), and the texts fit (`NameFits n`, `DisabledFit self`). Inherited
exception (I), not a premise: a caller conversion with side effects outside its argument (line
504; human decision TRRD13).
Placement: top-level. Restated as `Theorems.tool.ToolRouter.with_disabled`. -/
theorem _root_.Theorems.tool.ToolRouter.with_disabled
    {S T1 : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (coreconvertIntoT1CowStaticStrStringInst : core.convert.Into T1 (alloc.borrow.Cow Str String))
    (self : ToolRouter S) («name» : T1) (n : alloc.borrow.Cow Str String)
    (h_into : coreconvertIntoT1CowStaticStrStringInst.into «name» = ok n)
    (h_name : NameFits n) (h_disabled_fit : DisabledFit self) :
    ToolRouter.with_disabled serviceMaybeSendInst coreconvertIntoT1CowStaticStrStringInst self
      «name» ⦃ (result : ToolRouter S) =>
      ∃ elements, elements.Perm (insertName self.disabled.elements n) ∧
        result = { self with disabled := { self.disabled with elements } } ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.with_disabled_spec serviceMaybeSendInst
    coreconvertIntoT1CowStaticStrStringInst self «name» n h_into h_name h_disabled_fit

/--
info: 'Theorems.tool.ToolRouter.with_disabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.with_disabled

/-! ## TRR11: `ToolRouter::set_notifier` (upstream lines 509–511; patched 559–561) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::set_notifier`** (TRR11)

The router with some notifier installed that has had no call (`calls = 0`; `Some(Arc::new(f))`,
upstream line 510; patched `Some(prim::notifier(f))`, line 560, hunk N1); everything else unchanged.
`f` is not called. The previous notifier, if any, is replaced (and dropped). By the rule "Notifier
counter", this is all that is said about the new notifier: nothing relates it to another notifier or
to `f`. No premise; inherited exception (P), not a premise: dropping the previous callback (line
510) runs its `Drop` (caller code), which may panic. Agent-safety note: on a `Router`'s
`tool_router`, `set_notifier` with another callback drops the deferred peer notifier of
`Router::new` (`router.rs` lines 32–34; if `tool_router` still holds it); later tool-list changes
are then announced by the router only if the new callback announces them (`bind_peer_notifier`'s
callback spawns a task sending `notifications/tools/list_changed` when called inside a Tokio
runtime, lines 519–529, and panics outside one, O5; only `disable_route` and `enable_route` call a
notifier, H85; TRRSR-1). Placement: top-level. Restated as `Theorems.tool.ToolRouter.set_notifier`.
-/
theorem _root_.Theorems.tool.ToolRouter.set_notifier
    {S T1 : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (coreopsfunctionFnT1TupleTupleInst : core.ops.function.Fn T1 Unit Unit)
    (self : ToolRouter S) (f : T1) :
    ToolRouter.set_notifier serviceMaybeSendInst coreopsfunctionFnT1TupleTupleInst self f
      ⦃ (result : ToolRouter S) =>
      ∃ n : handler.server.router.tool.prim.Notifier,
        n.calls = 0 ∧ result = { self with notifier := some n } ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.set_notifier_spec serviceMaybeSendInst
    coreopsfunctionFnT1TupleTupleInst self f

/--
info: 'Theorems.tool.ToolRouter.set_notifier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.set_notifier

/-! ## TRR12: `ToolRouter::clear_notifier` (upstream lines 513–515; patched 563–565) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::clear_notifier`** (TRR12)

The router with no notifier (`self.notifier = None`, upstream line 514); everything else unchanged.
No premise; inherited exception (P), not a premise: dropping the previous callback (line 514) runs
its `Drop` (caller code), which may panic. Agent-safety note: on a `Router`'s `tool_router`,
`clear_notifier` drops the deferred peer notifier of `Router::new` (`router.rs` lines 32–34; if
`tool_router` still holds it), so the router announces no later tool-list change until a notifier is
installed again (as TRRSR-1).
Placement: top-level. Restated as `Theorems.tool.ToolRouter.clear_notifier`. -/
theorem _root_.Theorems.tool.ToolRouter.clear_notifier
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) :
    ToolRouter.clear_notifier serviceMaybeSendInst self ⦃ (result : ToolRouter S) =>
      result = { self with notifier := none } ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.clear_notifier_spec serviceMaybeSendInst self

/--
info: 'Theorems.tool.ToolRouter.clear_notifier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.clear_notifier

/-! ## TRR13: `ToolRouter::list_all` (upstream lines 581–590; patched 631–635) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::list_all`** (TRR13)

The tools of `visibleTools self` (upstream lines 582–587; patched `prim::visible_tools`, line 632,
hunk L): the `attr` of each route whose `attr.name` is not a disabled name, each once per route,
sorted by name (`tools.sort_by(|a, b| a.name.cmp(&b.name))`, line 588, patched 633): a permutation
of them in which no tool's name text is greater than that of a later tool (Rust's `Ord for str`, the
lexicographic order of the bytes: upper case before lower case, `""` first). In Lean, `a ≤ b` on
`List U8` is Mathlib's lexicographic order (`List.LE'`, by definition `a = b ∨ List.Lex (· < ·) a
b`, so `a ≤ b ↔ ¬ b < a` by `not_lt`), with `<` the strict lexicographic order `List.Lex (· < ·)`
on bytes by value; `a ≤ b` holds exactly when `ExtModel.bytesCmp b a ≠ .lt`, the model of `Ord for
str` (line 588). The comparator is a total
preorder in the model (module docstring), so the TRRD4 exception does not apply. The order of tools
with equal names is not stated (rule "`HashSet` order"). The names are listed as stored: not
validated (H70).

Recorded: O1 (a bug, low): the filter is by `attr.name`, not by the key (`has_route`, `get` use the
key), and routes of equal `attr.name` (stored under different keys through the public field `map`)
are all listed (unless that name is disabled), so a name can appear more than once (TRRSR-2, under
O1: in an unspecified relative order). Agent-safety note: a listed name is not necessarily the key
that `call` looks up, so an agent calling an advertised name can run another route's handler, and a
name listed twice is listed in an order that can change between runs (O1). Each listed tool is a
clone of the route's `attr` (line 586); the clone is equal to it (derived `Clone`), and a stack
overflow while cloning a deeply nested `_meta` is not modelled (TRUSTED_BASE, "`ToolRouter`
registration and visibility", item (6)).

Premises: the visible tools have at most `usize::MAX` elements (the size convention of the models
of `visible_tools` and `sort_by`; every Rust `Vec` meets it) and their names fit (`NameFits`, the
comparator derefs them). Placement: top-level. Restated as `Theorems.tool.ToolRouter.list_all`. -/
theorem _root_.Theorems.tool.ToolRouter.list_all
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) (h_len : (visibleTools self).length ≤ Usize.max)
    (h_names_fit : ∀ t ∈ visibleTools self, NameFits t.name) :
    ToolRouter.list_all serviceMaybeSendInst self ⦃ (result : alloc.vec.Vec model.tool.Tool) =>
      result.val.Perm (visibleTools self) ∧
      result.val.Pairwise (fun a b => nameBytes a.name ≤ nameBytes b.name) ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.list_all_spec serviceMaybeSendInst self h_len
    h_names_fit

/--
info: 'Theorems.tool.ToolRouter.list_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.list_all

/-! ## TRR14: `ToolRouter::get` (upstream lines 596–601; patched 641–649) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::get`** (TRR14)

`None` if `name` is a disabled name (`self.disabled.contains(name)`, upstream lines 597–599);
otherwise the `attr` of the route stored under the key with the text `name` (`self.map.get(name)
.map(|r| &r.attr)`, line 600; patched a `match` with `prim::tool_attr`, lines 645–648, hunk A),
`None` if there is none. The key is checked, not the route's `attr.name` (O1): the result is the
`attr` of that route, whose name may differ from `name`, and a disabled `attr.name` does not hide
it (O1, a bug, low). The disabled set is checked first and for the queried text, also when no route
has it. Agent-safety note: the `Tool` returned for a name can carry another name (O1), so a host
must not take it as the description of the tool listed under `name`.

Premises: the texts fit (`KeysFit self`, `DisabledFit self`) and the keys are pairwise distinct
(`KeysDistinct self`, the `HashMap` invariant). The model does not need `KeysDistinct` (its `get`
returns the value of the first equal key); it is kept so that the statement does not depend on the
model's entry order (human decision TRRD11). Placement: top-level. Restated as
`Theorems.tool.ToolRouter.get`. -/
theorem _root_.Theorems.tool.ToolRouter.get {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_disabled_fit : DisabledFit self) (h_keys : KeysDistinct self) :
    ToolRouter.get serviceMaybeSendInst self «name» ⦃ (result : Option model.tool.Tool) =>
      result =
        if «name».val ∈ disabledBytes self then none
        else (self.map.entries.find? fun e => nameBytes e.1 = «name».val).map
          fun e => ExtModel.toolAttr e.2 ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.get_spec serviceMaybeSendInst self «name» h_keys_fit
    h_disabled_fit h_keys

/--
info: 'Theorems.tool.ToolRouter.get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.get

/-! ## TRR15: `Add for ToolRouter` (upstream lines 604–614, `fn add` 610–613; patched 652–662,
`fn add` 658–661) -/

/-- **Spec theorem for `<ToolRouter<S> as Add>::add`** (TRR15)

As TRR04 (`self.merge(other); self`, upstream lines 611–612, patched 659–660): up to order the
entries `mergeEntries self.map.entries other.map.entries` and the disabled names `unionNames
self.disabled.elements other.disabled.elements`; everything else is self's (the left operand's),
the flag and the notifier with its `calls` included. The statement names no intermediate function.

Recorded: H70 and O1 (a bug, low; re-keying and silent replacement, as TRR04), O2 (a recorded
behaviour: the right operand's notifier and flag are dropped), H85 (no notifier call), TRRSR-1 (a
consequence of O2, cross-reference H85: `router.tool_router + other`, like `router.tool_router +=
other`, keeps the deferred notifier that `Router::new` installs, `router.rs` lines 32–34, if
`tool_router` still holds it, while `other + router.tool_router` drops it). Agent-safety note: the
right operand's tools silently shadow the left operand's of the same names (H70, O1), and no client
is told (H85).

Premises as TRR04 (including the order exclusion `RouteNamesDistinct other`; for the case it
excludes see `add_spec_unordered`). Inherited exceptions (P), (N), as TRR04, and the `tracing`
boundary, not covered, as TRR03 (TRRD13); the drop of the replaced routes' `Tool`s, not covered, as
TRR04 (TRRD15). Placement: top-level. Restated as
`Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add`. -/
theorem _root_.Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : ToolRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other)
    (h_disabled : DisabledDistinct other) :
    ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add serviceMaybeSendInst self other
      ⦃ (result : ToolRouter S) =>
      ∃ entries elements, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        elements.Perm (unionNames self.disabled.elements other.disabled.elements) ∧
        result = { self with map := { self.map with entries },
                             disabled := { self.disabled with elements } } ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_spec
    serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit h_names h_disabled

/--
info: 'Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add

/-- **Order-free companion of TRR15 for `<ToolRouter<S> as Add>::add`** (TRR15)

As the TRR04 companion `merge_spec_unordered` (`self.merge(other); self`, upstream lines 611–612,
patched 659–660), without the premise `RouteNamesDistinct other`: `IsMergeOf self other result`,
what does not depend on the order of the right operand's routes (two of them may carry one name, O1;
which one survives is not stated). Recorded and agent-safety note as TRR15. Premises as TRR04
without `RouteNamesDistinct other`; inherited exceptions (P), (N), as TRR04, and the `tracing`
boundary, not covered, as TRR03 (TRRD13); the drop of the replaced routes' `Tool`s, not covered, as
TRR04 (TRRD15). Placement: top-level (the companion exists by human decision TRRD11 (2)). Restated
as `Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_unordered`. -/
theorem _root_.Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_unordered
    {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : ToolRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_disabled : DisabledDistinct other) :
    ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add serviceMaybeSendInst self other
      ⦃ (result : ToolRouter S) =>
      IsMergeOf self other result ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_spec_unordered
    serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit h_disabled

/--
info: 'Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_unordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_unordered

/-! ## TRR16: `AddAssign for ToolRouter` (upstream lines 616–623, `fn add_assign` 620–622; patched
664–671, `fn add_assign` 668–670) -/

/-- **Spec theorem for `<ToolRouter<S> as AddAssign>::add_assign`** (TRR16)

As TRR04 (`self.merge(other)`, upstream line 621, patched 669; the `&mut self` is threaded as the
result): the same post-state as TRR15. Recorded: H70, O1, O2, H85 and TRRSR-1 as TRR15
(`router.tool_router += other` keeps the deferred notifier of `Router::new`, if `tool_router` still
holds it). Agent-safety note as
TRR15. Premises as TRR04 (for the case `RouteNamesDistinct other` excludes see
`add_assign_spec_unordered`); inherited exceptions (P), (N), as TRR04, and the `tracing` boundary,
not covered, as TRR03 (TRRD13); the drop of the replaced routes' `Tool`s, not covered, as TRR04
(TRRD15). Placement: top-level. Restated as
`Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign`. -/
theorem _root_.Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : ToolRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other)
    (h_disabled : DisabledDistinct other) :
    ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign serviceMaybeSendInst self other
      ⦃ (result : ToolRouter S) =>
      ∃ entries elements, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        elements.Perm (unionNames self.disabled.elements other.disabled.elements) ∧
        result = { self with map := { self.map with entries },
                             disabled := { self.disabled with elements } } ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_spec
    serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit h_names h_disabled

/--
info: 'Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign

/-- **Order-free companion of TRR16 for `<ToolRouter<S> as AddAssign>::add_assign`** (TRR16)

As the TRR04 companion `merge_spec_unordered` (`self.merge(other)`, upstream line 621, patched 669),
without the premise `RouteNamesDistinct other`: `IsMergeOf self other result`. Recorded and
agent-safety note as TRR16. Premises as TRR04 without `RouteNamesDistinct other`; inherited
exceptions (P), (N), as TRR04, and the `tracing` boundary, not covered, as TRR03 (TRRD13); the drop
of the replaced routes' `Tool`s, not covered, as TRR04 (TRRD15). Placement: top-level (the companion
exists by human decision TRRD11 (2)). Restated as
`Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_unordered`. -/
theorem _root_.Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_unordered
    {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : ToolRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_disabled : DisabledDistinct other) :
    ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign serviceMaybeSendInst self other
      ⦃ (result : ToolRouter S) =>
      IsMergeOf self other result ⦄ :=
  rmcp.handler.server.router.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_spec_unordered
    serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit h_disabled

/--
info: 'Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_unordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_unordered

end rmcp.handler.server.router.tool
