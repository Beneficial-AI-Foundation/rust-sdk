/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Handler.Server.Router.Prompt

@[expose] public section

/-!
# Public API of `crates/rmcp/src/handler/server/router/prompt.rs` (PRR01, PRR02, PRR05–PRR12)

The 12 top-level statements of `PromptRoute::name`, the identity `IntoPromptRoute` of `PromptRoute`
and the registration API of `PromptRouter<S>` in `crates/rmcp/src/handler/server/router/prompt.rs`,
signed off by the spec owner (Hoang Le Truong) on 2026-12-16 with their theorem docstrings (decision
PRRD8; the draft `formal/specs/Drafts/PromptRouter.lean` at `2cb8d8d`, sha256
`826afe07a43a0221b608c4dc5c653b4390e5758e9ee00978760df6f2e4eccad5`, removed at incorporation), which
are reproduced unchanged; drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`), revised in
round 2 and after the follow-up review (findings S1-1 to S1-9, S2-1 to S2-6, PRS3-1 to PRS3-5). The
table lists all 15 statements of the cycle; the 3 internal ones (PRR03, PRR04 and its order-free
companion) are restated in `formal/proofs/Proofs/Internal/Handler/Server/Router/Prompt.lean`.

| ID | Function | Linkage | Statement | Guarantee | Premises |
|---|---|---|---|---|---|
| PRR10 | `PromptRoute::name` | `patch-26` | `PromptRoute.name_spec` | the UTF-8 bytes of the route's `attr.name` | name fits |
| PRR12 | `into_prompt_route` of `PromptRoute` (identity) | `ORIGINAL` | `PromptRoute.Insts.RmcpHandlerServerRouterPromptIntoPromptRouteSTuple.into_prompt_route_spec` | the route itself | none |
| PRR02 | `Default::default` | `ORIGINAL` | `PromptRouter.Insts.CoreDefaultDefault.default_spec` | no route | none; exception (N) |
| PRR01 | `new` | `ORIGINAL` | `PromptRouter.new_spec` | no route | none; exception (N) |
| PRR11 | `with_route` | `patch-26` | `PromptRouter.with_route_spec` | as PRR03 for the route the caller's conversion returns | caller code (`h_into`); keys fit and distinct, name fits; exceptions (I), (P) |
| PRR03 | `add_route` (intermediate) | `patch-26` | `PromptRouter.add_route_spec` | the route under its `attr.name`, silently replacing the route of an equal key, whose key is kept (O1); entries up to order | keys fit and distinct, name fits; exception (P) |
| PRR04 | `merge` (intermediate) | `patch-26` | `PromptRouter.merge_spec` | `mergeEntries` up to order: other's routes re-keyed by `attr.name` (O2), replacing the routes under self's keys of those texts (O1, O11) | self's keys fit and distinct, other's route names fit and distinct; exception (P) |
| PRR04 | `merge` (order-free companion) | `patch-26` | `PromptRouter.merge_spec_unordered` | `IsMergeOf self other result`: the key set, distinct keys, where each entry comes from and its key | as PRR04 without "other's route names distinct"; exception (P) |
| PRR05 | `remove_route` | `ORIGINAL` | `PromptRouter.remove_route_spec` | the entries without the key `name`, up to order (O2: by key; O5: nothing reported) | keys fit and distinct; exception (P) |
| PRR06 | `has_route` | `ORIGINAL` | `PromptRouter.has_route_spec` | `name` is a key (O2: by key) | keys fit |
| PRR07 | `list_all` | `patch-26` | `PromptRouter.list_all_spec` | a permutation of `allPrompts` (the `attr` of every entry), sorted by name bytes | at most `usize::MAX` entries |
| PRR08 | `Add::add` | `patch-26` | `PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add_spec` | as PRR04 | as PRR04; exception (P) |
| PRR08 | `Add::add` (order-free companion) | `patch-26` | `PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add_spec_unordered` | `IsMergeOf self other result` | as the PRR04 companion; exception (P) |
| PRR09 | `AddAssign::add_assign` | `patch-26` | `PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_spec` | as PRR04 | as PRR04; exception (P) |
| PRR09 | `AddAssign::add_assign` (order-free companion) | `patch-26` | `PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_spec_unordered` | `IsMergeOf self other result` | as the PRR04 companion; exception (P) |

**Targets** (human decision PRRD1; translation patch 26 signed off, PRRD4): the registration API of
`PromptRouter<S>`, `PromptRoute::name` and the identity `IntoPromptRoute` of `PromptRoute` in
`crates/rmcp/src/handler/server/router/prompt.rs`. Linkage: PRR01, PRR02, PRR05, PRR06, PRR12
`ORIGINAL` (translated from the unmodified source with `PromptRoute` opaque, a Charon setting); the
others `patch-26`: their statements are about the copy with translation patch 26, not about the
unmodified source. Not covered (PRRD1): `PromptRoute::new` and `new_dyn` (upstream lines 36–47,
49–62 of that file), the `IntoPromptRoute` impls of `(P, H)` (73–83) and of the `#[prompt]` adapter
(98–106), `IntoIterator::into_iter` (131–138), `Clone` of `PromptRouter` (123–129) and of
`PromptRoute` (26–33), the async `get_prompt` (176–189), and `Debug` (16–24, 108).

**Line citations.** A bare line number is a line of `handler/server/router/prompt.rs` at upstream
`7caec76`, also in the docstrings below; lines of `std` and `alloc` are those of the pinned
`nightly-2026-11-25`; `router.rs` is `handler/server/router.rs`, `tool.rs` is
`handler/server/router/tool.rs`. "Patched" lines are those of the copy with translation patches
01–26, which are the `Source:` lines of `Rmcp/Funs.lean` (patch 02's hunk of this file lies after
them). The struct `PromptRoute` is at 9–14 (`attr` 13), patched 27–32; `PromptRouter` at 108–113
(its one field `map`, public, 112), patched 126–131; the module `prim` of patch 26 at patched 12–25
(`prompt_attr` 14–16, hunk A; `all_prompts` 20–24, hunk L). Per statement (upstream, then patched;
for the trait impls the impl block, then the `fn` lines): PRR10 64–66, patched 82–84; PRR12 impl
85–92, patched 103–110, `fn` 89–91, patched 107–109; PRR02 impl 115–121, patched 133–139, `fn`
116–120, patched 134–138; PRR01 144–148, patched 162–166; PRR11 150–156, patched 168–174; PRR03
158–160, patched 176–179; PRR04 162–166, patched 181–185; PRR05 168–170, patched 187–189; PRR06
172–174, patched 191–193; PRR07 191–195, patched 210–214; PRR08 impl 198–208, patched 217–227, `fn`
204–207, patched 223–226; PRR09 impl 210–217, patched 229–236, `fn` 214–216, patched 233–235.

**Translated configuration** (the statements hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), with `overflow-checks=true` and `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`);
the copy with translation patches 01–26.

**Models relied on** (`formal/trusted/Rmcp/{TypesExternal,FunsExternal}.lean`; human decisions
PRRD2, PRRD5; evidence `formal/trusted/evidence/README.md`, "`PromptRouter` externals"): the
abstract `PromptRoute` with the opaque projection `ExtModel.promptAttr`, used here only unopened (in
`routeName` and `allPrompts`); a fact about the `attr` of a specific route enters only as a premise
on that route (review rule, decision PRRD11); `prim::prompt_attr`, `prim::all_prompts` (exact up to
the order of the entries and the clone of each `Prompt`) and `From<String> for Cow<str>`; and, from
earlier cycles, `HashMap::{new, insert, remove, contains_key, into_values}` with `IntoValues::next`
over association lists (hashing not modelled; exact up to the order of the entries), `Deref`,
`Borrow`, `Eq` and `Hash` of `Cow`, `Eq`, `Hash` and `ToOwned` of `str`, `Clone`, `Deref`, `Borrow`
and `Ord` of `String`, the `BuildHasher` of `RandomState` (the `Hash` and `BuildHasher` instances
and `str::to_owned` are only passed along, never called), and `slice::sort_by` as a stable insertion
sort (TRRD4). The statements of the five `ORIGINAL` targets name none of `ExtModel.promptAttr`,
`prim::prompt_attr`, `prim::all_prompts`.

**Rule "`HashSet` order"** (`docs/TRUSTED_BASE.md`, extended to `HashMap` entries, decision of
2026-12-09). Every changed entry list is stated up to `List.Perm`, never as a list. `list_all` is
stated as a permutation of `allPrompts` sorted by name bytes; the relative order of prompts with
equal names (possible only through the public field `map`, O3) is **not stated**. The `hash_builder`
of a result is stated only as that of the argument map; PRR01, PRR02 state nothing about it (rule of
`ExtModel.randomState`). `merge`, `Add` and `AddAssign` add the other router's routes in the order
of `into_values` (163), which matters only when two of them carry equal `attr.name`s (O3): the three
exact statements exclude that case by the premise `RouteNamesDistinct other`, and the three
order-free companions (as decided for `ToolRouter`, TRRD11 (2)) state, through the one definition
`IsMergeOf`, only what does not depend on that order: the entries up to their order, except which of
several other routes of one name is kept. For an entry with a route of `other` they fix the stored
key whole, while the `ToolRouter` companions fix only its text (TRRD12 (2)); an entry kept from self
is fixed whole in both. The owner signed this difference off (PRRD8).

**The comparator of `list_all`** (`|a, b| a.name.cmp(&b.name)`, 193, patched 212) is `Ord for
String`, the byte order of the names: total, without state, and in the model it never fails, so the
stated exceptions of the `sort_by` model (TRRD4) do not apply, and PRR07 needs no premise on the
names.

**Premises.** Each is a Lean-only bound or a Rust invariant that every Rust value meets, except two.
`KeysFit`, `RouteNamesFit` and `UsizeFits (routeName …)`: a name has at most `usize::MAX` bytes (the
bound of the model of `String::as_bytes`, reached through `Deref`/`Borrow` when names are compared
or returned); `KeysDistinct self`: the `HashMap` invariant, which the association list does not
carry (the models of `insert` and `remove` touch only the first equal key); PRR07's bound on the
number of entries: no Rust `Vec` is longer. The two exceptions: `RouteNamesDistinct other` (PRR04,
PRR08, PRR09, not their companions), which is not a Rust invariant (the order exclusion above; a map
filled only through `add_route` meets it, as each route is then keyed by its name, as long as no
`attr.name` is changed afterwards through `map`); and `h_into` of PRR11, which describes caller
code: the caller's `into_prompt_route` returns `item`. Witness of all premises together: routers
whose keys are the owned names of their routes, at most one route per name; for PRR11 also the
identity conversion (PRR12).

**Exceptions, not premises** (inputs where Rust can fail although the statement promises a result;
keys of `formal/specs/README.md`). **(N)** PRR01, PRR02: `HashMap::new` (146, 118) takes
`RandomState::new`, which panics if the operating system's random source fails; the model never
fails (TRUSTED_BASE, "Random source of `RandomState::new`"; decision PRRD9). No other PRR target
builds a map or a set; in particular, unlike `ToolRouter`'s (tool.rs 438), `add_route` validates no
name, so (N) does not reach PRR03, PRR04, PRR08, PRR09, PRR11. **(I)** PRR11: a caller conversion
`into_prompt_route` (154) with side effects outside its argument, or whose result depends on
anything else, which the premise `h_into` does not describe (TRUSTED_BASE, "Caller code"; decision
PRRD9). **(P)** PRR03, PRR04, PRR05, PRR08, PRR09, PRR11 and the companions: a replaced or removed
route is dropped (159, 169), which runs the destructors of its handler closure (caller code) when
the last `Arc` of it goes; a `Drop` impl that panics is not covered (TRUSTED_BASE, "Caller `Drop`").
Next to these, **not covered** (TRUSTED_BASE, "`PromptRouter` registration", item (3)): for the same
statements as (P), a stack overflow while dropping the replaced or removed route's `Prompt`,
recursive through the `serde_json` values of its `_meta` (decision PRRD9); for PRR07, a stack
overflow while cloning a deeply nested `_meta` (192); and, for every target that allocates (PRR03,
PRR04, PRR07–PRR09, PRR11), allocation failure and capacity overflow (memory convention).

**Known gap: the kept key** (decision PRRD10). `keyFor`, `insertRoute`, `mergeEntries` and
`IsMergeOf` rest on `HashMap::insert` keeping the stored key of an equal one. No patch-02 test pins
it: a mutant of `add_route` that replaces the stored key passes the 19 `prr_*` tests. The evidence
is the std documentation (`std/src/collections/hash/map.rs` lines 1308–1311) and the reviewers' runs
of the Rust code.

**Behaviours recorded** (observations O1–O11 of the translation stage,
`formal/trusted/evidence/README.md`, "Observations for the owner (patch 26)"; public, PRRD7;
classified by the spec owner, PRRD12: O2 and O3 are bug H89, O1 and O11 bug H90, both low, the
others recorded behaviours): O1 silent replacement and no name validation (PRR03, PRR04, PRR08,
PRR09, PRR11); O2 key against `attr.name`: lookup and removal by key (PRR05, PRR06), so a listed
name can miss its route, or hit another route stored under that name; listing by `attr.name`
(PRR07), re-keying of the other router's routes (PRR04, PRR08, PRR09); O3 a name listed twice, in an
order that is not stated (PRR07), and the survivor among the other router's routes of one name not
stated (the companions); O4 byte order (PRR07); O5 exact byte match, and removal of a name that is
no key leaves the router as it was (PRR05, PRR06); O6 no change notification (there is no notifier
field, 108–113, so nothing about it can be stated); O11 the right operand's route wins (PRR04,
PRR08, PRR09). O7–O10 concern code that is not a target.

**Placement** (rule of `formal/CONTRIBUTING.md`, "Spec files": a public function that another
verified function calls is intermediate). Top-level (this file; restated as
`Theorems.prompt.<Type>.<function>`, in the namespace shared with `model/prompt.rs` and
`handler/server/prompt.rs`): PRR10 `Theorems.prompt.PromptRoute.name`, PRR12
`Theorems.prompt.PromptRoute.Insts.….into_prompt_route`, PRR02
`Theorems.prompt.PromptRouter.Insts.CoreDefaultDefault.default`, PRR01
`Theorems.prompt.PromptRouter.new`, PRR11 `…with_route`, PRR05 `…remove_route`, PRR06 `…has_route`,
PRR07 `…list_all`, PRR08
`Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add` and
`…add_unordered`, PRR09
`Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign` and
`…add_assign_unordered`. Internal
(`formal/proofs/Proofs/Internal/Handler/Server/Router/Prompt.lean`): PRR03 `…add_route` (called by
`merge`, 164, and `with_route`, 154) and PRR04 `…merge` and `…merge_unordered` (called by
`Add::add`, 205, and `AddAssign::add_assign`, 215). PRR02 is top-level here, not intermediate as
TRR02: `PromptRouter::new` builds the map itself (144–148) and does not call `Default::default`.
PRR12 is top-level: `with_route` calls the trait method of its type parameter `R` (154), not this
impl. `get_prompt` calls `list_all` (184) and `Router` calls `new`, `add_route`, `has_route` and
`list_all` (`router.rs` 37; 62 and 68; 127; 143), but none of these callers is a target.
Definitions: `Defs.PromptRouter` (`formal/specs/Defs/PromptRouter.lean`), all of them: also
`insertRoute`, which the top-level PRR11 uses (for `ToolRouter` only the internal TRR03 does).

A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and that
its result satisfies `P`. No target returns a Rust `Result`. The statements are in Rust source
order, each companion after its statement.

**No concrete vectors**, for the reasons recorded for `ToolRouter`
(`formal/specs/Specs/Handler/Server/Router/Tool.lean`): no closed route has a known name, and a map
built by `new` holds the opaque `ExtModel.randomState`. Of the patch-02 tests `prr_*`, the
statements do not cover: the `Debug` text of `prr_new_and_default_are_empty`; the function argument
(`|| prr_route("a", "first")`) of `prr_with_route` as such (the adapter impl, 98–106, is not a
target: PRR11 covers it only under `h_into`); the `route.clone()` of `prr_with_route` and
`prr_with_route_keeps_the_whole_attr` (`Clone` of `PromptRoute`, 26–33, is not a target); and the
order of prompts of equal names (`prr_list_all_is_stable_for_equal_names`), by the order rule.

## Provenance

*Proofs.* Each statement is restated as the theorem named in its docstring ("Restated as …"), proved
by the spec theorem in `formal/proofs/Proofs/Handler/Server/Router/Prompt.lean` and followed by the
assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`. The restatements
stay in the namespace of the function (`theorem _root_.Theorems.…`), so that the statement text is
unchanged; statement identity with the signed-off draft (decision PRRD8) was checked mechanically
(whitespace normalised; the docstrings byte for byte). The definitions are in
`formal/specs/Defs/PromptRouter.lean`. This introduction is not part of the signed-off text; on
2026-12-16, after the sign-off, its paragraph "Models relied on" gained the clone of each `Prompt`.
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` and `service.…` in the statements; theorems named in full
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)
open Defs.ToolRouter (nameBytes)
open Defs.PromptRouter

namespace rmcp.handler.server.router.prompt

/-! ## PRR10: `PromptRoute::name` (lines 64–66; patched 82–84) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRoute::name`** (PRR10)

The text of the route's name: the UTF-8 bytes of `&self.attr.name` (line 65; patched
`&prim::prompt_attr(self).name`, line 83, hunk A, with `prim::prompt_attr` the field read
`&route.attr`, lines 14–16), dereferenced from `String` to `&str`. It is the `attr.name`, not the
`title`, and not necessarily the key under which a router stores the route (O2).

Premise: the name fits a slice (`UsizeFits`, the bound of the model of `String::as_bytes`; every
Rust `String` has at most `isize::MAX` bytes). Linkage `patch-26`: a statement about the copy with
translation patch 26. Placement: top-level (no target calls it; `add_route` reads `attr` itself).
Restated as `Theorems.prompt.PromptRoute.name`. -/
theorem _root_.Theorems.prompt.PromptRoute.name
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : handler.server.router.prompt.PromptRoute S) (h_fits : UsizeFits (routeName self)) :
    PromptRoute.name serviceMaybeSendInst self ⦃ (result : Str) =>
      result.val = utf8Bytes (routeName self) ⦄ :=
  rmcp.handler.server.router.prompt.PromptRoute.name_spec serviceMaybeSendInst self h_fits

/--
info: 'Theorems.prompt.PromptRoute.name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRoute.name

/-! ## PRR12: the identity `IntoPromptRoute` of `PromptRoute` (lines 85–92, `fn` 89–91; patched
103–110, `fn` 107–109) -/

/-- **Spec theorem for `<PromptRoute<S> as IntoPromptRoute<S, ()>>::into_prompt_route`** (PRR12)

The route itself, unchanged: `self` (line 90), the handler `get` and the whole `attr` included. So a
`PromptRoute` handed to `with_route` is registered as it is (it meets the premise `h_into` of PRR11
with `item` the route). No premise: the function moves its argument and cannot fail. Linkage
`ORIGINAL`. Placement: top-level (`with_route` calls the method of its type parameter `R`, line 154,
not this impl). Restated under the full name of the function in the namespace
`Theorems.prompt` (`Theorems.prompt.PromptRoute.Insts.….into_prompt_route`). -/
theorem _root_.Theorems.prompt.PromptRoute.Insts.RmcpHandlerServerRouterPromptIntoPromptRouteSTuple.into_prompt_route
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : handler.server.router.prompt.PromptRoute S) :
    PromptRoute.Insts.RmcpHandlerServerRouterPromptIntoPromptRouteSTuple.into_prompt_route
      serviceMaybeSendInst self ⦃ (result : handler.server.router.prompt.PromptRoute S) =>
      result = self ⦄ :=
  rmcp.handler.server.router.prompt.PromptRoute.Insts.RmcpHandlerServerRouterPromptIntoPromptRouteSTuple.into_prompt_route_spec
    serviceMaybeSendInst self

/--
info: 'Theorems.prompt.PromptRoute.Insts.RmcpHandlerServerRouterPromptIntoPromptRouteSTuple.into_prompt_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRoute.Insts.RmcpHandlerServerRouterPromptIntoPromptRouteSTuple.into_prompt_route

/-! ## PRR02: `Default for PromptRouter` (lines 115–121, `fn` 116–120; patched 133–139, `fn`
134–138) -/

/-- **Spec theorem for `<PromptRouter<S> as Default>::default`** (PRR02)

The router with no route (`HashMap::new()`, line 118). Nothing is stated about the `hash_builder` of
the map (the opaque `ExtModel.randomState`, whose review rule forbids it). No premise. Exception
(N), not a premise (as TRR02, TRRD11 (4)): `RandomState::new` panics if the operating system's
random source fails; the model of `HashMap::new` never fails. Linkage `ORIGINAL`. Placement:
top-level (`new` builds its map itself, line 146, and does not call it). Restated as
`Theorems.prompt.PromptRouter.Insts.CoreDefaultDefault.default`. -/
theorem _root_.Theorems.prompt.PromptRouter.Insts.CoreDefaultDefault.default (S : Type) :
    PromptRouter.Insts.CoreDefaultDefault.default S ⦃ (result : PromptRouter S) =>
      result.map.entries = [] ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.Insts.CoreDefaultDefault.default_spec S

/--
info: 'Theorems.prompt.PromptRouter.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.Insts.CoreDefaultDefault.default

/-! ## PRR01: `PromptRouter::new` (lines 144–148; patched 162–166) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::new`** (PRR01)

The router with no route (`HashMap::new()`, line 146), as PRR02; nothing about the `hash_builder`,
and nothing relates the maps of two calls (rule of `ExtModel.randomState`). No premise. Exception
(N), not a premise, as PRR02. Linkage `ORIGINAL`. Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.new`. -/
theorem _root_.Theorems.prompt.PromptRouter.new
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S) :
    PromptRouter.new serviceMaybeSendInst ⦃ (result : PromptRouter S) =>
      result.map.entries = [] ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.new_spec serviceMaybeSendInst

/--
info: 'Theorems.prompt.PromptRouter.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.new

/-! ## PRR11: `PromptRouter::with_route` (lines 150–156; patched 168–174) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::with_route`** (PRR11)

With `item` the route that the caller's conversion returns (`route.into_prompt_route()`, line 154):
the router with `item` added as by `add_route` (PRR03): up to order the entries `insertRoute
self.map.entries item`, the map's `hash_builder` and allocator unchanged. The conversion runs first,
once, and only `item` is registered: its `attr.name` decides the key, whatever `route` was. The
statement names no intermediate function.

Recorded: O1 as PRR03 (a route of an equal key is replaced silently; no name is validated): in a
chain of `with_route` calls the last route of a name wins. Agent-safety note as PRR03.

How the trait method enters: the generated function takes the `IntoPromptRoute` impl of `R` as a
record (`IntoPromptRouteInst`), whose method is an unknown function; the premise `h_into` says that
its call on `route` returns `item`. That excludes a conversion that panics or does not return (Rust
then registers nothing). It holds with `item = route` for the identity impl (PRR12); for the impls
of `(P, H)` (lines 73–83) and of the `#[prompt]` adapter (98–106), which are not targets, it is an
assumption about them. Premises: caller code (`h_into`, the form of TRR07 and TRR10); the keys and
the name of `item` fit (`KeysFit self`, `UsizeFits (routeName item)`) and the keys are pairwise
distinct (`KeysDistinct self`), as PRR03. Exception (I), not a premise (as TRR07, TRRD13 (1)): a
conversion with side effects outside its argument, or whose result depends on anything else.
Exception (P) and the drop of the replaced route's `Prompt`, not covered, as PRR03. Linkage
`patch-26`: a statement about the copy with translation patch 26. Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.with_route`. -/
theorem _root_.Theorems.prompt.PromptRouter.with_route
    {S R A : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (IntoPromptRouteInst : handler.server.router.prompt.IntoPromptRoute R S A)
    (self : PromptRouter S) (route : R) (item : handler.server.router.prompt.PromptRoute S)
    (h_into : IntoPromptRouteInst.into_prompt_route route = ok item)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_name : UsizeFits (routeName item)) :
    PromptRouter.with_route serviceMaybeSendInst IntoPromptRouteInst self route
      ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (insertRoute self.map.entries item) ∧
        result = { map := { self.map with entries } } ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.with_route_spec serviceMaybeSendInst
    IntoPromptRouteInst self route item h_into h_keys_fit h_keys h_name

/--
info: 'Theorems.prompt.PromptRouter.with_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.with_route

/-! ## PRR05: `PromptRouter::remove_route` (lines 168–170; patched 187–189) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::remove_route`** (PRR05)

The entry whose key has the text `name` removed, if any (`self.map.remove(name)`, line 169; the
removed route is dropped): up to order the other entries. The map's `hash_builder` and allocator are
unchanged.

Recorded: O2: the key is matched, not the route's `attr.name`: removing a listed name leaves its
route in place if that is stored under another key, and removes the route stored under that name, if
there is one, whatever its `attr.name`. O5: the match is exact (bytes, no trimming, no case
folding), and removing a name that is no key leaves the router as it was, without any report. O6: no
`notifications/prompts/list_changed`. Agent-safety note: a prompt that a host believes removed can
still be listed, and served under its key (O2, O5); if another route is stored under the removed
name, that one is gone instead (O2); and a client that listed a removed prompt is not told.

Premises: the keys fit and are pairwise distinct (`KeysFit self`, `KeysDistinct self`; the model
removes only the first equal key). Exception (P), not a premise: the removed route is dropped (line
169), which runs the `Drop` of its handler closure (caller code) and may panic. Not covered, as in
the module docstring: the drop of the removed route's `Prompt`, recursive through its `serde_json`
values, which may overflow the stack on a deeply nested value. Linkage `ORIGINAL`. Placement:
top-level. Restated as `Theorems.prompt.PromptRouter.remove_route`. -/
theorem _root_.Theorems.prompt.PromptRouter.remove_route
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : PromptRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_keys : KeysDistinct self) :
    PromptRouter.remove_route serviceMaybeSendInst self «name» ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (self.map.entries.filter fun e => nameBytes e.1 ≠ «name».val) ∧
        result = { map := { self.map with entries } } ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.remove_route_spec serviceMaybeSendInst self «name»
    h_keys_fit h_keys

/--
info: 'Theorems.prompt.PromptRouter.remove_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.remove_route

/-! ## PRR06: `PromptRouter::has_route` (lines 172–174; patched 191–193) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::has_route`** (PRR06)

`true` exactly when `name` is a key of the map (`self.map.contains_key(name)`, line 173; texts
compared byte for byte, with no normalisation, O5). The key is checked, not the route's `attr.name`
(O2): a route stored under another key is found by its key, not by the name that `list_all` lists,
and `true` for a listed name can be about another route, stored under that name. Agent-safety note:
`Router` answers `prompts/get` from this router only when this check succeeds (`router.rs` line
127), so under O2 a listed prompt name may not reach its route, while its key, which need not be
listed, does.

Premise: the keys fit (`KeysFit self`). `KeysDistinct` is not needed: the result does not depend on
which of several equal keys is found. Linkage `ORIGINAL`. Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.has_route`. -/
theorem _root_.Theorems.prompt.PromptRouter.has_route
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : PromptRouter S) («name» : Str) (h_keys_fit : KeysFit self) :
    PromptRouter.has_route serviceMaybeSendInst self «name» ⦃ (result : Bool) =>
      result = decide («name».val ∈ keyBytes self) ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.has_route_spec serviceMaybeSendInst self «name»
    h_keys_fit

/--
info: 'Theorems.prompt.PromptRouter.has_route' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.has_route

/-! ## PRR07: `PromptRouter::list_all` (lines 191–195; patched 210–214) -/

/-- **Spec theorem for `rmcp::handler::server::router::prompt::PromptRouter::list_all`** (PRR07)

The prompts `allPrompts self` (line 192; patched `prim::all_prompts`, line 211, hunk L): the whole
`attr` of the route of every entry, once per entry, nothing filtered, sorted by name
(`prompts.sort_by(|a, b| a.name.cmp(&b.name))`, line 193, patched 212): a permutation of them in
which no prompt's name is greater than that of a later prompt (Rust's `Ord for String`, the
lexicographic order of the UTF-8 bytes, O4: `""` first, upper case before lower case). In Lean,
`a ≤ b` on `List U8` is Mathlib's lexicographic order (`List.LE'`), so `a ≤ b ↔ ¬ b < a`, with `<`
the strict lexicographic order of the bytes by value; it holds exactly when `ExtModel.bytesCmp b a ≠
.lt`, the model of `Ord for String`. The relative order of prompts with equal names is not stated
(rule "`HashSet` order").

Recorded: O2, O3: the listed names are the `attr.name`s, not the keys, and the order is by them;
routes of equal `attr.name` under different keys (possible only through the public field `map`) are
all listed, so a name can appear more than once, in a relative order that follows the hash table in
Rust and may change between runs. O1: the names are listed as stored, not validated. Agent-safety
note: a listed name is not necessarily a key that `has_route` and `get_prompt` (line 180) look up,
so a client asking for an advertised prompt can get an error or another route's prompt.

Each listed prompt is a clone of the route's `attr` (line 192); the clone is equal to it (derived
`Clone`, `model/prompt.rs` line 10); a stack overflow while cloning a deeply nested `_meta` is not
modelled (module docstring). Premise: at most `usize::MAX` entries (the size convention of the
models of `all_prompts` and `sort_by`; every Rust `Vec` meets it). No premise on the names: `Ord for
String` compares them without a bound. `KeysDistinct` is not needed. Linkage `patch-26`: a statement
about the copy with translation patch 26. Placement: top-level (`get_prompt`, line 184, is not a
target). Restated as `Theorems.prompt.PromptRouter.list_all`. -/
theorem _root_.Theorems.prompt.PromptRouter.list_all
    {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : PromptRouter S) (h_len : self.map.entries.length ≤ Usize.max) :
    PromptRouter.list_all serviceMaybeSendInst self
      ⦃ (result : alloc.vec.Vec model.prompt.Prompt) =>
      result.val.Perm (allPrompts self) ∧
      result.val.Pairwise (fun a b => utf8Bytes a.name ≤ utf8Bytes b.name) ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.list_all_spec serviceMaybeSendInst self h_len

/--
info: 'Theorems.prompt.PromptRouter.list_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.list_all

/-! ## PRR08: `Add for PromptRouter` (lines 198–208, `fn add` 204–207; patched 217–227, `fn add`
223–226) -/

/-- **Spec theorem for `<PromptRouter<S> as Add>::add`** (PRR08)

As PRR04 (`self.merge(other); self`, lines 205–206): up to order the entries `mergeEntries
self.map.entries other.map.entries`; the map's `hash_builder` and allocator are self's (the left
operand's). The statement names no intermediate function.

Recorded: O11 and O1: for a name in both operands the right operand's route wins, silently, so `a +
b` and `b + a` can differ; O2 (the right operand's routes are re-keyed by `attr.name`, the left
operand's are not); O6. Agent-safety note: the right operand's prompts silently shadow the left
operand's of the same names, and no client is told.

Premises as PRR04 (including the order exclusion `RouteNamesDistinct other`; for the case it
excludes see `add_spec_unordered`). Exception (P) and the drop of the replaced routes' `Prompt`s,
not covered, as PRR04. Linkage `patch-26`: a statement about the copy with translation patch 26.
Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add`. -/
theorem _root_.Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add
    {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : PromptRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other) :
    PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add serviceMaybeSendInst self other
      ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        result = { map := { self.map with entries } } ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add_spec
    serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit h_names

/--
info: 'Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add

/-- **Order-free companion of PRR08 for `<PromptRouter<S> as Add>::add`** (PRR08)

As the PRR04 companion `merge_spec_unordered` (`self.merge(other); self`, lines 205–206), without
the premise `RouteNamesDistinct other`: `IsMergeOf self other result`, what does not depend on the
order of the right operand's routes (two of them may carry one name, O3; which one is stored under
it is not stated). The stored keys are fixed whole, as in the PRR04 companion. Recorded and
agent-safety note as PRR08. Premises as PRR04 without `RouteNamesDistinct other`; exception (P) and
the drop of the replaced routes' `Prompt`s, not covered, as PRR04. Linkage `patch-26`: a statement
about the copy with translation patch 26. Placement: top-level. Restated as PRR08, with the
name `…CoreOpsArithAddPromptRouterPromptRouter.add_unordered`. -/
theorem _root_.Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add_unordered
    {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : PromptRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) :
    PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add serviceMaybeSendInst self other
      ⦃ (result : PromptRouter S) =>
      IsMergeOf self other result ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add_spec_unordered
    serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit

/--
info: 'Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add_unordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add_unordered

/-! ## PRR09: `AddAssign for PromptRouter` (lines 210–217, `fn add_assign` 214–216; patched
229–236, `fn add_assign` 233–235) -/

/-- **Spec theorem for `<PromptRouter<S> as AddAssign>::add_assign`** (PRR09)

As PRR04 (`self.merge(other)`, line 215; the `&mut self` is threaded as the result): the same
post-state as PRR08. Recorded (O1, O2, O6, O11) and agent-safety note as PRR08. Premises as PRR04
(for the case `RouteNamesDistinct other` excludes see `add_assign_spec_unordered`). Exception (P)
and the drop of the replaced routes' `Prompt`s, not covered, as PRR04. Linkage `patch-26`: a
statement about the copy with translation patch 26. Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign`. -/
theorem _root_.Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign
    {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : PromptRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other) :
    PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign serviceMaybeSendInst self other
      ⦃ (result : PromptRouter S) =>
      ∃ entries, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        result = { map := { self.map with entries } } ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_spec
    serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit h_names

/--
info: 'Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign

/-- **Order-free companion of PRR09 for `<PromptRouter<S> as AddAssign>::add_assign`** (PRR09)

As the PRR04 companion `merge_spec_unordered` (`self.merge(other)`, line 215), without the premise
`RouteNamesDistinct other`: `IsMergeOf self other result`, which fixes the stored keys whole, as in
the PRR04 companion. Recorded and agent-safety note as PRR09. Premises as PRR04 without
`RouteNamesDistinct other`; exception (P) and the drop of the replaced routes' `Prompt`s, not
covered, as PRR04. Linkage `patch-26`: a statement about the copy with translation patch 26.
Placement: top-level. Restated as
`Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_unordered`. -/
theorem _root_.Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_unordered
    {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : PromptRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) :
    PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign serviceMaybeSendInst self other
      ⦃ (result : PromptRouter S) =>
      IsMergeOf self other result ⦄ :=
  rmcp.handler.server.router.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_spec_unordered
    serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit

/--
info: 'Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_unordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign_unordered

end rmcp.handler.server.router.prompt
