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
public import Defs.Skill
public import Defs.ToolRouter

@[expose] public section

/-!
# Definitions for the `PromptRouter` registration statements (PRR01–PRR12)

Signed off by the spec owner (Hoang Le Truong) together with the 15 statements on 2026-12-16
(decision PRRD8; the signed-off draft `formal/specs/Drafts/PromptRouter.lean` at `2cb8d8d`, sha256
`826afe07a43a0221b608c4dc5c653b4390e5758e9ee00978760df6f2e4eccad5`, removed at incorporation);
drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) for the specification stage of the
`PromptRouter` cycle. The definitions and their docstrings are copied from the section
`Defs.PromptRouter` of that draft byte for byte (checked mechanically), all of them: also
`insertRoute`, which the top-level statement PRR11 uses (for `ToolRouter` only an internal one
does). Imported by the root `Defs.lean`. The statements are in
`formal/specs/Specs/Handler/Server/Router/Prompt.lean` (top-level) and
`formal/proofs/Proofs/Internal/Handler/Server/Router/Prompt.lean` (internal); the proofs in
`formal/proofs/Proofs/Handler/Server/Router/Prompt.lean`.

Line citations: a bare line number is a line of `crates/rmcp/src/handler/server/router/prompt.rs` at
upstream `7caec76`; "patched" lines are those of the copy with translation patches 01–26; lines of
`std` and `alloc` are those of the pinned `nightly-2026-11-25`. O1–O11 are the observations about
`PromptRouter` in `formal/trusted/evidence/README.md`, "Observations for the owner (patch 26)", not
those about `ToolRouter`, which are numbered separately.

Shared with `Defs.ToolRouter` and reused from there, not copied: `nameBytes` and `NameFits` (the
text of a `Cow<'static, str>` key and its size bound; the keys of both routers have this type), and
from `Defs` and `Defs.Skill`: `utf8Bytes`, `UsizeFits`. The other definitions are the counterparts,
for `PromptRoute` and `PromptRouter`, of the definitions of the same name in `Defs.ToolRouter`,
whose types name `ToolRoute` and `ToolRouter` (`insertRoute` in `Proofs.Defs.ToolRouter`);
`allPrompts` is the counterpart of `visibleTools`. Three differences: `routeName` is a `String`
(`Prompt::name`, `model/prompt.rs` line 15; `Tool::name` is a `Cow`); there is no disabled set, flag
or notifier; and `IsMergeOf` fixes the key of an entry with a route of the other router whole
(`keyFor`), where `Defs.ToolRouter.IsMergeOf` fixes only its text (TRRD12 (2), PRRD8). No patch-02
test pins the kept key that `keyFor` describes (a known gap, decision PRRD10; module docstring of
`Specs.Handler.Server.Router.Prompt`).
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace Defs.PromptRouter

open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)
open Defs.ToolRouter (nameBytes NameFits)

variable {S : Type}

/-- **The name of a route**: its `attr.name` (`PromptRoute::name`, line 65), through the opaque
projection `ExtModel.promptAttr` of the abstract `PromptRoute` (PRRD2). Not necessarily the key
under which a router stores the route (O2). -/
noncomputable def routeName (route : handler.server.router.prompt.PromptRoute S) : String :=
  (ExtModel.promptAttr route).name

/-- **The keys of the prompt map** (the public field `map`, line 112), as texts, in the order of the
model's entries (which carries no meaning). -/
def keyBytes (r : handler.server.router.prompt.PromptRouter S) : List (List U8) :=
  r.map.entries.map fun e => nameBytes e.1

/-- **The names of the routes** (`attr.name` of each value of `map`, lines 112, 13), as texts. They
differ from the keys only for routes stored through the public field `map` under another key, or
whose `attr.name` was changed there (O2). -/
noncomputable def routeNames (r : handler.server.router.prompt.PromptRouter S) : List (List U8) :=
  r.map.entries.map fun e => utf8Bytes (routeName e.2)

/-- **Every key fits** (`Defs.ToolRouter.NameFits`: an owned key has at most `usize::MAX` bytes).
Every Rust map meets it. -/
def KeysFit (r : handler.server.router.prompt.PromptRouter S) : Prop :=
  ∀ e ∈ r.map.entries, NameFits e.1

/-- **Every route name fits** (`Defs.Skill.UsizeFits` of each `attr.name`): a premise on the routes
of `r`. Every Rust map meets it. -/
def RouteNamesFit (r : handler.server.router.prompt.PromptRouter S) : Prop :=
  ∀ e ∈ r.map.entries, UsizeFits (routeName e.2)

/-- **The keys are pairwise distinct** as texts: the invariant of a Rust `HashMap` (no two equal
keys), which the model's entry list does not carry. -/
def KeysDistinct (r : handler.server.router.prompt.PromptRouter S) : Prop :=
  (keyBytes r).Nodup

/-- **The route names are pairwise distinct** as texts. Not a Rust invariant: two routes of the
public field `map` can carry equal `attr.name`s under different keys (O3). The routes of a map
filled only through `add_route` meet it (each is keyed by its name), as long as no `attr.name` is
changed afterwards through `map`. -/
def RouteNamesDistinct (r : handler.server.router.prompt.PromptRouter S) : Prop :=
  (routeNames r).Nodup

/-- **The key under which a name is stored** by `map.insert(name.into(), …)` (line 159): the stored
key with the same text, if any (Rust's `HashMap::insert` keeps the stored key of an equal one and
drops the new key: documented, `std/src/collections/hash/map.rs` lines 1308–1311; hashbrown 0.17.1
`src/map.rs` lines 1806–1822), else the name itself as an owned key (`From<String> for Cow<str>`,
`alloc/src/string.rs` lines 3486–3488); std and alloc of the pinned `nightly-2026-11-25`. When the
keys of `entries` are pairwise distinct (`KeysDistinct self`, a premise of every statement that uses
it), the result does not depend on the order of `entries`. -/
def keyFor
    (entries : List (alloc.borrow.Cow Str String × handler.server.router.prompt.PromptRoute S))
    (n : String) : alloc.borrow.Cow Str String :=
  ((entries.find? fun e => nameBytes e.1 = utf8Bytes n).map Prod.fst).getD (.Owned n)

/-- **The entries after `add_route`** (up to order): `self.map.insert(item.attr.name.clone().into(),
item)` (line 159): the entry whose key has the text of the route's `attr.name` dropped, if there is
one, and the route stored under `keyFor` its name. An entry under another key stays, also when its
route has the same `attr.name` (O2). -/
noncomputable def insertRoute
    (entries : List (alloc.borrow.Cow Str String × handler.server.router.prompt.PromptRoute S))
    (route : handler.server.router.prompt.PromptRoute S) :
    List (alloc.borrow.Cow Str String × handler.server.router.prompt.PromptRoute S) :=
  entries.filter (fun e => nameBytes e.1 ≠ utf8Bytes (routeName route)) ++
    [(keyFor entries (routeName route), route)]

/-- **The entries after `merge`** (up to order; lines 163–165: `add_route` on each value of the
other map): the entries of `entries` whose key is the name of none of the other routes, then each
other route under `keyFor` its `attr.name` in `entries` (re-keyed by its name, O2; replacing the
route of an equal key, O1, O11). The keys of `others` play no part. Meant for other routes with
pairwise distinct names. -/
noncomputable def mergeEntries
    (entries others :
      List (alloc.borrow.Cow Str String × handler.server.router.prompt.PromptRoute S)) :
    List (alloc.borrow.Cow Str String × handler.server.router.prompt.PromptRoute S) :=
  entries.filter (fun e => nameBytes e.1 ∉ others.map fun o => utf8Bytes (routeName o.2)) ++
    others.map fun o => (keyFor entries (routeName o.2), o.2)

/-- **The prompts `list_all` lists, before sorting** (line 192; patched `prim::all_prompts`, lines
20–24): the `attr` of the route of every entry, once per entry, in the order of the model's entries
(which carries no meaning). Nothing is filtered and no name is dropped as a repetition (O3). -/
noncomputable def allPrompts (r : handler.server.router.prompt.PromptRouter S) :
    List model.prompt.Prompt :=
  r.map.entries.map fun e => ExtModel.promptAttr e.2

/-- **`result` is a merge of `other` into `self`, as far as it does not depend on the order of the
other router's routes** (`merge`, lines 162–166; and through it `Add::add`, 204–207, and
`AddAssign::add_assign`, 214–216; the counterpart of `Defs.ToolRouter.IsMergeOf`, TRRD11): the keys
of `result` are pairwise distinct and their texts are those of self's keys and of `other`'s route
names; each entry is either an entry of self whose key is the name of no route of `other`, or a
route of `other` stored under `keyFor` its `attr.name` in self (re-keying, O2); and the map's
`hash_builder` is self's. It follows that for each name of a route of `other` exactly one entry of
`result` has that name as its key, and that this entry holds a route of `other` of that name; and,
when self's keys are pairwise distinct (`KeysDistinct self`, a premise of the companions), that
every entry of self whose key is the name of no route of `other` is in `result`. With several routes
of `other` of one name, which one is stored under that name is not stated (it follows `into_values`,
whose Rust order is unspecified, O3). The map's allocator is not stated: `Global` has one value. The
key of an entry with a route of `other` is fixed whole (`Borrowed` or `Owned`), while
`Defs.ToolRouter.IsMergeOf` fixes only its text (TRRD12 (2)). The key does not depend on the order:
a prompt name is a `String`, so it is self's key of that text, if any, or else the owned name, for
every route of that name, whereas two tool names of one text can be different `Cow`s. -/
def IsMergeOf (self other result : handler.server.router.prompt.PromptRouter S) : Prop :=
  (keyBytes result).Nodup ∧
  (∀ b, b ∈ keyBytes result ↔ b ∈ keyBytes self ∨ b ∈ routeNames other) ∧
  (∀ e ∈ result.map.entries,
    (e ∈ self.map.entries ∧ nameBytes e.1 ∉ routeNames other) ∨
    (e.1 = keyFor self.map.entries (routeName e.2) ∧ ∃ o ∈ other.map.entries, o.2 = e.2)) ∧
  result.map.hash_builder = self.map.hash_builder

end Defs.PromptRouter
