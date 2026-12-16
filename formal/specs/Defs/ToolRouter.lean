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

@[expose] public section

/-!
# Definitions for the `ToolRouter` registration and visibility statements (TRR01–TRR17, TRR07a)

Signed off by the spec owner (Hoang Le Truong) together with the 21 statements (decision TRRD16; the
signed-off draft `formal/specs/Drafts/ToolRouter.lean` at `8e629ba`, sha256
`6fc269ebf81e32da4225ddfceaa96fe44f28d8b18f97118c23d6f5ad1fc438b9`, removed at incorporation);
drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) for the specification stage of the
`ToolRouter` cycle. The definitions and their docstrings are copied from the section
`Defs.ToolRouter` of that draft byte for byte (checked mechanically), except `insertRoute`, used
only by the internal statement TRR03, which is in `Proofs.Defs.ToolRouter`
(`formal/proofs/Proofs/Defs/ToolRouter.lean`), and except the docstrings of `nameBytes` (the place
of the bridge lemmas; a line number dropped), `routeNames` and `RouteNamesDistinct` (an `attr.name`
changed through `map`), reworded on 2026-12-16 with the definitions unchanged (signed off again on
that day, decision TRRD18). Imported by the root `Defs.lean`. The statements are in
`formal/specs/Specs/Handler/Server/Router/Tool.lean` (top-level) and
`formal/proofs/Proofs/Internal/Handler/Server/Router/Tool.lean` (internal); the proofs in
`formal/proofs/Proofs/Handler/Server/Router/Tool.lean`. Line citations: upstream `7caec76` unless
marked "patched" (the copy with translation patches 01–25).
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace Defs.ToolRouter

open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)

/-- **The text of a tool name**, as bytes: the `str` a `Cow<'static, str>` dereferences to (`Deref
for Cow`, `alloc/src/borrow.rs` lines 350–355 of the pinned `nightly-2026-11-25`): the borrowed
bytes, or the UTF-8 bytes of the owned `String`. Two names are equal for the router's `HashMap` and
`HashSet` exactly when their texts are (`PartialEq for Cow`, lines 386–395, compares the `str`s;
`Hash for Cow`, lines 446–454, hashes the `str`), whether `Borrowed` or `Owned`. The same function
of `Cow<'static, str>` as `Defs.Handler.cowBytes` (`proofs/Proofs/Defs/Handler.lean`, internal),
`Defs.Meta.versionBytes` (on `ProtocolVersion`) and `Defs.Task.resultTypeBytes` (on `ResultType`),
and as the model's `ExtModel.cowStrUtf8` (which `prim::visible_tools` and `prim::extend_names` use,
with `ExtModel.utf8` for the owned case), and as `Proofs.External.Skill.cowStrBytes`
(`proofs/Proofs/External/Skill.lean`, the postcondition of `deref_str_spec`;
`cowStrBytes c = nameBytes c` by `cases c <;> rfl`); the bridge lemmas to the last two are in
`proofs/Proofs/External/Cow.lean`. It is restated here for the router's names, so that the
statements read in terms of tool names. -/
def nameBytes : alloc.borrow.Cow Str String → List U8
  | .Borrowed b => b.val
  | .Owned s => utf8Bytes s

/-- **An owned name fits a slice** (`Defs.Skill.UsizeFits`): the bound under which the model of
`String::as_bytes`, reached through `Deref`/`Borrow` of a `Cow` (every lookup, insertion and
comparison of a name), does not fail. Every Rust `String` meets it; a borrowed name needs
nothing. The same condition as `Defs.Meta.VersionFits` (on `ProtocolVersion`). -/
def NameFits (n : alloc.borrow.Cow Str String) : Prop :=
  ∀ s, n = .Owned s → UsizeFits s

variable {S : Type}

/-- **The name of a route**: its `attr.name` (`ToolRoute::name`, upstream line 212), through the
opaque projection `ExtModel.toolAttr` of the abstract `ToolRoute` (TRRD2). -/
noncomputable def routeName (route : handler.server.router.tool.ToolRoute S) :
    alloc.borrow.Cow Str String :=
  (ExtModel.toolAttr route).name

/-- **The keys of the tool map** (the public field `map`, upstream line 327), as texts, in the
order of the model's entries (which carries no meaning). -/
def keyBytes (r : handler.server.router.tool.ToolRouter S) : List (List U8) :=
  r.map.entries.map fun e => nameBytes e.1

/-- **The disabled names** (the field `disabled`, upstream line 331), as texts. -/
def disabledBytes (r : handler.server.router.tool.ToolRouter S) : List (List U8) :=
  r.disabled.elements.map nameBytes

/-- **The names of the routes** (`attr.name` of each value of `map`, upstream lines 327, 162), as
texts. They differ from the keys only for routes stored through the public field `map` under another
key, or whose `attr.name` was changed there (O1). -/
noncomputable def routeNames (r : handler.server.router.tool.ToolRouter S) : List (List U8) :=
  r.map.entries.map fun e => nameBytes (routeName e.2)

/-- **Every key fits** (`NameFits`). Not `Defs.Meta.KeysFit` (of a `serde_json` map): the two
names live in different namespaces, which a statement does not open together. -/
def KeysFit (r : handler.server.router.tool.ToolRouter S) : Prop :=
  ∀ e ∈ r.map.entries, NameFits e.1

/-- **Every disabled name fits** (`NameFits`). -/
def DisabledFit (r : handler.server.router.tool.ToolRouter S) : Prop :=
  ∀ d ∈ r.disabled.elements, NameFits d

/-- **Every route name fits** (`NameFits` of each `attr.name`): a premise on the routes of `r`. -/
def RouteNamesFit (r : handler.server.router.tool.ToolRouter S) : Prop :=
  ∀ e ∈ r.map.entries, NameFits (routeName e.2)

/-- **The keys are pairwise distinct** as texts: the invariant of a Rust `HashMap` (no two equal
keys), which the model's entry list does not carry. Not `Defs.Meta.KeysDistinct` (of a
`serde_json` map; see `KeysFit`). -/
def KeysDistinct (r : handler.server.router.tool.ToolRouter S) : Prop :=
  (keyBytes r).Nodup

/-- **The disabled names are pairwise distinct** as texts: the invariant of a Rust `HashSet`. -/
def DisabledDistinct (r : handler.server.router.tool.ToolRouter S) : Prop :=
  (disabledBytes r).Nodup

/-- **The route names are pairwise distinct** as texts. Not a Rust invariant: two routes of the
public field `map` can carry equal `attr` names under different keys (O1). The routes of a map
filled only through `add_route` meet it (each is keyed by its name), as long as no `attr.name` is
changed afterwards through `map`. -/
def RouteNamesDistinct (r : handler.server.router.tool.ToolRouter S) : Prop :=
  (routeNames r).Nodup

/-- **One call of the notifier**, if there is one: the ghost counter `calls` plus one (the model of
`prim::notify`, `(notifier.0)()`, patched line 177; upstream `notifier()`, line 556); no notifier
stays no notifier (rule "Notifier counter"). -/
def notifyOnce (n : Option handler.server.router.tool.prim.Notifier) :
    Option handler.server.router.tool.prim.Notifier :=
  n.map fun x => { calls := x.calls + 1 }

/-- **The key under which a name is stored**: the stored key with the same text, if any (Rust's
`HashMap::insert` keeps the stored key of an equal one and drops the new key, hashbrown 0.17.1
`src/map.rs` lines 1806–1822), else the name itself. -/
def keyFor (entries : List (alloc.borrow.Cow Str String × handler.server.router.tool.ToolRoute S))
    (n : alloc.borrow.Cow Str String) : alloc.borrow.Cow Str String :=
  ((entries.find? fun e => nameBytes e.1 = nameBytes n).map Prod.fst).getD n

/-- **The entries after `merge`** (up to order; upstream lines 444–446: `add_route` on each value
of the other map): the entries of `entries` whose key is the name of none of the other routes, then
each other route under `keyFor` its `attr.name` in `entries` (re-keyed by its name, O1; replacing
the route of an equal key). Meant for other routes with pairwise distinct names. -/
noncomputable def mergeEntries
    (entries others :
      List (alloc.borrow.Cow Str String × handler.server.router.tool.ToolRoute S)) :
    List (alloc.borrow.Cow Str String × handler.server.router.tool.ToolRoute S) :=
  entries.filter (fun e => nameBytes e.1 ∉ others.map fun o => nameBytes (routeName o.2)) ++
    others.map fun o => (keyFor entries (routeName o.2), o.2)

/-- **The names after `HashSet::insert(n)`** (up to order): unchanged if a name with the same text
is there (the stored one is kept, hashbrown `src/map.rs` lines 1806–1822), else `n` added. -/
def insertName (elements : List (alloc.borrow.Cow Str String)) (n : alloc.borrow.Cow Str String) :
    List (alloc.borrow.Cow Str String) :=
  if nameBytes n ∈ elements.map nameBytes then elements else elements ++ [n]

/-- **The names after `disabled.extend(other)`** (up to order; upstream line 443, `HashSet::extend`
inserting each name of `others`): `elements`, then the names of `others` whose text is not among
them. Meant for `others` with pairwise distinct texts. -/
def unionNames (elements others : List (alloc.borrow.Cow Str String)) :
    List (alloc.borrow.Cow Str String) :=
  elements ++ others.filter fun x => nameBytes x ∉ elements.map nameBytes

/-- **The tools `list_all` lists, before sorting** (upstream lines 582–587; patched
`prim::visible_tools`, lines 188–196): the `attr` of each route whose `attr.name` (not its key, O1)
is not a disabled name, in the order of the model's entries (which carries no meaning). -/
noncomputable def visibleTools (r : handler.server.router.tool.ToolRouter S) :
    List model.tool.Tool :=
  (r.map.entries.map fun e => ExtModel.toolAttr e.2).filter
    fun t => nameBytes t.name ∉ disabledBytes r

/-- **`result` is a merge of `other` into `self`, as far as it does not depend on the order of
the other router's routes** (`merge`, upstream lines 442–447; and through it `Add::add`, lines
610–613, and `AddAssign::add_assign`, lines 620–622; TRRD11): the keys of `result` are pairwise
distinct and their texts are those of self's keys and of `other`'s route names; each entry is
either an entry of self whose key is the name of no route of `other`, or a route of `other` stored
under a key with the text of its `attr.name` (re-keying, O1); the map's `hash_builder`, the flag
`transparent_when_not_found` and the notifier, `calls` included, are self's (O2, H85); and the
disabled names are, up to order, `unionNames` of self's and `other`'s. With several routes of
`other` of one name, which one survives is not stated (it follows `into_values`, whose Rust order
is unspecified). The map's allocator is not stated: `Global` has one value. For an entry with a
route of `other`, only the text of its key is fixed, not the key value (`Borrowed` or `Owned`):
Rust keeps self's key when one of that text exists (`tool.rs` line 439; hashbrown's `insert` keeps
the stored key); an entry kept from self is fixed whole (human decision TRRD12 (2), wording
TRRD14). -/
def IsMergeOf (self other result : handler.server.router.tool.ToolRouter S) : Prop :=
  (keyBytes result).Nodup ∧
  (∀ b, b ∈ keyBytes result ↔ b ∈ keyBytes self ∨ b ∈ routeNames other) ∧
  (∀ e ∈ result.map.entries,
    (e ∈ self.map.entries ∧ nameBytes e.1 ∉ routeNames other) ∨
    (nameBytes e.1 = nameBytes (routeName e.2) ∧ ∃ o ∈ other.map.entries, o.2 = e.2)) ∧
  result.map.hash_builder = self.map.hash_builder ∧
  result.transparent_when_not_found = self.transparent_when_not_found ∧
  (∃ elements, elements.Perm (unionNames self.disabled.elements other.disabled.elements) ∧
    result.disabled = { self.disabled with elements }) ∧
  result.notifier = self.notifier

end Defs.ToolRouter
