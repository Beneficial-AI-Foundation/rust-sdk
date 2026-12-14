/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal
public import Defs.ToolRouter

@[expose] public section

/-!
# Definitions used only by the internal `ToolRouter` statements

`insertRoute`, the entries after `add_route` up to order, used only by the internal statement TRR03
(`ToolRouter::add_route`, restated in
`formal/proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`). Signed off by the spec owner
(Hoang Le Truong) with the statements (decision TRRD16) as part of the section `Defs.ToolRouter` of
the draft `formal/specs/Drafts/ToolRouter.lean` at `8e629ba`, from which the definition and its
docstring are copied byte for byte (checked mechanically); the other definitions of that section
are in `Defs.ToolRouter` (`formal/specs/Defs/ToolRouter.lean`), whose namespace this one shares.
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace Defs.ToolRouter

variable {S : Type}

/-- **The entries after `add_route`** (up to order): `self.map.insert(new_name.clone(), item)`
(upstream line 439) with `new_name` the route's `attr.name` (line 437): the entry of an equal key
dropped, and the route stored under `keyFor` its name. -/
noncomputable def insertRoute
    (entries : List (alloc.borrow.Cow Str String × handler.server.router.tool.ToolRoute S))
    (route : handler.server.router.tool.ToolRoute S) :
    List (alloc.borrow.Cow Str String × handler.server.router.tool.ToolRoute S) :=
  entries.filter (fun e => nameBytes e.1 ≠ nameBytes (routeName route)) ++
    [(keyFor entries (routeName route), route)]

end Defs.ToolRouter
