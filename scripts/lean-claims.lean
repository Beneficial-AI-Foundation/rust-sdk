/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Lean

/-!
# The claims of `formal/SPEC/` against the proved theorems, compared in Lean

Run by `scripts/lean-guard.sh claims` after `lake build`, as
`lean --run scripts/lean-claims.lean <roots> <claim module>...` with the environment of the axiom audit
(`scripts/lean-axiom-audit.lean`) and the freshly compiled claim files on `LEAN_PATH`. `<roots>`:
the comma-separated library roots of the project.

`lean_guard.py sources` compares a claim with its theorem as text. The same text can still mean
something else (another `open`, a line break in a `do` block, a `match` that Lean gives another
helper definition). So this script compares what Lean made of it. It fails unless for each claim

1. the project has a theorem of the same name with the same universe parameters and the same type, up
   to the names and the kind of bound variables (`Expr.eqv`; a claim whose names or kinds differ is
   listed);
2. the kernel accepts, among the constants of the project, the proved theorem as a proof of the type of
   the claim, and this type does not contain `sorryAx`;
3. the proved theorem rests on no other axioms than `propext`, `Classical.choice` and `Quot.sound`;

and every other constant that a claim file declares (Lean declares one for each `match`) has the type and
the value of the constant of this name in the project. Both sides are imported with
`loadExts := false`, so no code of an imported module runs.
-/

open Lean

/-- The constants that `c` mentions, in its type, its value and its inductive block. -/
def mentioned (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | none => #[]
  | some i =>
    i.type.getUsedConstants ++ ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
      match i with
      | .inductInfo v => (v.all ++ v.ctors).toArray
      | .ctorInfo v => #[v.induct]
      | .recInfo v => v.all.toArray
      | _ => #[]

/-- The axioms that the constants `todo` reach. -/
partial def axiomsOf (env : Environment) (todo : List Name) (seen : NameSet := {})
    (axs : Array Name := #[]) : Array Name :=
  match todo with
  | [] => axs
  | c :: cs =>
    if seen.contains c then axiomsOf env cs seen axs
    else
      let axs := if env.find? c matches some (.axiomInfo _) then axs.push c else axs
      axiomsOf env ((mentioned env c).toList ++ cs) (seen.insert c) axs

/-- What is wrong with the claim `c`, a theorem without its proof, in the project `env`. -/
def problems (env : Environment) (c : ConstantInfo) : Array String := Id.run do
  let some (.thmInfo p) := env.find? c.name | return #["the project has no theorem of this name"]
  let mut out := #[]
  if c.levelParams != p.levelParams || !c.type.eqv p.type then
    out := out.push "not the type of the proved theorem"
  if c.type.getUsedConstants.contains ``sorryAx then
    out := out.push "its statement contains `sorry`"
  let decl := .thmDecl { name := `Claim ++ c.name, levelParams := c.levelParams, type := c.type,
                         value := .const c.name (c.levelParams.map .param) }
  if (env.addDeclCore 0 0 decl none) matches .error _ then
    out := out.push "the kernel does not accept the proved theorem as its proof"
  let others := (axiomsOf env [c.name]).filter (![``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless others.isEmpty do
    out := out.push s!"the proved theorem rests on {others}"
  return out

def main (args : List String) : IO UInt32 := do
  let roots :: modules := args | throw <| IO.userError "usage: lean-claims.lean <roots> <claim module>..."
  let load (ms : List String) :=
    importModules (ms.toArray.map ({ module := ·.toName })) {} (loadExts := false)
  let project ← load (roots.splitOn ",")
  let claims ← load modules
  let mut bad := 0
  let mut n := 0
  let mut renamed := #[]
  for m in modules do
    let some i := claims.getModuleIdx? m.toName | throw <| IO.userError s!"{m} is not loaded"
    for name in claims.header.moduleData[i.toNat]!.constNames do
      let some c := claims.find? name | throw <| IO.userError s!"{name} is not loaded"
      let mut errs := #[]
      if c matches .thmInfo _ then
        n := n + 1
        errs := problems project c
        if errs.isEmpty && !(project.find? name).any (c.type.equal ·.type) then
          renamed := renamed.push name
      else
        let same := (project.find? name).any fun p =>
          c.type.eqv p.type && c.value? (allowOpaque := true) == p.value? (allowOpaque := true)
        unless same do errs := #["not a constant of the project"]
      for e in errs do
        IO.eprintln s!"[lean-claims] {m}: {name}: {e}"
        bad := bad + 1
  if n == 0 then
    IO.eprintln "[lean-claims] no claims found"
    return 1
  IO.println s!"[lean-claims] {n} claims compared with the proved theorems, {bad} problem(s)"
  unless renamed.isEmpty do
    IO.println s!"[lean-claims] the same up to bound variables: {renamed.toList}"
  return if bad == 0 then 0 else 1
