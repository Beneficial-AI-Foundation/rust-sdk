/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Model.Tool

@[expose] public section

/-!
# Public API of `crates/rmcp/src/model/tool.rs`: the tool model (L01–L18)

All 18 targets are `pub` methods of `ToolAnnotations` (L01–L09, upstream lines 94–159) and `Tool`
(L10–L18, lines 161–259) and **top-level** (human decision 2026-11-28): no target calls another
(computed from the bodies in `Rmcp/Funs.lean`; L01 and L03 call the derived `Default for
ToolAnnotations`, line 50, which is not a target). So every statement is here, including the
failure companions and the compositions (also those on concrete inputs); none is in
`formal/proofs/Proofs/Internal/`. The theorem docstrings below are unchanged signed-off text.

One row per statement, or per group of failure companions; the theorem is
`Theorems.tool.<Statement>` without `_spec`.

| ID | Function | Statement | Guarantee | Premises |
|---|---|---|---|---|
| L01 | `ToolAnnotations::new` | `ToolAnnotations.new_spec` | every field `None` | none |
| L02 | `ToolAnnotations::from_raw` | `ToolAnnotations.from_raw_spec` | the five arguments, field by field | none |
| L03 | `ToolAnnotations::with_title` | `ToolAnnotations.with_title_spec` | `title := Some(into)`, every other field `None` (R3) | caller code |
| L03 | `ToolAnnotations::with_title` | `ToolAnnotations.with_title_fail` | a failing conversion is the outcome | caller code |
| L04 | `ToolAnnotations::read_only` | `ToolAnnotations.read_only_spec` | `read_only_hint := Some(b)`, others unchanged | none |
| L05 | `ToolAnnotations::destructive` | `ToolAnnotations.destructive_spec` | `destructive_hint := Some(b)`, others unchanged | none |
| L06 | `ToolAnnotations::idempotent` | `ToolAnnotations.idempotent_spec` | `idempotent_hint := Some(b)`, others unchanged | none |
| L07 | `ToolAnnotations::open_world` | `ToolAnnotations.open_world_spec` | `open_world_hint := Some(b)`, others unchanged | none |
| L08 | `ToolAnnotations::is_destructive` | `ToolAnnotations.is_destructive_spec` | `destructive_hint.getD true` (R1) | none |
| L09 | `ToolAnnotations::is_idempotent` | `ToolAnnotations.is_idempotent_spec` | `idempotent_hint.getD false` (R2) | none |
| L05+L08 | `destructive b`, then `is_destructive` | `ToolAnnotations.is_destructive_destructive` | `b` | none |
| L06+L09 | `idempotent b`, then `is_idempotent` | `ToolAnnotations.is_idempotent_idempotent` | `b` | none |
| L01+L08 | composition | `ToolAnnotations.is_destructive_new` | `true` | none |
| L01+L09 | composition | `ToolAnnotations.is_idempotent_new` | `false` | none |
| L01+L04+L08 | composition | `ToolAnnotations.is_destructive_read_only_new` | `true` (R1) | none |
| L01+L04+L09 | composition | `ToolAnnotations.is_idempotent_read_only_new` | `false` (R2) | none |
| L01+L04+L05+L08 | composition | `ToolAnnotations.is_destructive_destructive_read_only_new` | `false` | none |
| L01+L06+L09 | composition | `ToolAnnotations.is_idempotent_idempotent_new` | `true` | none |
| L10 | `Tool::new` | `Tool.new_spec` | exactly the struct: three `into` results, `description` `Some`, the rest `None` | caller code |
| L10 | `Tool::new` | `Tool.new_fail_name`, `Tool.new_fail_description`, `Tool.new_fail_input_schema` | the first failing conversion, in Rust's order, is the outcome | caller code |
| L11 | `Tool::new_with_raw` | `Tool.new_with_raw_spec` | exactly the struct: two `into` results, `description` as given, the rest `None` (R4) | caller code |
| L11 | `Tool::new_with_raw` | `Tool.new_with_raw_fail_name`, `Tool.new_with_raw_fail_input_schema` | as for L10 | caller code |
| L12 | `Tool::with_title` | `Tool.with_title_spec` | `title := Some(into)`, others unchanged | caller code |
| L12 | `Tool::with_title` | `Tool.with_title_fail` | a failing conversion is the outcome | caller code |
| L13 | `Tool::with_raw_output_schema` | `Tool.with_raw_output_schema_spec` | `output_schema := Some(s)`, others unchanged | none |
| L14 | `Tool::with_annotations` | `Tool.with_annotations_spec` | `annotations := Some(a)`, others unchanged | none |
| L15 | `Tool::with_icons` | `Tool.with_icons_spec` | `icons := Some(v)`, others unchanged | none |
| L16 | `Tool::with_meta` | `Tool.with_meta_spec` | `meta := Some(m)`, others unchanged | none |
| L17 | `Tool::annotate` | `Tool.annotate_spec` | as L14 | none |
| L17 = L14 | `annotate` vs `with_annotations` | `Tool.annotate_eq_with_annotations` | the same `Result` for every `self` and `annotations` | none |
| L18 | `Tool::schema_as_json_value` | `Tool.schema_as_json_value_spec` | `Value::Object` of the input schema's map | none |

So 18 targets, the 7 failure companions (L03 and L12 one each, L10 three, L11 two), the 8
compositions of L08/L09 with the builders and `annotate_eq_with_annotations`: 34 statements.

## What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). No target returns a Rust `Result`. Every
postcondition determines the result (a whole-structure equality, or a `Bool`/`Value` equality).
The only failure of the models is a failing caller `Into` conversion (L03, L10, L11, L12),
excluded by the caller-code premise; the `_fail` companions state the `fail e` case, in Rust's
order of evaluation (a diverging conversion is not stated).

## Premises (caller must ensure)

* **caller code** (`h_…_into`): the caller's `Into` conversion (`Into<String>` for L03, L12;
  `Into<Cow<'static, str>>` and `Into<Arc<JsonObject>>` for L10, L11) returns the value the
  hypothesis names, following lead decision QR4 for `task.rs` Q01/Q02 (`formal/docs/DECISIONS.md`,
  row QD1–QD3; also meta `h_value_into`). The `Into` instance is quantified over; no model of a
  `From` impl is used. Side effects of the conversion are not described.
* No other premise.

## Not covered

Allocation failure; the deep copy made by `Map::clone` in L18 and its possible stack overflow on a
deeply nested `Value` (stated exception of the clone model); the drop glue of the replaced
`output_schema` (L13: the `Arc<JsonObject>`, and the map when its last reference goes) and `meta`
(L16: a `MetaObject` holding `Value`s), and of the replaced `title`, `annotations`, `icons` (L12,
L14, L15, L17) and of the `ToolAnnotations` default discarded in L03 (drop glue is not modelled;
a deeply nested `Value` may overflow the stack on drop, stated exception,
`formal/docs/TRUSTED_BASE.md`); caller `Into` side effects; `Tool::with_output_schema` and
`Tool::with_input_schema` (lines 240–253, generic over `JsonSchema`, not targets); the derived
`Default`, `Debug`, `Clone`, `PartialEq`, `Serialize`, `Deserialize` impls of `Tool` and
`ToolAnnotations` (lines 13, 50).

## Bug and recorded behaviours (decision LS2)

Classified on 2026-11-30 (decision LS2): R1 is bug **H26**, of low severity
(`formal/docs/FINDINGS.md`, "Bugs found"); R2, R3 and R4 are recorded behaviours, not bugs.

* **R1** (bug H26, low severity; `is_destructive` does not read `read_only_hint`):
  `is_destructive_spec` (L08) is `destructive_hint.unwrap_or(true)` (line 152), whatever
  `read_only_hint` is. So a tool marked read-only with no destructive hint reports destructive:
  `is_destructive_read_only_new`. The field doc of `destructive_hint` gives "Default: true" (line
  70) and says the hint "is meaningful only when `readOnlyHint == false`" (line 68); the method doc
  (line 150) says "If not set, defaults to true".
* **R2** (recorded behaviour; `is_idempotent` does not read `read_only_hint`): `is_idempotent_spec`
  (L09) is `idempotent_hint.unwrap_or(false)` (line 157), whatever `read_only_hint` is. So a
  read-only tool with no idempotent hint reports not idempotent: `is_idempotent_read_only_new`. The
  field doc of `idempotent_hint` gives "Default: false." (line 80) and says the hint is "meaningful
  only when `readOnlyHint == false`" (line 78); the method doc (line 155) says "If not set, defaults
  to false".
* **R3** (recorded behaviour; `ToolAnnotations::with_title` is a constructor, not a builder): it
  takes no `self` (line 116) and returns fresh annotations with every hint `None` (line 122,
  `..Self::default()`), unlike `Tool::with_title` (line 204, `mut self`). `with_title_spec` (L03).
* **R4** (recorded behaviour; `Tool::new_with_raw` stores the given description): its doc (line 181)
  says "with just a name and input schema (no description)", but it takes `description:
  Option<Cow<'static, str>>` (line 184) and stores it unchanged (line 194). `new_with_raw_spec`
  (L11).

Doc observation (no statement): the field doc of `destructive_hint` ends with the stray line "A
human-readable description of the tool's purpose." (line 71), which does not describe the field.

## Rust tests

Upstream `tool.rs` has no `mod tests` at `7caec76`. The LD tests of translation patch 02
(`formal/trusted/patches/02-phase2-tests.patch`, `mod tool_boundary_tests` appended to `tool.rs`,
not feature-gated; expected values from the upstream source, not from the Lean models):
* `l11_annotations_builders`: L01 (`new` equals the all-`None` value), L02, L03 (with `&str` and
  `String`, only the title set), L04–L07 (each applied to the all-`None` value and to a value with
  every field set, changing only its own field), L08 and L09 (`None`, `Some(true)`, `Some(false)`
  on the all-`None` value through `destructive`/`idempotent`); so `is_destructive_new`,
  `is_idempotent_new`, `is_idempotent_idempotent_new`, and `is_destructive_destructive`,
  `is_idempotent_idempotent` for both `b` with `self` all-`None`;
* `l11_tool_builders`: L10 (with `&str`/`JsonObject` and `String`/`Arc<JsonObject>` arguments,
  the whole expected `Tool`), L11 (`None` and `Some` descriptions), L12–L16 (each chained from the
  expected tool and applied to a tool with every field set, changing only its own field; L12 with
  `String` equal to `&str`), L17 and `annotate_eq_with_annotations` (also replacing existing
  annotations);
* `l11_schema_as_json_value`: L18 and the patch-11 models (`prim::object_value`, `AsRef` of `Arc`,
  `Clone` of `Map<String, Value>`): `Value::Object` of the input schema (nested objects, a mixed
  array, keys inserted out of order and read back ascending), the schema and its `Arc` unchanged,
  a repeated call equal, the empty schema giving `{}`.

No Rust test: the R1/R2 compositions `is_destructive_read_only_new` and
`is_idempotent_read_only_new` (`read_only(true)` then a getter),
`is_destructive_destructive_read_only_new`, and the `_fail` companions of L03, L10, L11, L12 (a
failing `Into` is caller code).

## Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.tool.<Type>.<function>` (compositions
and companions keep the name of their statement), proved by its spec theorem in
`formal/proofs/Proofs/Model/Tool.lean` (function spec theorems
`rmcp.model.tool.<Type>.<function>_spec`, companions and compositions
`rmcp.model.tool.<Type>.<statement>`), and followed by the assumptions its proof depends on,
checked by `#print axioms` under `#guard_msgs`. The restated text is that of
the signed-off statements; the restatements stay in the namespace of the function (`theorem
_root_.Theorems.…`), so that the statement text is unchanged.

*Sign-off.* The 34 statements: signed off by the spec owner (Hoang Le Truong) on 2026-11-30
(decision LS1) and proved; drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`),
specification stage round 2 (triage S1–S6). Classified 2026-11-30 (decision LS2):
R1 is bug H26; R2–R4 are recorded behaviours.

*Definitions:* none beyond plain Lean (`Option.getD`). *External models used*
(`formal/trusted/Rmcp/FunsExternal.lean`, all exact as value models; the clone's stated exception
is under "Not covered"): `Option::default` (`ok none`; L01, L03
through the derived `Default`); `AsRef<T> for Arc<T>` (`ok self.data`), `Clone for Map<String,
Value>` (`ok self`) and `tool::prim::object_value` (`ok (.Object map)`, patch 11), all in L18. The
Aeneas library function `core.option.Option.unwrap_or` (a pure function) in L08, L09. No statement
reaches a native-code assumption.

*Linkage and line citations.* "line" is `crates/rmcp/src/model/tool.rs` at upstream `7caec76`
(blob `be7cbbd`). Patch 11 (`formal/trusted/patches/11-tool.patch`) changes only the body of
`schema_as_json_value` (line 257: `Value::Object(..)` becomes `prim::object_value(..)`) and
appends the module `prim` after the `impl Tool` block; patch 02 also appends after line 259 (`mod
tool_boundary_tests`). Neither moves a line of the targets, so no generated `Source:` line moves:
they equal the upstream lines for all targets. L18 is translated from the patched copy (linkage
`patch-11`); L01–L17 are unmodified (`ORIGINAL`).

*Translated configuration* (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan
Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan Section 1). Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 `nightly-2026.12.08-0a8562f`, until 2026-12-11
`nightly-2026.11.28-b434e6e`). The translation (`9addc15`) is of upstream origin/main `7caec76` with
translation patches 01–11 applied in order (`scripts/apply-patches.sh`).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statement; theorem named in full
namespace rmcp.model.tool.ToolAnnotations

/-! ## L01–L09: `ToolAnnotations` (upstream lines 94–159) -/

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::new`** (L01)

`Self::default()` (lines 95–97): the derived `Default` (line 50) sets each `Option` field to
`None` (`Option::default`). No premise. -/
theorem _root_.Theorems.tool.ToolAnnotations.new :
    new ⦃ (result : model.tool.ToolAnnotations) =>
      result =
        { title := none, read_only_hint := none, destructive_hint := none,
          idempotent_hint := none, open_world_hint := none } ⦄ :=
  rmcp.model.tool.ToolAnnotations.new_spec

/--
info: 'Theorems.tool.ToolAnnotations.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.new

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::from_raw`** (L02)

Exactly the five arguments, each in its field (lines 100–114). No premise. -/
theorem _root_.Theorems.tool.ToolAnnotations.from_raw
    (title : Option String) (read_only_hint destructive_hint idempotent_hint
      open_world_hint : Option Bool) :
    from_raw title read_only_hint destructive_hint idempotent_hint open_world_hint ⦃
      (result : model.tool.ToolAnnotations) =>
      result =
        { title := title, read_only_hint := read_only_hint,
          destructive_hint := destructive_hint, idempotent_hint := idempotent_hint,
          open_world_hint := open_world_hint } ⦄ :=
  rmcp.model.tool.ToolAnnotations.from_raw_spec title read_only_hint destructive_hint
    idempotent_hint open_world_hint

/--
info: 'Theorems.tool.ToolAnnotations.from_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.from_raw

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::with_title`** (L03)

`title := Some(title.into())` and every hint `None` (lines 116–124: `..Self::default()`, the
derived `Default`, line 50). A constructor, not a builder: it takes no `self` (R3, recorded
behaviour, decision LS2). Premise: caller code (the conversion returns `title_string`). -/
theorem _root_.Theorems.tool.ToolAnnotations.with_title {T : Type}
    (coreconvertIntoTStringInst : core.convert.Into T String)
    (title : T) (title_string : String)
    (h_title_into : coreconvertIntoTStringInst.into title = ok title_string) :
    with_title coreconvertIntoTStringInst title ⦃ (result : model.tool.ToolAnnotations) =>
      result =
        { title := some title_string, read_only_hint := none, destructive_hint := none,
          idempotent_hint := none, open_world_hint := none } ⦄ :=
  rmcp.model.tool.ToolAnnotations.with_title_spec coreconvertIntoTStringInst title title_string
    h_title_into

/--
info: 'Theorems.tool.ToolAnnotations.with_title' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.with_title

/-- **L03 failure companion**: if the caller's conversion fails, `with_title` fails with the
same error (line 121, the only fallible step). -/
theorem _root_.Theorems.tool.ToolAnnotations.with_title_fail {T : Type}
    (coreconvertIntoTStringInst : core.convert.Into T String)
    (title : T) (e : Error) (h_title_into : coreconvertIntoTStringInst.into title = fail e) :
    with_title coreconvertIntoTStringInst title = fail e :=
  rmcp.model.tool.ToolAnnotations.with_title_fail coreconvertIntoTStringInst title e h_title_into

/--
info: 'Theorems.tool.ToolAnnotations.with_title_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.with_title_fail

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::read_only`** (L04)

`self` with `read_only_hint := Some(read_only)`, every other field unchanged (lines 125–130:
`..self`). No premise. -/
theorem _root_.Theorems.tool.ToolAnnotations.read_only
    (self : model.tool.ToolAnnotations) (read_only : Bool) :
    self.read_only read_only ⦃ (result : model.tool.ToolAnnotations) =>
      result = { self with read_only_hint := some read_only } ⦄ :=
  rmcp.model.tool.ToolAnnotations.read_only_spec self read_only

/--
info: 'Theorems.tool.ToolAnnotations.read_only' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.read_only

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::destructive`** (L05)

`self` with `destructive_hint := Some(destructive)`, every other field unchanged (lines
131–136). No premise. -/
theorem _root_.Theorems.tool.ToolAnnotations.destructive
    (self : model.tool.ToolAnnotations) (destructive : Bool) :
    self.destructive destructive ⦃ (result : model.tool.ToolAnnotations) =>
      result = { self with destructive_hint := some destructive } ⦄ :=
  rmcp.model.tool.ToolAnnotations.destructive_spec self destructive

/--
info: 'Theorems.tool.ToolAnnotations.destructive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.destructive

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::idempotent`** (L06)

`self` with `idempotent_hint := Some(idempotent)`, every other field unchanged (lines
137–142). No premise. -/
theorem _root_.Theorems.tool.ToolAnnotations.idempotent
    (self : model.tool.ToolAnnotations) (idempotent : Bool) :
    self.idempotent idempotent ⦃ (result : model.tool.ToolAnnotations) =>
      result = { self with idempotent_hint := some idempotent } ⦄ :=
  rmcp.model.tool.ToolAnnotations.idempotent_spec self idempotent

/--
info: 'Theorems.tool.ToolAnnotations.idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.idempotent

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::open_world`** (L07)

`self` with `open_world_hint := Some(open_world)`, every other field unchanged (lines
143–148). No premise. -/
theorem _root_.Theorems.tool.ToolAnnotations.open_world
    (self : model.tool.ToolAnnotations) (open_world : Bool) :
    self.open_world open_world ⦃ (result : model.tool.ToolAnnotations) =>
      result = { self with open_world_hint := some open_world } ⦄ :=
  rmcp.model.tool.ToolAnnotations.open_world_spec self open_world

/--
info: 'Theorems.tool.ToolAnnotations.open_world' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.open_world

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::is_destructive`** (L08)

The destructive hint if set, otherwise `true` (lines 150–153:
`self.destructive_hint.unwrap_or(true)`; field doc "Default: true", line 70). Neither
`read_only_hint` nor any other field plays a role, so a read-only tool without a destructive hint
reports destructive (R1, bug H26, low severity, decision LS2; field doc caveat, line 68). No
premise. -/
theorem _root_.Theorems.tool.ToolAnnotations.is_destructive (self : model.tool.ToolAnnotations) :
    self.is_destructive ⦃ (result : Bool) => result = self.destructive_hint.getD true ⦄ :=
  rmcp.model.tool.ToolAnnotations.is_destructive_spec self

/--
info: 'Theorems.tool.ToolAnnotations.is_destructive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.is_destructive

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::is_idempotent`** (L09)

The idempotent hint if set, otherwise `false` (lines 155–158:
`self.idempotent_hint.unwrap_or(false)`; field doc "Default: false.", line 80). Neither
`read_only_hint` nor any other field plays a role, so a read-only tool without an idempotent hint
reports not idempotent (R2, recorded behaviour, decision LS2; field doc caveat, line 78). No
premise. -/
theorem _root_.Theorems.tool.ToolAnnotations.is_idempotent (self : model.tool.ToolAnnotations) :
    self.is_idempotent ⦃ (result : Bool) => result = self.idempotent_hint.getD false ⦄ :=
  rmcp.model.tool.ToolAnnotations.is_idempotent_spec self

/--
info: 'Theorems.tool.ToolAnnotations.is_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.is_idempotent

/-- **L05 then L08**: after `destructive(b)`, `is_destructive` returns `b`, whatever the other
hints (lines 131–136, 151–153). -/
theorem _root_.Theorems.tool.ToolAnnotations.is_destructive_destructive
    (self : model.tool.ToolAnnotations) (b : Bool) :
    (do
      let a ← self.destructive b
      a.is_destructive) ⦃ (result : Bool) => result = b ⦄ :=
  rmcp.model.tool.ToolAnnotations.is_destructive_destructive self b

/--
info: 'Theorems.tool.ToolAnnotations.is_destructive_destructive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.is_destructive_destructive

/-- **L06 then L09**: after `idempotent(b)`, `is_idempotent` returns `b`, whatever the other
hints (lines 137–142, 156–158). -/
theorem _root_.Theorems.tool.ToolAnnotations.is_idempotent_idempotent
    (self : model.tool.ToolAnnotations) (b : Bool) :
    (do
      let a ← self.idempotent b
      a.is_idempotent) ⦃ (result : Bool) => result = b ⦄ :=
  rmcp.model.tool.ToolAnnotations.is_idempotent_idempotent self b

/--
info: 'Theorems.tool.ToolAnnotations.is_idempotent_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.is_idempotent_idempotent

/-! ### Compositions on concrete inputs (L08, L09 boundary cases)

Each is the Rust expression in its docstring, stated in the triple form of a composition (as
`rmcp.model.task.CreateTaskResult.is_task_result_type_new`), not as a concrete vector: Aeneas'
`Result` is an `@[irreducible]` interaction tree whose `bind` (`ITree.bind`) does not reduce by
unfolding, and `Result Bool` has no `DecidableEq`, so the `rfl`/`decide +kernel` form of the
concrete-vector rule (`formal/CONTRIBUTING.md`, "Concrete vectors") cannot be met here. They are
stated and proved as compositions, from the spec theorems above, with kernel-checked tactics only
(no native-code tactic). -/

/-- `ToolAnnotations::new().is_destructive()` is `true` (no hint: the default, line 152;
`new` lines 95–97 with the derived `Default`, line 50). -/
theorem _root_.Theorems.tool.ToolAnnotations.is_destructive_new :
    (do
      let a ← new
      a.is_destructive) ⦃ (result : Bool) => result = true ⦄ :=
  rmcp.model.tool.ToolAnnotations.is_destructive_new

/--
info: 'Theorems.tool.ToolAnnotations.is_destructive_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.is_destructive_new

/-- `ToolAnnotations::new().is_idempotent()` is `false` (no hint: the default, line 157;
`new` lines 95–97 with the derived `Default`, line 50). -/
theorem _root_.Theorems.tool.ToolAnnotations.is_idempotent_new :
    (do
      let a ← new
      a.is_idempotent) ⦃ (result : Bool) => result = false ⦄ :=
  rmcp.model.tool.ToolAnnotations.is_idempotent_new

/--
info: 'Theorems.tool.ToolAnnotations.is_idempotent_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.is_idempotent_new

/-- `ToolAnnotations::new().read_only(true).is_destructive()` is `true`: a read-only tool without a
destructive hint reports destructive (R1, bug H26, low severity, decision LS2; `new` lines 95–97
with the derived `Default`, line 50; `read_only` lines 125–130; `is_destructive` lines 151–153). -/
theorem _root_.Theorems.tool.ToolAnnotations.is_destructive_read_only_new :
    (do
      let a ← new
      let a ← a.read_only true
      a.is_destructive) ⦃ (result : Bool) => result = true ⦄ :=
  rmcp.model.tool.ToolAnnotations.is_destructive_read_only_new

/--
info: 'Theorems.tool.ToolAnnotations.is_destructive_read_only_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.is_destructive_read_only_new

/-- `ToolAnnotations::new().read_only(true).is_idempotent()` is `false`: a read-only tool without an
idempotent hint reports not idempotent (R2, recorded behaviour, decision LS2; `new` lines 95–97
with the derived `Default`, line 50; `read_only` lines 125–130; `is_idempotent` lines 156–158). -/
theorem _root_.Theorems.tool.ToolAnnotations.is_idempotent_read_only_new :
    (do
      let a ← new
      let a ← a.read_only true
      a.is_idempotent) ⦃ (result : Bool) => result = false ⦄ :=
  rmcp.model.tool.ToolAnnotations.is_idempotent_read_only_new

/--
info: 'Theorems.tool.ToolAnnotations.is_idempotent_read_only_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.is_idempotent_read_only_new

/-- `ToolAnnotations::new().read_only(true).destructive(false).is_destructive()` is `false` (an
explicit hint wins over the default, line 152; `new` lines 95–97 with the derived `Default`, line
50; `read_only` lines 125–130; `destructive` lines 131–136). -/
theorem _root_.Theorems.tool.ToolAnnotations.is_destructive_destructive_read_only_new :
    (do
      let a ← new
      let a ← a.read_only true
      let a ← a.destructive false
      a.is_destructive) ⦃ (result : Bool) => result = false ⦄ :=
  rmcp.model.tool.ToolAnnotations.is_destructive_destructive_read_only_new

/--
info: 'Theorems.tool.ToolAnnotations.is_destructive_destructive_read_only_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.is_destructive_destructive_read_only_new

/-- `ToolAnnotations::new().idempotent(true).is_idempotent()` is `true` (an explicit hint wins over
the default, line 157; `new` lines 95–97 with the derived `Default`, line 50; `idempotent` lines
137–142). -/
theorem _root_.Theorems.tool.ToolAnnotations.is_idempotent_idempotent_new :
    (do
      let a ← new
      let a ← a.idempotent true
      a.is_idempotent) ⦃ (result : Bool) => result = true ⦄ :=
  rmcp.model.tool.ToolAnnotations.is_idempotent_idempotent_new

/--
info: 'Theorems.tool.ToolAnnotations.is_idempotent_idempotent_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ToolAnnotations.is_idempotent_idempotent_new

end rmcp.model.tool.ToolAnnotations

namespace rmcp.model.tool.Tool

/-! ## L10–L18: `Tool` (upstream lines 161–259) -/

/-- **Spec theorem for `rmcp::model::tool::Tool::new`** (L10)

Exactly the struct of lines 169–178: `name`, `description` (wrapped in `Some`) and `input_schema`
are the results of the caller's three `into` conversions (evaluated in this order, lines 170,
172, 173); `title`, `output_schema`, `annotations`, `icons`, `meta` are `None`. Premise: caller
code (each conversion returns the named value). -/
theorem _root_.Theorems.tool.Tool.new {N D S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoDCowStaticStrStringInst : core.convert.Into D (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : D) (input_schema : S)
    (name_cow description_cow : alloc.borrow.Cow Str String)
    (input_schema_arc : alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value))
    (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = ok name_cow)
    (h_description_into :
      coreconvertIntoDCowStaticStrStringInst.into description = ok description_cow)
    (h_input_schema_into :
      coreconvertIntoSArcMapStringValueInst.into input_schema = ok input_schema_arc) :
    new coreconvertIntoNCowStaticStrStringInst coreconvertIntoDCowStaticStrStringInst
        coreconvertIntoSArcMapStringValueInst «name» description input_schema ⦃
      (result : model.tool.Tool) =>
      result =
        { «name» := name_cow, title := none, description := some description_cow,
          input_schema := input_schema_arc, output_schema := none, annotations := none,
          icons := none, «meta» := none } ⦄ :=
  rmcp.model.tool.Tool.new_spec coreconvertIntoNCowStaticStrStringInst
    coreconvertIntoDCowStaticStrStringInst coreconvertIntoSArcMapStringValueInst «name» description
    input_schema name_cow description_cow input_schema_arc h_name_into h_description_into
    h_input_schema_into

/--
info: 'Theorems.tool.Tool.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.new

/-- **L10 failure companion (`name`)**: if the conversion of `name` fails, `new` fails with the
same error (line 170 is evaluated first; the other conversions are not run). -/
theorem _root_.Theorems.tool.Tool.new_fail_name {N D S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoDCowStaticStrStringInst : core.convert.Into D (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : D) (input_schema : S) (e : Error)
    (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = fail e) :
    new coreconvertIntoNCowStaticStrStringInst coreconvertIntoDCowStaticStrStringInst
        coreconvertIntoSArcMapStringValueInst «name» description input_schema = fail e :=
  rmcp.model.tool.Tool.new_fail_name coreconvertIntoNCowStaticStrStringInst
    coreconvertIntoDCowStaticStrStringInst coreconvertIntoSArcMapStringValueInst «name» description
    input_schema e h_name_into

/--
info: 'Theorems.tool.Tool.new_fail_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.new_fail_name

/-- **L10 failure companion (`description`)**: if `name` converts and the conversion of
`description` fails, `new` fails with that error (line 172 after line 170; `input_schema` is
not converted). -/
theorem _root_.Theorems.tool.Tool.new_fail_description {N D S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoDCowStaticStrStringInst : core.convert.Into D (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : D) (input_schema : S)
    (name_cow : alloc.borrow.Cow Str String) (e : Error)
    (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = ok name_cow)
    (h_description_into : coreconvertIntoDCowStaticStrStringInst.into description = fail e) :
    new coreconvertIntoNCowStaticStrStringInst coreconvertIntoDCowStaticStrStringInst
        coreconvertIntoSArcMapStringValueInst «name» description input_schema = fail e :=
  rmcp.model.tool.Tool.new_fail_description coreconvertIntoNCowStaticStrStringInst
    coreconvertIntoDCowStaticStrStringInst coreconvertIntoSArcMapStringValueInst «name» description
    input_schema name_cow e h_name_into h_description_into

/--
info: 'Theorems.tool.Tool.new_fail_description' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.new_fail_description

/-- **L10 failure companion (`input_schema`)**: if `name` and `description` convert and the
conversion of `input_schema` fails, `new` fails with that error (line 173, last). -/
theorem _root_.Theorems.tool.Tool.new_fail_input_schema {N D S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoDCowStaticStrStringInst : core.convert.Into D (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : D) (input_schema : S)
    (name_cow description_cow : alloc.borrow.Cow Str String) (e : Error)
    (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = ok name_cow)
    (h_description_into :
      coreconvertIntoDCowStaticStrStringInst.into description = ok description_cow)
    (h_input_schema_into : coreconvertIntoSArcMapStringValueInst.into input_schema = fail e) :
    new coreconvertIntoNCowStaticStrStringInst coreconvertIntoDCowStaticStrStringInst
        coreconvertIntoSArcMapStringValueInst «name» description input_schema = fail e :=
  rmcp.model.tool.Tool.new_fail_input_schema coreconvertIntoNCowStaticStrStringInst
    coreconvertIntoDCowStaticStrStringInst coreconvertIntoSArcMapStringValueInst «name» description
    input_schema name_cow description_cow e h_name_into h_description_into h_input_schema_into

/--
info: 'Theorems.tool.Tool.new_fail_input_schema' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.new_fail_input_schema

/-- **Spec theorem for `rmcp::model::tool::Tool::new_with_raw`** (L11)

Exactly the struct of lines 191–200: `name` and `input_schema` are the results of the caller's
two `into` conversions (in this order, lines 192, 195), `description` is the argument unchanged
(line 194), and `title`, `output_schema`, `annotations`, `icons`, `meta` are `None`. The doc
(line 181) says "(no description)", but the given description is stored (R4, recorded behaviour,
decision LS2). Premise: caller code. -/
theorem _root_.Theorems.tool.Tool.new_with_raw {N S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : Option (alloc.borrow.Cow Str String)) (input_schema : S)
    (name_cow : alloc.borrow.Cow Str String)
    (input_schema_arc : alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value))
    (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = ok name_cow)
    (h_input_schema_into :
      coreconvertIntoSArcMapStringValueInst.into input_schema = ok input_schema_arc) :
    new_with_raw coreconvertIntoNCowStaticStrStringInst coreconvertIntoSArcMapStringValueInst
        «name» description input_schema ⦃ (result : model.tool.Tool) =>
      result =
        { «name» := name_cow, title := none, description := description,
          input_schema := input_schema_arc, output_schema := none, annotations := none,
          icons := none, «meta» := none } ⦄ :=
  rmcp.model.tool.Tool.new_with_raw_spec coreconvertIntoNCowStaticStrStringInst
    coreconvertIntoSArcMapStringValueInst «name» description input_schema name_cow input_schema_arc
    h_name_into h_input_schema_into

/--
info: 'Theorems.tool.Tool.new_with_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.new_with_raw

/-- **L11 failure companion (`name`)**: if the conversion of `name` fails, `new_with_raw` fails
with the same error (line 192 first; `input_schema` is not converted). -/
theorem _root_.Theorems.tool.Tool.new_with_raw_fail_name {N S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : Option (alloc.borrow.Cow Str String)) (input_schema : S)
    (e : Error) (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = fail e) :
    new_with_raw coreconvertIntoNCowStaticStrStringInst coreconvertIntoSArcMapStringValueInst
        «name» description input_schema = fail e :=
  rmcp.model.tool.Tool.new_with_raw_fail_name coreconvertIntoNCowStaticStrStringInst
    coreconvertIntoSArcMapStringValueInst «name» description input_schema e h_name_into

/--
info: 'Theorems.tool.Tool.new_with_raw_fail_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.new_with_raw_fail_name

/-- **L11 failure companion (`input_schema`)**: if `name` converts and the conversion of
`input_schema` fails, `new_with_raw` fails with that error (line 195, last). -/
theorem _root_.Theorems.tool.Tool.new_with_raw_fail_input_schema {N S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : Option (alloc.borrow.Cow Str String)) (input_schema : S)
    (name_cow : alloc.borrow.Cow Str String) (e : Error)
    (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = ok name_cow)
    (h_input_schema_into : coreconvertIntoSArcMapStringValueInst.into input_schema = fail e) :
    new_with_raw coreconvertIntoNCowStaticStrStringInst coreconvertIntoSArcMapStringValueInst
        «name» description input_schema = fail e :=
  rmcp.model.tool.Tool.new_with_raw_fail_input_schema coreconvertIntoNCowStaticStrStringInst
    coreconvertIntoSArcMapStringValueInst «name» description input_schema name_cow e h_name_into
    h_input_schema_into

/--
info: 'Theorems.tool.Tool.new_with_raw_fail_input_schema' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.new_with_raw_fail_input_schema

/-- **Spec theorem for `rmcp::model::tool::Tool::with_title`** (L12)

`self` with `title := Some(title.into())`, every other field unchanged (lines 204–207). Premise:
caller code. -/
theorem _root_.Theorems.tool.Tool.with_title {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.tool.Tool) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃ (result : model.tool.Tool) =>
      result = { self with title := some title_string } ⦄ :=
  rmcp.model.tool.Tool.with_title_spec coreconvertIntoT0StringInst self title title_string
    h_title_into

/--
info: 'Theorems.tool.Tool.with_title' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.with_title

/-- **L12 failure companion**: if the caller's conversion fails, `with_title` fails with the same
error (line 205, the only fallible step). -/
theorem _root_.Theorems.tool.Tool.with_title_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.tool.Tool) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e :=
  rmcp.model.tool.Tool.with_title_fail coreconvertIntoT0StringInst self title e h_title_into

/--
info: 'Theorems.tool.Tool.with_title_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.with_title_fail

/-- **Spec theorem for `rmcp::model::tool::Tool::with_raw_output_schema`** (L13)

`self` with `output_schema := Some(output_schema)`, every other field unchanged (lines 210–213).
The drop of the replaced schema is not modelled (stated exception). No premise. -/
theorem _root_.Theorems.tool.Tool.with_raw_output_schema (self : model.tool.Tool)
    (output_schema : alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)) :
    self.with_raw_output_schema output_schema ⦃ (result : model.tool.Tool) =>
      result = { self with output_schema := some output_schema } ⦄ :=
  rmcp.model.tool.Tool.with_raw_output_schema_spec self output_schema

/--
info: 'Theorems.tool.Tool.with_raw_output_schema' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.with_raw_output_schema

/-- **Spec theorem for `rmcp::model::tool::Tool::with_annotations`** (L14)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 216–219).
No premise. -/
theorem _root_.Theorems.tool.Tool.with_annotations (self : model.tool.Tool)
    (annotations : model.tool.ToolAnnotations) :
    self.with_annotations annotations ⦃ (result : model.tool.Tool) =>
      result = { self with annotations := some annotations } ⦄ :=
  rmcp.model.tool.Tool.with_annotations_spec self annotations

/--
info: 'Theorems.tool.Tool.with_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.with_annotations

/-- **Spec theorem for `rmcp::model::tool::Tool::with_icons`** (L15)

`self` with `icons := Some(icons)`, every other field unchanged (lines 222–225). No premise. -/
theorem _root_.Theorems.tool.Tool.with_icons
    (self : model.tool.Tool) (icons : alloc.vec.Vec model.Icon) :
    self.with_icons icons ⦃ (result : model.tool.Tool) =>
      result = { self with icons := some icons } ⦄ :=
  rmcp.model.tool.Tool.with_icons_spec self icons

/--
info: 'Theorems.tool.Tool.with_icons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.with_icons

/-- **Spec theorem for `rmcp::model::tool::Tool::with_meta`** (L16)

`self` with `meta := Some(meta)`, every other field unchanged (lines 228–231). The drop of the
replaced `MetaObject` is not modelled (stated exception). No premise. -/
theorem _root_.Theorems.tool.Tool.with_meta
    (self : model.tool.Tool) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.tool.Tool) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.tool.Tool.with_meta_spec self «meta»

/--
info: 'Theorems.tool.Tool.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.with_meta

/-- **Spec theorem for `rmcp::model::tool::Tool::annotate`** (L17)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 233–238:
`Tool { annotations: Some(annotations), ..self }`), as L14. No premise. -/
theorem _root_.Theorems.tool.Tool.annotate
    (self : model.tool.Tool) (annotations : model.tool.ToolAnnotations) :
    self.annotate annotations ⦃ (result : model.tool.Tool) =>
      result = { self with annotations := some annotations } ⦄ :=
  rmcp.model.tool.Tool.annotate_spec self annotations

/--
info: 'Theorems.tool.Tool.annotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.annotate

/-- **L17 = L14**: for every `self` and `annotations`, `annotate` and `with_annotations` give the
same `Result` (lines 233–238 and 216–219 both set exactly `annotations` to `Some(annotations)`). -/
theorem _root_.Theorems.tool.Tool.annotate_eq_with_annotations (self : model.tool.Tool)
    (annotations : model.tool.ToolAnnotations) :
    self.annotate annotations = self.with_annotations annotations :=
  rmcp.model.tool.Tool.annotate_eq_with_annotations self annotations

/--
info: 'Theorems.tool.Tool.annotate_eq_with_annotations' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.annotate_eq_with_annotations

/-- **Spec theorem for `rmcp::model::tool::Tool::schema_as_json_value`** (L18)

`Value::Object` of the map behind `input_schema` (lines 255–258:
`Value::Object(self.input_schema.as_ref().clone())`; patch 11 routes the constructor through
`prim::object_value`). Given the models of `AsRef for Arc` (the shared value), `Clone for
Map<String, Value>` (an equal map; the deep copy is not modelled) and `object_value` (the
constructor). No premise. -/
theorem _root_.Theorems.tool.Tool.schema_as_json_value (self : model.tool.Tool) :
    self.schema_as_json_value ⦃ (result : serde_json.value.Value) =>
      result = .Object self.input_schema.data ⦄ :=
  rmcp.model.tool.Tool.schema_as_json_value_spec self

/--
info: 'Theorems.tool.Tool.schema_as_json_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.Tool.schema_as_json_value

end rmcp.model.tool.Tool
