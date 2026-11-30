/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs

@[expose] public section

/-!
# Spec theorems for the tool model (L01–L18)

The `ToolAnnotations` constructors and builders (L01–L07: `new`, `from_raw`, `with_title`,
`read_only`, `destructive`, `idempotent`, `open_world`) and getters (L08 `is_destructive`, L09
`is_idempotent`), the `Tool` constructors (L10 `new`, L11 `new_with_raw`) with the failure
companions of their caller `Into` conversions, the `Tool` builders (L12–L17) and
`schema_as_json_value` (L18), then the compositions of the getters with the builders, also on
concrete inputs. Statements as signed off on 2026-11-30 (decision LS1); restated in
`formal/specs/Specs/Model/Tool.lean`. Proved by unfolding (L18 with the patch-11 models of
`AsRef for Arc`, `Clone for Map<String, Value>` and `prim::object_value`); the compositions follow
from the spec theorems by `step`.

Source: "crates/rmcp/src/model/tool.rs", lines 94–259 at upstream `7caec76` (L01–L17
unmodified; L18 through translation patch 11, which moves no line of the targets). The
per-function lines in the theorem docstrings are upstream lines.
-/

open Aeneas Aeneas.Std Result

namespace rmcp.model.tool.ToolAnnotations

/-! ## L01–L09: `ToolAnnotations` (upstream lines 94–159) -/

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::new`** (L01)

`Self::default()` (lines 95–97): the derived `Default` (line 50) sets each `Option` field to
`None` (`Option::default`). No premise. -/
@[step]
theorem new_spec :
    new ⦃ (result : model.tool.ToolAnnotations) =>
      result =
        { title := none, read_only_hint := none, destructive_hint := none,
          idempotent_hint := none, open_world_hint := none } ⦄ := by
  simp only [new, Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::from_raw`** (L02)

Exactly the five arguments, each in its field (lines 100–114). No premise. -/
@[step]
theorem from_raw_spec (title : Option String) (read_only_hint destructive_hint idempotent_hint
      open_world_hint : Option Bool) :
    from_raw title read_only_hint destructive_hint idempotent_hint open_world_hint ⦃
      (result : model.tool.ToolAnnotations) =>
      result =
        { title := title, read_only_hint := read_only_hint,
          destructive_hint := destructive_hint, idempotent_hint := idempotent_hint,
          open_world_hint := open_world_hint } ⦄ := by
  simp only [from_raw, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::with_title`** (L03)

`title := Some(title.into())` and every hint `None` (lines 116–124: `..Self::default()`, the
derived `Default`, line 50). A constructor, not a builder: it takes no `self` (R3, recorded
behaviour, decision LS2). Premise: caller code (the conversion returns `title_string`). -/
@[step]
theorem with_title_spec {T : Type} (coreconvertIntoTStringInst : core.convert.Into T String)
    (title : T) (title_string : String)
    (h_title_into : coreconvertIntoTStringInst.into title = ok title_string) :
    with_title coreconvertIntoTStringInst title ⦃ (result : model.tool.ToolAnnotations) =>
      result =
        { title := some title_string, read_only_hint := none, destructive_hint := none,
          idempotent_hint := none, open_world_hint := none } ⦄ := by
  simp only [with_title, h_title_into, Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, bind_ok, WP.spec_ok]

/-- **L03 failure companion**: if the caller's conversion fails, `with_title` fails with the
same error (line 121, the only fallible step). -/
theorem with_title_fail {T : Type} (coreconvertIntoTStringInst : core.convert.Into T String)
    (title : T) (e : Error) (h_title_into : coreconvertIntoTStringInst.into title = fail e) :
    with_title coreconvertIntoTStringInst title = fail e := by
  simp only [with_title, h_title_into, bind_fail]

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::read_only`** (L04)

`self` with `read_only_hint := Some(read_only)`, every other field unchanged (lines 125–130:
`..self`). No premise. -/
@[step]
theorem read_only_spec (self : model.tool.ToolAnnotations) (read_only : Bool) :
    self.read_only read_only ⦃ (result : model.tool.ToolAnnotations) =>
      result = { self with read_only_hint := some read_only } ⦄ := by
  simp only [rmcp.model.tool.ToolAnnotations.read_only, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::destructive`** (L05)

`self` with `destructive_hint := Some(destructive)`, every other field unchanged (lines
131–136). No premise. -/
@[step]
theorem destructive_spec (self : model.tool.ToolAnnotations) (destructive : Bool) :
    self.destructive destructive ⦃ (result : model.tool.ToolAnnotations) =>
      result = { self with destructive_hint := some destructive } ⦄ := by
  simp only [rmcp.model.tool.ToolAnnotations.destructive, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::idempotent`** (L06)

`self` with `idempotent_hint := Some(idempotent)`, every other field unchanged (lines
137–142). No premise. -/
@[step]
theorem idempotent_spec (self : model.tool.ToolAnnotations) (idempotent : Bool) :
    self.idempotent idempotent ⦃ (result : model.tool.ToolAnnotations) =>
      result = { self with idempotent_hint := some idempotent } ⦄ := by
  simp only [rmcp.model.tool.ToolAnnotations.idempotent, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::open_world`** (L07)

`self` with `open_world_hint := Some(open_world)`, every other field unchanged (lines
143–148). No premise. -/
@[step]
theorem open_world_spec (self : model.tool.ToolAnnotations) (open_world : Bool) :
    self.open_world open_world ⦃ (result : model.tool.ToolAnnotations) =>
      result = { self with open_world_hint := some open_world } ⦄ := by
  simp only [rmcp.model.tool.ToolAnnotations.open_world, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::is_destructive`** (L08)

The destructive hint if set, otherwise `true` (lines 150–153:
`self.destructive_hint.unwrap_or(true)`; field doc "Default: true", line 70). Neither
`read_only_hint` nor any other field plays a role, so a read-only tool without a destructive hint
reports destructive (R1, bug H26, low severity, decision LS2; field doc caveat, line 68). No
premise. -/
@[step]
theorem is_destructive_spec (self : model.tool.ToolAnnotations) :
    self.is_destructive ⦃ (result : Bool) => result = self.destructive_hint.getD true ⦄ := by
  cases h : self.destructive_hint <;>
    simp only [is_destructive, h, core.option.Option.unwrap_or, Option.getD_none,
      Option.getD_some, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::ToolAnnotations::is_idempotent`** (L09)

The idempotent hint if set, otherwise `false` (lines 155–158:
`self.idempotent_hint.unwrap_or(false)`; field doc "Default: false.", line 80). Neither
`read_only_hint` nor any other field plays a role, so a read-only tool without an idempotent hint
reports not idempotent (R2, recorded behaviour, decision LS2; field doc caveat, line 78). No
premise. -/
@[step]
theorem is_idempotent_spec (self : model.tool.ToolAnnotations) :
    self.is_idempotent ⦃ (result : Bool) => result = self.idempotent_hint.getD false ⦄ := by
  cases h : self.idempotent_hint <;>
    simp only [is_idempotent, h, core.option.Option.unwrap_or, Option.getD_none,
      Option.getD_some, WP.spec_ok]

/-- **L05 then L08**: after `destructive(b)`, `is_destructive` returns `b`, whatever the other
hints (lines 131–136, 151–153). -/
theorem is_destructive_destructive (self : model.tool.ToolAnnotations) (b : Bool) :
    (do
      let a ← self.destructive b
      a.is_destructive) ⦃ (result : Bool) => result = b ⦄ := by
  step with destructive_spec as ⟨a, ha⟩
  step with is_destructive_spec as ⟨r, hr⟩
  simp only [hr, ha, Option.getD_some]

/-- **L06 then L09**: after `idempotent(b)`, `is_idempotent` returns `b`, whatever the other
hints (lines 137–142, 156–158). -/
theorem is_idempotent_idempotent (self : model.tool.ToolAnnotations) (b : Bool) :
    (do
      let a ← self.idempotent b
      a.is_idempotent) ⦃ (result : Bool) => result = b ⦄ := by
  step with idempotent_spec as ⟨a, ha⟩
  step with is_idempotent_spec as ⟨r, hr⟩
  simp only [hr, ha, Option.getD_some]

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
theorem is_destructive_new :
    (do
      let a ← new
      a.is_destructive) ⦃ (result : Bool) => result = true ⦄ := by
  step with new_spec as ⟨a, ha⟩
  step with is_destructive_spec as ⟨r, hr⟩
  simp only [hr, ha, Option.getD_none]

/-- `ToolAnnotations::new().is_idempotent()` is `false` (no hint: the default, line 157;
`new` lines 95–97 with the derived `Default`, line 50). -/
theorem is_idempotent_new :
    (do
      let a ← new
      a.is_idempotent) ⦃ (result : Bool) => result = false ⦄ := by
  step with new_spec as ⟨a, ha⟩
  step with is_idempotent_spec as ⟨r, hr⟩
  simp only [hr, ha, Option.getD_none]

/-- `ToolAnnotations::new().read_only(true).is_destructive()` is `true`: a read-only tool without a
destructive hint reports destructive (R1, bug H26, low severity, decision LS2; `new` lines 95–97
with the derived `Default`, line 50; `read_only` lines 125–130; `is_destructive` lines 151–153). -/
theorem is_destructive_read_only_new :
    (do
      let a ← new
      let a ← a.read_only true
      a.is_destructive) ⦃ (result : Bool) => result = true ⦄ := by
  step with new_spec as ⟨a, ha⟩
  step with read_only_spec as ⟨a', ha'⟩
  step with is_destructive_spec as ⟨r, hr⟩
  simp only [hr, ha', ha, Option.getD_none]

/-- `ToolAnnotations::new().read_only(true).is_idempotent()` is `false`: a read-only tool without an
idempotent hint reports not idempotent (R2, recorded behaviour, decision LS2; `new` lines 95–97
with the derived `Default`, line 50; `read_only` lines 125–130; `is_idempotent` lines 156–158). -/
theorem is_idempotent_read_only_new :
    (do
      let a ← new
      let a ← a.read_only true
      a.is_idempotent) ⦃ (result : Bool) => result = false ⦄ := by
  step with new_spec as ⟨a, ha⟩
  step with read_only_spec as ⟨a', ha'⟩
  step with is_idempotent_spec as ⟨r, hr⟩
  simp only [hr, ha', ha, Option.getD_none]

/-- `ToolAnnotations::new().read_only(true).destructive(false).is_destructive()` is `false` (an
explicit hint wins over the default, line 152; `new` lines 95–97 with the derived `Default`, line
50; `read_only` lines 125–130; `destructive` lines 131–136). -/
theorem is_destructive_destructive_read_only_new :
    (do
      let a ← new
      let a ← a.read_only true
      let a ← a.destructive false
      a.is_destructive) ⦃ (result : Bool) => result = false ⦄ := by
  step with new_spec as ⟨a, ha⟩
  step with read_only_spec as ⟨a', ha'⟩
  step with destructive_spec as ⟨a'', ha''⟩
  step with is_destructive_spec as ⟨r, hr⟩
  simp only [hr, ha'', Option.getD_some]

/-- `ToolAnnotations::new().idempotent(true).is_idempotent()` is `true` (an explicit hint wins over
the default, line 157; `new` lines 95–97 with the derived `Default`, line 50; `idempotent` lines
137–142). -/
theorem is_idempotent_idempotent_new :
    (do
      let a ← new
      let a ← a.idempotent true
      a.is_idempotent) ⦃ (result : Bool) => result = true ⦄ := by
  step with new_spec as ⟨a, ha⟩
  step with idempotent_spec as ⟨a', ha'⟩
  step with is_idempotent_spec as ⟨r, hr⟩
  simp only [hr, ha', Option.getD_some]

end rmcp.model.tool.ToolAnnotations

namespace rmcp.model.tool.Tool

/-! ## L10–L18: `Tool` (upstream lines 161–259) -/

/-- **Spec theorem for `rmcp::model::tool::Tool::new`** (L10)

Exactly the struct of lines 169–178: `name`, `description` (wrapped in `Some`) and `input_schema`
are the results of the caller's three `into` conversions (evaluated in this order, lines 170,
172, 173); `title`, `output_schema`, `annotations`, `icons`, `meta` are `None`. Premise: caller
code (each conversion returns the named value). -/
@[step]
theorem new_spec {N D S : Type}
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
          icons := none, «meta» := none } ⦄ := by
  simp only [new, h_name_into, h_description_into, h_input_schema_into, bind_ok, WP.spec_ok]

/-- **L10 failure companion (`name`)**: if the conversion of `name` fails, `new` fails with the
same error (line 170 is evaluated first; the other conversions are not run). -/
theorem new_fail_name {N D S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoDCowStaticStrStringInst : core.convert.Into D (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : D) (input_schema : S) (e : Error)
    (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = fail e) :
    new coreconvertIntoNCowStaticStrStringInst coreconvertIntoDCowStaticStrStringInst
        coreconvertIntoSArcMapStringValueInst «name» description input_schema = fail e := by
  simp only [new, h_name_into, bind_fail]

/-- **L10 failure companion (`description`)**: if `name` converts and the conversion of
`description` fails, `new` fails with that error (line 172 after line 170; `input_schema` is
not converted). -/
theorem new_fail_description {N D S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoDCowStaticStrStringInst : core.convert.Into D (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : D) (input_schema : S)
    (name_cow : alloc.borrow.Cow Str String) (e : Error)
    (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = ok name_cow)
    (h_description_into : coreconvertIntoDCowStaticStrStringInst.into description = fail e) :
    new coreconvertIntoNCowStaticStrStringInst coreconvertIntoDCowStaticStrStringInst
        coreconvertIntoSArcMapStringValueInst «name» description input_schema = fail e := by
  simp only [new, h_name_into, h_description_into, bind_ok, bind_fail]

/-- **L10 failure companion (`input_schema`)**: if `name` and `description` convert and the
conversion of `input_schema` fails, `new` fails with that error (line 173, last). -/
theorem new_fail_input_schema {N D S : Type}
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
        coreconvertIntoSArcMapStringValueInst «name» description input_schema = fail e := by
  simp only [new, h_name_into, h_description_into, h_input_schema_into, bind_ok, bind_fail]

/-- **Spec theorem for `rmcp::model::tool::Tool::new_with_raw`** (L11)

Exactly the struct of lines 191–200: `name` and `input_schema` are the results of the caller's
two `into` conversions (in this order, lines 192, 195), `description` is the argument unchanged
(line 194), and `title`, `output_schema`, `annotations`, `icons`, `meta` are `None`. The doc
(line 181) says "(no description)", but the given description is stored (R4, recorded behaviour,
decision LS2). Premise: caller code. -/
@[step]
theorem new_with_raw_spec {N S : Type}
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
          icons := none, «meta» := none } ⦄ := by
  simp only [new_with_raw, h_name_into, h_input_schema_into, bind_ok, WP.spec_ok]

/-- **L11 failure companion (`name`)**: if the conversion of `name` fails, `new_with_raw` fails
with the same error (line 192 first; `input_schema` is not converted). -/
theorem new_with_raw_fail_name {N S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : Option (alloc.borrow.Cow Str String)) (input_schema : S)
    (e : Error) (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = fail e) :
    new_with_raw coreconvertIntoNCowStaticStrStringInst coreconvertIntoSArcMapStringValueInst
        «name» description input_schema = fail e := by
  simp only [new_with_raw, h_name_into, bind_fail]

/-- **L11 failure companion (`input_schema`)**: if `name` converts and the conversion of
`input_schema` fails, `new_with_raw` fails with that error (line 195, last). -/
theorem new_with_raw_fail_input_schema {N S : Type}
    (coreconvertIntoNCowStaticStrStringInst : core.convert.Into N (alloc.borrow.Cow Str String))
    (coreconvertIntoSArcMapStringValueInst :
      core.convert.Into S (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)))
    («name» : N) (description : Option (alloc.borrow.Cow Str String)) (input_schema : S)
    (name_cow : alloc.borrow.Cow Str String) (e : Error)
    (h_name_into : coreconvertIntoNCowStaticStrStringInst.into «name» = ok name_cow)
    (h_input_schema_into : coreconvertIntoSArcMapStringValueInst.into input_schema = fail e) :
    new_with_raw coreconvertIntoNCowStaticStrStringInst coreconvertIntoSArcMapStringValueInst
        «name» description input_schema = fail e := by
  simp only [new_with_raw, h_name_into, h_input_schema_into, bind_ok, bind_fail]

/-- **Spec theorem for `rmcp::model::tool::Tool::with_title`** (L12)

`self` with `title := Some(title.into())`, every other field unchanged (lines 204–207). Premise:
caller code. -/
@[step]
theorem with_title_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.tool.Tool) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃ (result : model.tool.Tool) =>
      result = { self with title := some title_string } ⦄ := by
  simp only [with_title, h_title_into, bind_ok, WP.spec_ok]

/-- **L12 failure companion**: if the caller's conversion fails, `with_title` fails with the same
error (line 205, the only fallible step). -/
theorem with_title_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.tool.Tool) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e := by
  simp only [with_title, h_title_into, bind_fail]

/-- **Spec theorem for `rmcp::model::tool::Tool::with_raw_output_schema`** (L13)

`self` with `output_schema := Some(output_schema)`, every other field unchanged (lines 210–213).
The drop of the replaced schema is not modelled (stated exception). No premise. -/
@[step]
theorem with_raw_output_schema_spec (self : model.tool.Tool)
    (output_schema : alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value)) :
    self.with_raw_output_schema output_schema ⦃ (result : model.tool.Tool) =>
      result = { self with output_schema := some output_schema } ⦄ := by
  simp only [with_raw_output_schema, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::Tool::with_annotations`** (L14)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 216–219).
No premise. -/
@[step]
theorem with_annotations_spec (self : model.tool.Tool)
    (annotations : model.tool.ToolAnnotations) :
    self.with_annotations annotations ⦃ (result : model.tool.Tool) =>
      result = { self with annotations := some annotations } ⦄ := by
  simp only [with_annotations, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::Tool::with_icons`** (L15)

`self` with `icons := Some(icons)`, every other field unchanged (lines 222–225). No premise. -/
@[step]
theorem with_icons_spec (self : model.tool.Tool) (icons : alloc.vec.Vec model.Icon) :
    self.with_icons icons ⦃ (result : model.tool.Tool) =>
      result = { self with icons := some icons } ⦄ := by
  simp only [with_icons, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::Tool::with_meta`** (L16)

`self` with `meta := Some(meta)`, every other field unchanged (lines 228–231). The drop of the
replaced `MetaObject` is not modelled (stated exception). No premise. -/
@[step]
theorem with_meta_spec (self : model.tool.Tool) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.tool.Tool) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::tool::Tool::annotate`** (L17)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 233–238:
`Tool { annotations: Some(annotations), ..self }`), as L14. No premise. -/
@[step]
theorem annotate_spec (self : model.tool.Tool) (annotations : model.tool.ToolAnnotations) :
    self.annotate annotations ⦃ (result : model.tool.Tool) =>
      result = { self with annotations := some annotations } ⦄ := by
  simp only [annotate, WP.spec_ok]

/-- **L17 = L14**: for every `self` and `annotations`, `annotate` and `with_annotations` give the
same `Result` (lines 233–238 and 216–219 both set exactly `annotations` to `Some(annotations)`). -/
theorem annotate_eq_with_annotations (self : model.tool.Tool)
    (annotations : model.tool.ToolAnnotations) :
    self.annotate annotations = self.with_annotations annotations := by
  rfl

/-- **Spec theorem for `rmcp::model::tool::Tool::schema_as_json_value`** (L18)

`Value::Object` of the map behind `input_schema` (lines 255–258:
`Value::Object(self.input_schema.as_ref().clone())`; patch 11 routes the constructor through
`prim::object_value`). Given the models of `AsRef for Arc` (the shared value), `Clone for
Map<String, Value>` (an equal map; the deep copy is not modelled) and `object_value` (the
constructor). No premise. -/
@[step]
theorem schema_as_json_value_spec (self : model.tool.Tool) :
    self.schema_as_json_value ⦃ (result : serde_json.value.Value) =>
      result = .Object self.input_schema.data ⦄ := by
  simp only [schema_as_json_value, alloc.rcs.arc.Arc.Insts.CoreConvertAsRef.as_ref,
    serde_json.map.MapStringValue.Insts.CoreCloneClone.clone, model.tool.prim.object_value,
    bind_ok, WP.spec_ok]

end rmcp.model.tool.Tool
