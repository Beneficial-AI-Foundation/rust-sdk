/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Proofs.Model.Content

@[expose] public section

/-!
# Spec theorems for the prompt model (P01–P14)

The constructors and builders of `Prompt` (P01 `new`, P02 `from_raw`, P03 `with_title`, P04
`with_icons`, P05 `with_meta`), `PromptArgument` (P06 `new`, P07 `with_title`, P08
`with_description`, P09 `with_required`) and `PromptMessage` (P10 `new`, P11 `new_text`, P12
`new_resource`, P13 `new_text_with_meta`, P14 `new_resource_link`), with the failure companions
of their caller `Into` conversions and four compositions. Statements as signed off on 2026-11-30
(decision PS1); the 27 top-level ones are restated in `formal/specs/Specs/Model/Prompt.lean`, the
composition `new_text_eq_new_contentBlock_text`, which mentions the intermediate B17
`ContentBlock::text`, in `formal/proofs/Proofs/Internal/Model/Prompt.lean`. Proved by unfolding:
P01 and P02 by cases on the description and its converted value, through the library's
`core.option.Option.map` and the generated closure of hunk P1; P12 by cases on `text`, with the
`String::new` model; P11 from the spec theorem of B17 by `step`, its failure companion from that
of B17; `from_raw_eq_new` by `rfl` (the two bodies are the same term up to the closure names);
`new_text_with_meta_none_eq_new_text` by unfolding both sides with the associativity of `bind`.

Source: "crates/rmcp/src/model/prompt.rs", lines 29–243 at upstream `7caec76` (P01, P02 through
hunk P1 of translation patch 13, which changes lines 41 and 56 in place; the other targets
unmodified). The per-function lines in the theorem docstrings are upstream lines.
-/

open Aeneas Aeneas.Std Result

namespace rmcp.model.prompt.Prompt

/-! ## P01–P05: `Prompt` (upstream lines 28–77) -/

/-- **Spec theorem for `rmcp::model::prompt::Prompt::new`** (P01)

Exactly the struct of lines 38–45: `name` is the result of the caller's `into` conversion (line
39); `description` is `None` for `None` and `Some` of the caller's `into` result for `Some(d)`
(line 41, `description.map(|d| d.into())` after hunk P1 of patch 13); `arguments` is the argument
unchanged (line 42); `title`, `icons` and `meta` are `None` (lines 40, 43, 44). Premise: caller
code; for a `None` description no conversion runs and the premise only fixes
`description_string = none`. Same body as `from_raw` (R1, bug H38, decision PS2).
Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {N D : Type} (coreconvertIntoNStringInst : core.convert.Into N String)
    (coreconvertIntoDStringInst : core.convert.Into D String) («name» : N)
    (description : Option D) (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument))
    (name_string : String) (description_string : Option String)
    (h_name_into : coreconvertIntoNStringInst.into «name» = ok name_string)
    (h_description_into :
      match description, description_string with
      | none, none => True
      | some d, some s => coreconvertIntoDStringInst.into d = ok s
      | _, _ => False) :
    new coreconvertIntoNStringInst coreconvertIntoDStringInst «name» description arguments ⦃
      (result : model.prompt.Prompt) =>
      result =
        { «name» := name_string, title := none, description := description_string, arguments,
          icons := none, «meta» := none } ⦄ := by
  rcases description with _ | d <;> rcases description_string with _ | s <;>
    simp only at h_description_into
  · simp only [rmcp.model.prompt.Prompt.new, h_name_into, core.option.Option.map, bind_ok,
      WP.spec_ok]
  · simp only [rmcp.model.prompt.Prompt.new, h_name_into, core.option.Option.map,
      rmcp.model.prompt.Prompt.new.closure.Insts.CoreOpsFunctionFnOnceTupleDString.call_once,
      h_description_into, bind_ok, bind_tc_ok, WP.spec_ok]

/-- **P01 failure companion (`name`)**: if the conversion of `name` fails, `new` fails with the
same error (line 39 is evaluated first; the description is not converted). Placement: top-level,
`Specs`. -/
theorem new_fail_name {N D : Type} (coreconvertIntoNStringInst : core.convert.Into N String)
    (coreconvertIntoDStringInst : core.convert.Into D String) («name» : N)
    (description : Option D) (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument))
    (e : Error) (h_name_into : coreconvertIntoNStringInst.into «name» = fail e) :
    new coreconvertIntoNStringInst coreconvertIntoDStringInst «name» description arguments =
      fail e := by
  simp only [rmcp.model.prompt.Prompt.new, h_name_into, bind_fail]

/-- **P01 failure companion (`description`)**: if `name` converts and the description is
`Some(d)` whose conversion fails, `new` fails with that error (line 41 after line 39; for a
`None` description no conversion runs, so it cannot fail there). Placement: top-level, `Specs`. -/
theorem new_fail_description {N D : Type}
    (coreconvertIntoNStringInst : core.convert.Into N String)
    (coreconvertIntoDStringInst : core.convert.Into D String) («name» : N) (d : D)
    (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument)) (name_string : String)
    (e : Error) (h_name_into : coreconvertIntoNStringInst.into «name» = ok name_string)
    (h_description_into : coreconvertIntoDStringInst.into d = fail e) :
    new coreconvertIntoNStringInst coreconvertIntoDStringInst «name» (some d) arguments =
      fail e := by
  simp only [rmcp.model.prompt.Prompt.new, h_name_into, core.option.Option.map,
    rmcp.model.prompt.Prompt.new.closure.Insts.CoreOpsFunctionFnOnceTupleDString.call_once,
    h_description_into, bind_ok, bind_tc_fail, bind_fail]

/-- **Spec theorem for `rmcp::model::prompt::Prompt::from_raw`** (P02)

Exactly the struct of lines 53–60, as P01: `name` is the result of the caller's `into` conversion
(line 54); `description` is `None` for `None` and `Some` of the caller's `into` result for `Some(d)`
(line 56, `description.map(|d| d.into())` after hunk P1 of patch 13); `arguments` is the argument
unchanged (line 57); `title`, `icons` and `meta` are `None` (lines 55, 58, 59). Premise: caller
code, as for P01. Same body as `new` (R1, bug H38, decision PS2). Placement: top-level, `Specs`. -/
@[step]
theorem from_raw_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0)
    (description : Option T1) (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument))
    (name_string : String) (description_string : Option String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_description_into :
      match description, description_string with
      | none, none => True
      | some d, some s => coreconvertIntoT1StringInst.into d = ok s
      | _, _ => False) :
    from_raw coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» description
      arguments ⦃ (result : model.prompt.Prompt) =>
      result =
        { «name» := name_string, title := none, description := description_string, arguments,
          icons := none, «meta» := none } ⦄ := by
  rcases description with _ | d <;> rcases description_string with _ | s <;>
    simp only at h_description_into
  · simp only [rmcp.model.prompt.Prompt.from_raw, h_name_into, core.option.Option.map, bind_ok,
      WP.spec_ok]
  · simp only [rmcp.model.prompt.Prompt.from_raw, h_name_into, core.option.Option.map,
      rmcp.model.prompt.Prompt.from_raw.closure.Insts.CoreOpsFunctionFnOnceTupleT1String.call_once,
      h_description_into, bind_ok, bind_tc_ok, WP.spec_ok]

/-- **P02 failure companion (`name`)**: if the conversion of `name` fails, `from_raw` fails with
the same error (line 54 is evaluated first; the description is not converted). Placement:
top-level, `Specs`. -/
theorem from_raw_fail_name {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0)
    (description : Option T1) (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument))
    (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    from_raw coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» description
      arguments = fail e := by
  simp only [rmcp.model.prompt.Prompt.from_raw, h_name_into, bind_fail]

/-- **P02 failure companion (`description`)**: if `name` converts and the description is
`Some(d)` whose conversion fails, `from_raw` fails with that error (line 56 after line 54; for a
`None` description no conversion runs). Placement: top-level, `Specs`. -/
theorem from_raw_fail_description {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (d : T1)
    (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument)) (name_string : String)
    (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_description_into : coreconvertIntoT1StringInst.into d = fail e) :
    from_raw coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» (some d)
      arguments = fail e := by
  simp only [rmcp.model.prompt.Prompt.from_raw, h_name_into, core.option.Option.map,
    rmcp.model.prompt.Prompt.from_raw.closure.Insts.CoreOpsFunctionFnOnceTupleT1String.call_once,
    h_description_into, bind_ok, bind_tc_fail, bind_fail]

/-- **Spec theorem for `rmcp::model::prompt::Prompt::with_title`** (P03)

`self` with `title := Some(title.into())`, every other field unchanged (lines 63–66); a previous
title is replaced (R3, recorded behaviour, decision PS2). Premise: caller code.
Placement: top-level, `Specs`. -/
@[step]
theorem with_title_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.prompt.Prompt) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃ (result : model.prompt.Prompt) =>
      result = { self with title := some title_string } ⦄ := by
  simp only [rmcp.model.prompt.Prompt.with_title, h_title_into, bind_ok, WP.spec_ok]

/-- **P03 failure companion**: if the caller's conversion fails, `with_title` fails with the same
error (line 64, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_title_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.prompt.Prompt) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e := by
  simp only [rmcp.model.prompt.Prompt.with_title, h_title_into, bind_fail]

/-- **Spec theorem for `rmcp::model::prompt::Prompt::with_icons`** (P04)

`self` with `icons := Some(icons)`, every other field unchanged (lines 68–71); a previous icon
list is replaced whole, not extended (R3, recorded behaviour, decision PS2). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_icons_spec (self : model.prompt.Prompt) (icons : alloc.vec.Vec model.Icon) :
    self.with_icons icons ⦃ (result : model.prompt.Prompt) =>
      result = { self with icons := some icons } ⦄ := by
  simp only [rmcp.model.prompt.Prompt.with_icons, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::prompt::Prompt::with_meta`** (P05)

`self` with `meta := Some(meta)`, every other field unchanged (lines 73–76); a previous `_meta`
is replaced, not merged (R3, recorded behaviour, decision PS2). The drop of the replaced
`MetaObject` is not modelled (stated exception, see "Not covered"). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.prompt.Prompt) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.prompt.Prompt) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [rmcp.model.prompt.Prompt.with_meta, WP.spec_ok]

/-- **P02 = P01**: `Prompt::from_raw` and `Prompt::new` are the same `Result`, for every pair of
`Into` instances and every argument, failures included: both bodies (lines 53–60 and 38–45)
convert `name`, then map `description` with the caller's instance, and build the same struct (R1,
bug H38, decision PS2). No premise. Placement: top-level, `Specs`. -/
theorem from_raw_eq_new {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0)
    (description : Option T1) (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument)) :
    from_raw coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» description
        arguments =
      new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» description
        arguments := by
  rfl

end rmcp.model.prompt.Prompt

namespace rmcp.model.prompt.PromptArgument

/-! ## P06–P09: `PromptArgument` (upstream lines 93–117) -/

/-- **Spec theorem for `rmcp::model::prompt::PromptArgument::new`** (P06)

Exactly the struct of lines 95–100: `name` is the result of the caller's `into` conversion (line
96); `title`, `description` and `required` are `None` (lines 97–99; `required` is not
`Some(false)`: R2, bug H39, decision PS2). Premise: caller code.
Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {N : Type} (coreconvertIntoNStringInst : core.convert.Into N String)
    («name» : N) (name_string : String)
    (h_name_into : coreconvertIntoNStringInst.into «name» = ok name_string) :
    new coreconvertIntoNStringInst «name» ⦃ (result : model.prompt.PromptArgument) =>
      result =
        { «name» := name_string, title := none, description := none, required := none } ⦄ := by
  simp only [rmcp.model.prompt.PromptArgument.new, h_name_into, bind_ok, WP.spec_ok]

/-- **P06 failure companion**: if the caller's conversion fails, `new` fails with the same error
(line 96, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {N : Type} (coreconvertIntoNStringInst : core.convert.Into N String)
    («name» : N) (e : Error) (h_name_into : coreconvertIntoNStringInst.into «name» = fail e) :
    new coreconvertIntoNStringInst «name» = fail e := by
  simp only [rmcp.model.prompt.PromptArgument.new, h_name_into, bind_fail]

/-- **Spec theorem for `rmcp::model::prompt::PromptArgument::with_title`** (P07)

`self` with `title := Some(title.into())`, every other field unchanged (lines 103–106); a
previous title is replaced (R3, recorded behaviour, decision PS2). Premise: caller code.
Placement: top-level, `Specs`. -/
@[step]
theorem with_title_spec {T : Type} (coreconvertIntoTStringInst : core.convert.Into T String)
    (self : model.prompt.PromptArgument) (title : T) (title_string : String)
    (h_title_into : coreconvertIntoTStringInst.into title = ok title_string) :
    with_title coreconvertIntoTStringInst self title ⦃ (result : model.prompt.PromptArgument) =>
      result = { self with title := some title_string } ⦄ := by
  simp only [rmcp.model.prompt.PromptArgument.with_title, h_title_into, bind_ok, WP.spec_ok]

/-- **P07 failure companion**: if the caller's conversion fails, `with_title` fails with the same
error (line 104, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_title_fail {T : Type} (coreconvertIntoTStringInst : core.convert.Into T String)
    (self : model.prompt.PromptArgument) (title : T) (e : Error)
    (h_title_into : coreconvertIntoTStringInst.into title = fail e) :
    with_title coreconvertIntoTStringInst self title = fail e := by
  simp only [rmcp.model.prompt.PromptArgument.with_title, h_title_into, bind_fail]

/-- **Spec theorem for `rmcp::model::prompt::PromptArgument::with_description`** (P08)

`self` with `description := Some(description.into())`, every other field unchanged (lines
108–111); a previous description is replaced (R3, recorded behaviour, decision PS2). Premise:
caller code. Placement: top-level, `Specs`. -/
@[step]
theorem with_description_spec {D : Type}
    (coreconvertIntoDStringInst : core.convert.Into D String)
    (self : model.prompt.PromptArgument) (description : D) (description_string : String)
    (h_description_into : coreconvertIntoDStringInst.into description = ok description_string) :
    with_description coreconvertIntoDStringInst self description ⦃
      (result : model.prompt.PromptArgument) =>
      result = { self with description := some description_string } ⦄ := by
  simp only [rmcp.model.prompt.PromptArgument.with_description, h_description_into, bind_ok,
    WP.spec_ok]

/-- **P08 failure companion**: if the caller's conversion fails, `with_description` fails with
the same error (line 109, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_description_fail {D : Type}
    (coreconvertIntoDStringInst : core.convert.Into D String)
    (self : model.prompt.PromptArgument) (description : D) (e : Error)
    (h_description_into : coreconvertIntoDStringInst.into description = fail e) :
    with_description coreconvertIntoDStringInst self description = fail e := by
  simp only [rmcp.model.prompt.PromptArgument.with_description, h_description_into, bind_fail]

/-- **Spec theorem for `rmcp::model::prompt::PromptArgument::with_required`** (P09)

`self` with `required := Some(required)`, every other field unchanged (lines 113–116); a previous
value is replaced (R3, recorded behaviour, decision PS2). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_required_spec (self : model.prompt.PromptArgument) (required : Bool) :
    self.with_required required ⦃ (result : model.prompt.PromptArgument) =>
      result = { self with required := some required } ⦄ := by
  simp only [rmcp.model.prompt.PromptArgument.with_required, WP.spec_ok]

end rmcp.model.prompt.PromptArgument

namespace rmcp.model.prompt.PromptMessage

/-! ## P10–P14: `PromptMessage` (upstream lines 130–244, without `new_image`, `new_audio`) -/

/-- **Spec theorem for `rmcp::model::prompt::PromptMessage::new`** (P10)

Exactly `{ role, content }` (lines 131–133): the role and the block unchanged. No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (role : model.Role) (content : model.content.ContentBlock) :
    new role content ⦃ (result : model.prompt.PromptMessage) =>
      result = { role, content } ⦄ := by
  simp only [rmcp.model.prompt.PromptMessage.new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::prompt::PromptMessage::new_text`** (P11)

The role unchanged and `ContentBlock::text(text)` (line 138), that is the `Text` block whose
`text` is the result of the caller's `into` conversion and whose `meta` and `annotations` are
`None` (B17, B01: `content.rs` lines 280–282, 38–44; R6, recorded behaviour, decision PS2).
Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem new_text_spec {S : Type} (coreconvertIntoSStringInst : core.convert.Into S String)
    (role : model.Role) (text : S) (text_string : String)
    (h_text_into : coreconvertIntoSStringInst.into text = ok text_string) :
    new_text coreconvertIntoSStringInst role text ⦃ (result : model.prompt.PromptMessage) =>
      result =
        { role, content := .Text { text := text_string, «meta» := none, annotations := none } }
      ⦄ := by
  unfold rmcp.model.prompt.PromptMessage.new_text
  step with rmcp.model.content.ContentBlock.text_spec as ⟨cb, hcb⟩
  simp only [hcb]

/-- **P11 failure companion**: if the caller's conversion fails, `new_text` fails with the same
error (line 138, through B17 and B01 `content.rs` line 40, the only fallible step). Placement:
top-level, `Specs`. -/
theorem new_text_fail {S : Type} (coreconvertIntoSStringInst : core.convert.Into S String)
    (role : model.Role) (text : S) (e : Error)
    (h_text_into : coreconvertIntoSStringInst.into text = fail e) :
    new_text coreconvertIntoSStringInst role text = fail e := by
  simp only [rmcp.model.prompt.PromptMessage.new_text,
    rmcp.model.content.ContentBlock.text_fail _ _ _ h_text_into, bind_fail]

/-- **Spec theorem for `rmcp::model::prompt::PromptMessage::new_resource`** (P12)

The role unchanged (line 214) and the `Resource` block (lines 215–219) of the `EmbeddedResource`
whose `meta` is `resource_meta` (line 216) and whose `annotations` are `annotations` (line 218),
and whose contents (lines 199–212) are:
* for `text = Some(t)`: the `TextResourceContents` with `uri`, `mime_type`, the text `t` and
  `meta := resource_content_meta` (lines 200–205);
* for `text = None`: the `BlobResourceContents` with `uri`, `mime_type`, the blob `""`
  (`String::new()`, line 209, model of decision BD2) and `meta := resource_content_meta` (lines
  206–211).
Recorded behaviours R4, R5, R7, R8 (decision PS2). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem new_resource_spec (role : model.Role) (uri : String) (mime_type : Option String)
    (text : Option String) (resource_meta : Option model.meta.MetaObject)
    (resource_content_meta : Option model.meta.MetaObject)
    (annotations : Option model.annotated.Annotations) :
    new_resource role uri mime_type text resource_meta resource_content_meta annotations ⦃
      (result : model.prompt.PromptMessage) =>
      result =
        { role,
          content :=
            .Resource
              { resource :=
                  match text with
                  | some t => .TextResourceContents uri mime_type t resource_content_meta
                  | none => .BlobResourceContents uri mime_type "" resource_content_meta,
                «meta» := resource_meta, annotations } } ⦄ := by
  cases text <;>
    simp only [rmcp.model.prompt.PromptMessage.new_resource, alloc.string.String.new, bind_ok,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::prompt::PromptMessage::new_text_with_meta`** (P13)

The role unchanged and the `Text` block (lines 228–235) whose `text` is the result of the
caller's `into` conversion (line 231), whose `meta` is the argument `meta` (line 232) and whose
`annotations` are `None` (line 233; R6, recorded behaviour, decision PS2). Premise: caller
code. Placement: top-level, `Specs`. -/
@[step]
theorem new_text_with_meta_spec {S : Type}
    (coreconvertIntoSStringInst : core.convert.Into S String) (role : model.Role) (text : S)
    («meta» : Option model.meta.MetaObject) (text_string : String)
    (h_text_into : coreconvertIntoSStringInst.into text = ok text_string) :
    new_text_with_meta coreconvertIntoSStringInst role text «meta» ⦃
      (result : model.prompt.PromptMessage) =>
      result = { role, content := .Text { text := text_string, «meta», annotations := none } }
      ⦄ := by
  simp only [rmcp.model.prompt.PromptMessage.new_text_with_meta, h_text_into, bind_ok, WP.spec_ok]

/-- **P13 failure companion**: if the caller's conversion fails, `new_text_with_meta` fails with
the same error (line 231, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_text_with_meta_fail {S : Type}
    (coreconvertIntoSStringInst : core.convert.Into S String) (role : model.Role) (text : S)
    («meta» : Option model.meta.MetaObject) (e : Error)
    (h_text_into : coreconvertIntoSStringInst.into text = fail e) :
    new_text_with_meta coreconvertIntoSStringInst role text «meta» = fail e := by
  simp only [rmcp.model.prompt.PromptMessage.new_text_with_meta, h_text_into, bind_fail]

/-- **Spec theorem for `rmcp::model::prompt::PromptMessage::new_resource_link`** (P14)

The role unchanged and the `ResourceLink` block of the resource unchanged (lines 238–243).
No premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_resource_link_spec (role : model.Role) (resource : model.resource.Resource) :
    new_resource_link role resource ⦃ (result : model.prompt.PromptMessage) =>
      result = { role, content := .ResourceLink resource } ⦄ := by
  simp only [rmcp.model.prompt.PromptMessage.new_resource_link, WP.spec_ok]

/-- **P11 = P10 after B17**: `PromptMessage::new_text(role, text)` and
`PromptMessage::new(role, ContentBlock::text(text))` (`content.rs` lines 280–282) are the same
`Result`, for every `Into` instance and argument, failures included (line 138). No premise.
Placement: mentions the intermediate B17, `Internal`. -/
theorem new_text_eq_new_contentBlock_text {S : Type}
    (coreconvertIntoSStringInst : core.convert.Into S String) (role : model.Role) (text : S) :
    new_text coreconvertIntoSStringInst role text =
      (do
        let b ← model.content.ContentBlock.text coreconvertIntoSStringInst text
        new role b) := by
  simp only [rmcp.model.prompt.PromptMessage.new_text, rmcp.model.prompt.PromptMessage.new]

/-- **P13 with `None` = P11**: `PromptMessage::new_text_with_meta(role, text, None)` and
`PromptMessage::new_text(role, text)` are the same `Result`, for every `Into` instance and
argument, failures included: both convert `text` once and build the `Text` block with `meta` and
`annotations` `None` (lines 228–235; line 138 with `content.rs` lines 38–44; R6, recorded
behaviour, decision PS2). No premise. Placement: top-level, `Specs`. -/
theorem new_text_with_meta_none_eq_new_text {S : Type}
    (coreconvertIntoSStringInst : core.convert.Into S String) (role : model.Role) (text : S) :
    new_text_with_meta coreconvertIntoSStringInst role text none =
      new_text coreconvertIntoSStringInst role text := by
  simp only [rmcp.model.prompt.PromptMessage.new_text_with_meta,
    rmcp.model.prompt.PromptMessage.new_text, rmcp.model.content.ContentBlock.text,
    rmcp.model.content.TextContent.new, Aeneas.Std.bind_assoc, bind_ok]

/-- **P14 = P10 after B22**: `PromptMessage::new_resource_link(role, resource)` and
`PromptMessage::new(role, ContentBlock::resource_link(resource))` (`content.rs` lines 307–309)
are the same `Result`, for every argument (line 241). No premise. Placement: top-level, `Specs`
(B22 is top-level). -/
theorem new_resource_link_eq_new_contentBlock_resource_link (role : model.Role)
    (resource : model.resource.Resource) :
    new_resource_link role resource =
      (do
        let b ← model.content.ContentBlock.resource_link resource
        new role b) := by
  simp only [rmcp.model.prompt.PromptMessage.new_resource_link,
    rmcp.model.prompt.PromptMessage.new, rmcp.model.content.ContentBlock.resource_link, bind_ok]

end rmcp.model.prompt.PromptMessage
