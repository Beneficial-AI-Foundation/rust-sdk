/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Proofs.External.Resource
public import Proofs.External.ElicitationSchema

@[expose] public section

/-!
# Spec theorems for the content model (B01–B30)

The constructors and builders of `TextContent` (B01 `new`, B02 `with_meta`, B03
`with_annotations`), `ImageContent` (B04–B06), `AudioContent` (B07–B09) and `EmbeddedResource`
(B10 `new`, B11 `get_text`, B12 `with_meta`, B13 `with_annotations`), the constructors of the
deprecated `ToolUseContent` (B14) and `ToolResultContent` (B15 `new`, B16 `error`), the
constructors and accessors of `ContentBlock` (B17–B22 `text`, `image`, `audio`, `resource`,
`embedded_text`, `resource_link`; B23–B27 `as_text`, `as_image`, `as_resource`,
`as_resource_link`, `as_audio`) and the three `IntoContents` impls (B28–B30), with the failure
companions of their caller `Into` conversions and three compositions. Statements as signed off on
2026-11-30 (decision BS1); the 30 top-level ones are restated in
`formal/specs/Specs/Model/Content.lean`, the 19 about intermediate functions (B01, B04, B07, B10,
B14, B15, B17, B23; B14 and B15 since 2026-12-03, decision OD8; B23 with the composition
`as_text_image` since 2026-12-04, decision DD6) in
`formal/proofs/Proofs/Internal/Model/Content.lean`. Proved by unfolding (B11 by cases on the
resource, with the `Clone` model of `String` and the `String::new` model; B21 with the law
`to_owned_toStr` for the literal `"text/plain"`; B23–B27 by cases on the block; B28–B30 through
the list of the vector); B17–B20 and the compositions `as_text_text`, `as_text_image` follow from
the spec theorems by `step`, the failure companions of B17–B19 from those of B01, B04, B07; and
`embedded_text_eq_resource_text` by unfolding both sides, with the laws `to_owned_toStr` and
`into_toStr` and the associativity of `bind`.

Source: "crates/rmcp/src/model/content.rs", lines 38–378 at upstream `7caec76` (B21 through hunk
C1 of translation patch 12, which changes line 300 in place; the other targets unmodified). The
per-function lines in the theorem docstrings are upstream lines.
-/

open Aeneas Aeneas.Std Result

namespace rmcp.model.content.TextContent

/-! ## B01–B03: `TextContent` (upstream lines 37–55) -/

/-- **Spec theorem for `rmcp::model::content::TextContent::new`** (B01)

Exactly the struct of lines 39–43: `text` is the result of the caller's `into` conversion (line
40); `meta` and `annotations` are `None` (lines 41, 42). The text is stored as converted, not
trimmed or checked (R4, bug, decision BS2). Premise: caller code.
Placement: intermediate (called by B17), `Internal`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    new coreconvertIntoT0StringInst text ⦃ (result : model.content.TextContent) =>
      result = { text := text_string, «meta» := none, annotations := none } ⦄ := by
  simp only [rmcp.model.content.TextContent.new, h_text_into, bind_ok, WP.spec_ok]

/-- **B01 failure companion**: if the caller's conversion fails, `new` fails with the same error
(line 40, the only fallible step). Placement: intermediate, `Internal`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (e : Error) (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    new coreconvertIntoT0StringInst text = fail e := by
  simp only [rmcp.model.content.TextContent.new, h_text_into, bind_fail]

/-- **Spec theorem for `rmcp::model::content::TextContent::with_meta`** (B02)

`self` with `meta := Some(meta)`, every other field unchanged (lines 46–49); a previous `_meta`
is replaced, not merged (R3, bug, decision BS2). The drop of the replaced
`MetaObject` is not modelled (stated exception, decision BD2). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.content.TextContent) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.content.TextContent) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [rmcp.model.content.TextContent.with_meta, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::TextContent::with_annotations`** (B03)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 51–54);
previous annotations are replaced whole (R3, bug, decision BS2). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_annotations_spec (self : model.content.TextContent)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.content.TextContent) =>
      result = { self with annotations := some annotations } ⦄ := by
  simp only [rmcp.model.content.TextContent.with_annotations, WP.spec_ok]

end rmcp.model.content.TextContent

namespace rmcp.model.content.ImageContent

/-! ## B04–B06: `ImageContent` (upstream lines 75–94) -/

/-- **Spec theorem for `rmcp::model::content::ImageContent::new`** (B04)

Exactly the struct of lines 77–82: `data` and `mime_type` are the results of the caller's two
`into` conversions (evaluated in this order, lines 78, 79); `meta` and `annotations` are `None`
(lines 80, 81). Neither string is checked (Base64, MIME type; R4, bug, decision
BS2). Premise: caller code. Placement: intermediate (called by B18), `Internal`. -/
@[step]
theorem new_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string mime_type_string : String)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = ok mime_type_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type ⦃
      (result : model.content.ImageContent) =>
      result =
        { data := data_string, mime_type := mime_type_string, «meta» := none,
          annotations := none } ⦄ := by
  simp only [rmcp.model.content.ImageContent.new, h_data_into, h_mime_type_into, bind_ok,
    WP.spec_ok]

/-- **B04 failure companion (`data`)**: if the conversion of `data` fails, `new` fails with the
same error (line 78 is evaluated first; `mime_type` is not converted). Placement: intermediate,
`Internal`. -/
theorem new_fail_data {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (e : Error) (h_data_into : coreconvertIntoT0StringInst.into data = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e := by
  simp only [rmcp.model.content.ImageContent.new, h_data_into, bind_fail]

/-- **B04 failure companion (`mime_type`)**: if `data` converts and the conversion of
`mime_type` fails, `new` fails with that error (line 79 after line 78). Placement: intermediate,
`Internal`. -/
theorem new_fail_mime_type {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string : String) (e : Error)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e := by
  simp only [rmcp.model.content.ImageContent.new, h_data_into, h_mime_type_into, bind_ok,
    bind_fail]

/-- **Spec theorem for `rmcp::model::content::ImageContent::with_meta`** (B05)

`self` with `meta := Some(meta)`, every other field unchanged (lines 85–88); a previous `_meta`
is replaced, not merged (R3, bug, decision BS2). The drop of the replaced
`MetaObject` is not modelled (stated exception, decision BD2). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.content.ImageContent) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.content.ImageContent) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [rmcp.model.content.ImageContent.with_meta, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::ImageContent::with_annotations`** (B06)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 90–93);
previous annotations are replaced whole (R3, bug, decision BS2). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_annotations_spec (self : model.content.ImageContent)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.content.ImageContent) =>
      result = { self with annotations := some annotations } ⦄ := by
  simp only [rmcp.model.content.ImageContent.with_annotations, WP.spec_ok]

end rmcp.model.content.ImageContent

namespace rmcp.model.content.AudioContent

/-! ## B07–B09: `AudioContent` (upstream lines 114–133) -/

/-- **Spec theorem for `rmcp::model::content::AudioContent::new`** (B07)

Exactly the struct of lines 116–121: `data` and `mime_type` are the results of the caller's two
`into` conversions (evaluated in this order, lines 117, 118); `meta` and `annotations` are `None`
(lines 119, 120). Neither string is checked (Base64, MIME type; R4, bug, decision
BS2). Premise: caller code. Placement: intermediate (called by B19), `Internal`. -/
@[step]
theorem new_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string mime_type_string : String)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = ok mime_type_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type ⦃
      (result : model.content.AudioContent) =>
      result =
        { data := data_string, mime_type := mime_type_string, «meta» := none,
          annotations := none } ⦄ := by
  simp only [rmcp.model.content.AudioContent.new, h_data_into, h_mime_type_into, bind_ok,
    WP.spec_ok]

/-- **B07 failure companion (`data`)**: if the conversion of `data` fails, `new` fails with the
same error (line 117 is evaluated first; `mime_type` is not converted). Placement: intermediate,
`Internal`. -/
theorem new_fail_data {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (e : Error) (h_data_into : coreconvertIntoT0StringInst.into data = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e := by
  simp only [rmcp.model.content.AudioContent.new, h_data_into, bind_fail]

/-- **B07 failure companion (`mime_type`)**: if `data` converts and the conversion of
`mime_type` fails, `new` fails with that error (line 118 after line 117). Placement:
intermediate, `Internal`. -/
theorem new_fail_mime_type {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string : String) (e : Error)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e := by
  simp only [rmcp.model.content.AudioContent.new, h_data_into, h_mime_type_into, bind_ok,
    bind_fail]

/-- **Spec theorem for `rmcp::model::content::AudioContent::with_meta`** (B08)

`self` with `meta := Some(meta)`, every other field unchanged (lines 124–127); a previous `_meta`
is replaced, not merged (R3, bug, decision BS2). The drop of the replaced
`MetaObject` is not modelled (stated exception, decision BD2). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.content.AudioContent) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.content.AudioContent) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [rmcp.model.content.AudioContent.with_meta, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::AudioContent::with_annotations`** (B09)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 129–132);
previous annotations are replaced whole (R3, bug, decision BS2). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_annotations_spec (self : model.content.AudioContent)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.content.AudioContent) =>
      result = { self with annotations := some annotations } ⦄ := by
  simp only [rmcp.model.content.AudioContent.with_annotations, WP.spec_ok]

end rmcp.model.content.AudioContent

namespace rmcp.model.content.EmbeddedResource

/-! ## B10–B13: `EmbeddedResource` (upstream lines 151–176) -/

/-- **Spec theorem for `rmcp::model::content::EmbeddedResource::new`** (B10)

Exactly the struct of lines 153–157: `resource` is the argument unchanged (line 154; its own
`_meta`, if any, is kept); `meta` and `annotations` are `None` (lines 155, 156). No premise.
Placement: intermediate (called by B20, B21), `Internal`. -/
@[step]
theorem new_spec (resource : model.resource.ResourceContents) :
    new resource ⦃ (result : model.content.EmbeddedResource) =>
      result = { resource, «meta» := none, annotations := none } ⦄ := by
  simp only [rmcp.model.content.EmbeddedResource.new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::EmbeddedResource::get_text`** (B11)

The `text` of a `TextResourceContents` (line 162, a clone: model `String` `Clone`), and the empty
string for a `BlobResourceContents` (line 163, `String::new()`: model of decision BD2). A blob and
an empty text give the same result (R1, bug, decision BS2). `self` is only
borrowed. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem get_text_spec (self : model.content.EmbeddedResource) :
    self.get_text ⦃ (result : String) =>
      result =
        match self.resource with
        | .TextResourceContents _ _ text _ => text
        | .BlobResourceContents _ _ _ _ => "" ⦄ := by
  rcases self with ⟨resource, «meta», annotations⟩
  cases resource <;>
    simp only [rmcp.model.content.EmbeddedResource.get_text,
      alloc.string.String.Insts.CoreCloneClone.clone, alloc.string.String.new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::EmbeddedResource::with_meta`** (B12)

`self` with `meta := Some(meta)`, every other field unchanged (lines 167–170), in particular the
`_meta` of the resource inside; a previous block `_meta` is replaced, not merged (R3, bug, decision
BS2). The drop of the replaced `MetaObject` is not modelled (stated exception, decision BD2). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.content.EmbeddedResource)
    («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.content.EmbeddedResource) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [rmcp.model.content.EmbeddedResource.with_meta, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::EmbeddedResource::with_annotations`** (B13)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 172–175);
previous annotations are replaced whole (R3, bug, decision BS2). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_annotations_spec (self : model.content.EmbeddedResource)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.content.EmbeddedResource) =>
      result = { self with annotations := some annotations } ⦄ := by
  simp only [rmcp.model.content.EmbeddedResource.with_annotations, WP.spec_ok]

end rmcp.model.content.EmbeddedResource

namespace rmcp.model.content.ToolUseContent

/-! ## B14: `ToolUseContent` (upstream lines 215–224; deprecated, doc observation) -/

/-- **Spec theorem for `rmcp::model::content::ToolUseContent::new`** (B14)

Exactly the struct of lines 217–222: `id` and `name` are the results of the caller's two `into`
conversions (evaluated in this order, lines 218, 219); `input` is the argument unchanged (line
220); `meta` is `None` (line 221; R5, bug, decision BS2). The type is
deprecated (lines 183–186; doc observation, not stated); neither string is checked (R4).
Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string name_string : String)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input ⦃
      (result : model.content.ToolUseContent) =>
      result = { id := id_string, «name» := name_string, input, «meta» := none } ⦄ := by
  simp only [rmcp.model.content.ToolUseContent.new, h_id_into, h_name_into, bind_ok, WP.spec_ok]

/-- **B14 failure companion (`id`)**: if the conversion of `id` fails, `new` fails with the same
error (line 218 is evaluated first; `name` is not converted). Placement: top-level, `Specs`. -/
theorem new_fail_id {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input = fail e := by
  simp only [rmcp.model.content.ToolUseContent.new, h_id_into, bind_fail]

/-- **B14 failure companion (`name`)**: if `id` converts and the conversion of `name` fails,
`new` fails with that error (line 219 after line 218). Placement: top-level, `Specs`. -/
theorem new_fail_name {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string : String) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input = fail e := by
  simp only [rmcp.model.content.ToolUseContent.new, h_id_into, h_name_into, bind_ok, bind_fail]

end rmcp.model.content.ToolUseContent

namespace rmcp.model.content.ToolResultContent

/-! ## B15–B16: `ToolResultContent` (upstream lines 226–246; deprecated, doc observation) -/

/-- **Spec theorem for `rmcp::model::content::ToolResultContent::new`** (B15)

Exactly the struct of lines 228–234: `tool_use_id` is the result of the caller's `into`
conversion (line 230); `content` is the argument unchanged (line 231); `meta`,
`structured_content` and `is_error` are `None` (lines 229, 232, 233; `is_error` is not
`Some(false)`; R5, bug, decision BS2). The type is deprecated (lines 200–203;
doc observation, not stated). Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock)
    (tool_use_id_string : String)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = ok tool_use_id_string) :
    new coreconvertIntoT0StringInst tool_use_id content ⦃
      (result : model.content.ToolResultContent) =>
      result =
        { «meta» := none, tool_use_id := tool_use_id_string, content,
          structured_content := none, is_error := none } ⦄ := by
  simp only [rmcp.model.content.ToolResultContent.new, h_tool_use_id_into, bind_ok, WP.spec_ok]

/-- **B15 failure companion**: if the caller's conversion fails, `new` fails with the same error
(line 230, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock) (e : Error)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = fail e) :
    new coreconvertIntoT0StringInst tool_use_id content = fail e := by
  simp only [rmcp.model.content.ToolResultContent.new, h_tool_use_id_into, bind_fail]

/-- **Spec theorem for `rmcp::model::content::ToolResultContent::error`** (B16)

Exactly the struct of lines 238–244: as B15, but `is_error` is `Some(true)` (line 243); `meta`
and `structured_content` are `None` (lines 239, 242); `content` is the argument unchanged, also
when empty (line 241); R5, bug, decision BS2. The type is deprecated (lines
200–203; doc observation, not stated). Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem error_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock)
    (tool_use_id_string : String)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = ok tool_use_id_string) :
    error coreconvertIntoT0StringInst tool_use_id content ⦃
      (result : model.content.ToolResultContent) =>
      result =
        { «meta» := none, tool_use_id := tool_use_id_string, content,
          structured_content := none, is_error := some true } ⦄ := by
  simp only [rmcp.model.content.ToolResultContent.error, h_tool_use_id_into, bind_ok, WP.spec_ok]

/-- **B16 failure companion**: if the caller's conversion fails, `error` fails with the same
error (line 240, the only fallible step). Placement: top-level, `Specs`. -/
theorem error_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock) (e : Error)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = fail e) :
    error coreconvertIntoT0StringInst tool_use_id content = fail e := by
  simp only [rmcp.model.content.ToolResultContent.error, h_tool_use_id_into, bind_fail]

end rmcp.model.content.ToolResultContent

namespace rmcp.model.content.ContentBlock

/-! ## B17–B27: `ContentBlock` (upstream lines 267–345)

The function `text` (`image`, `audio`, `resource`) is written `ContentBlock.text` (and so on)
below where a parameter of the same name shadows it inside the statement. -/

/-- **Spec theorem for `rmcp::model::content::ContentBlock::text`** (B17)

`ContentBlock::Text` of `TextContent::new(text)` (line 281): `text` is the result of the caller's
`into` conversion, `meta` and `annotations` are `None` (B01). Premise: caller code.
Placement: intermediate (called by B29), `Internal`. -/
@[step]
theorem text_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    ContentBlock.text coreconvertIntoT0StringInst text ⦃ (result : model.content.ContentBlock) =>
      result = .Text { text := text_string, «meta» := none, annotations := none } ⦄ := by
  unfold rmcp.model.content.ContentBlock.text
  step with rmcp.model.content.TextContent.new_spec as ⟨tc, htc⟩
  simp only [htc]

/-- **B17 failure companion**: if the caller's conversion fails, `text` fails with the same
error (line 281, through B01 line 40, the only fallible step). Placement: intermediate,
`Internal`. -/
theorem text_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (e : Error) (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    ContentBlock.text coreconvertIntoT0StringInst text = fail e := by
  simp only [rmcp.model.content.ContentBlock.text,
    rmcp.model.content.TextContent.new_fail _ _ _ h_text_into, bind_fail]

/-- **Spec theorem for `rmcp::model::content::ContentBlock::image`** (B18)

`ContentBlock::Image` of `ImageContent::new(data, mime_type)` (line 285): `data` and `mime_type`
are the results of the caller's two `into` conversions (in this order, B04 lines 78, 79), `meta`
and `annotations` are `None`. Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem image_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string mime_type_string : String)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = ok mime_type_string) :
    image coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type ⦃
      (result : model.content.ContentBlock) =>
      result =
        .Image
          { data := data_string, mime_type := mime_type_string, «meta» := none,
            annotations := none } ⦄ := by
  unfold rmcp.model.content.ContentBlock.image
  step with rmcp.model.content.ImageContent.new_spec as ⟨ic, hic⟩
  simp only [hic]

/-- **B18 failure companion (`data`)**: if the conversion of `data` fails, `image` fails with
the same error (B04 line 78 is evaluated first; `mime_type` is not converted). Placement:
top-level, `Specs`. -/
theorem image_fail_data {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (e : Error) (h_data_into : coreconvertIntoT0StringInst.into data = fail e) :
    image coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e := by
  simp only [rmcp.model.content.ContentBlock.image,
    rmcp.model.content.ImageContent.new_fail_data _ _ _ _ _ h_data_into, bind_fail]

/-- **B18 failure companion (`mime_type`)**: if `data` converts and the conversion of
`mime_type` fails, `image` fails with that error (B04 line 79 after line 78). Placement:
top-level, `Specs`. -/
theorem image_fail_mime_type {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string : String) (e : Error)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = fail e) :
    image coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e := by
  simp only [rmcp.model.content.ContentBlock.image,
    rmcp.model.content.ImageContent.new_fail_mime_type _ _ _ _ _ _ h_data_into h_mime_type_into,
    bind_fail]

/-- **Spec theorem for `rmcp::model::content::ContentBlock::audio`** (B19)

`ContentBlock::Audio` of `AudioContent::new(data, mime_type)` (line 289): `data` and `mime_type`
are the results of the caller's two `into` conversions (in this order, B07 lines 117, 118),
`meta` and `annotations` are `None`. Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem audio_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string mime_type_string : String)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = ok mime_type_string) :
    audio coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type ⦃
      (result : model.content.ContentBlock) =>
      result =
        .Audio
          { data := data_string, mime_type := mime_type_string, «meta» := none,
            annotations := none } ⦄ := by
  unfold rmcp.model.content.ContentBlock.audio
  step with rmcp.model.content.AudioContent.new_spec as ⟨ac, hac⟩
  simp only [hac]

/-- **B19 failure companion (`data`)**: if the conversion of `data` fails, `audio` fails with
the same error (B07 line 117 is evaluated first; `mime_type` is not converted). Placement:
top-level, `Specs`. -/
theorem audio_fail_data {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (e : Error) (h_data_into : coreconvertIntoT0StringInst.into data = fail e) :
    audio coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e := by
  simp only [rmcp.model.content.ContentBlock.audio,
    rmcp.model.content.AudioContent.new_fail_data _ _ _ _ _ h_data_into, bind_fail]

/-- **B19 failure companion (`mime_type`)**: if `data` converts and the conversion of
`mime_type` fails, `audio` fails with that error (B07 line 118 after line 117). Placement:
top-level, `Specs`. -/
theorem audio_fail_mime_type {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string : String) (e : Error)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = fail e) :
    audio coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e := by
  simp only [rmcp.model.content.ContentBlock.audio,
    rmcp.model.content.AudioContent.new_fail_mime_type _ _ _ _ _ _ h_data_into h_mime_type_into,
    bind_fail]

/-- **Spec theorem for `rmcp::model::content::ContentBlock::resource`** (B20)

`ContentBlock::Resource` of `EmbeddedResource::new(resource)` (line 293): the resource unchanged,
block `meta` and `annotations` `None` (B10). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem resource_spec (resource : model.resource.ResourceContents) :
    ContentBlock.resource resource ⦃ (result : model.content.ContentBlock) =>
      result = .Resource { resource, «meta» := none, annotations := none } ⦄ := by
  unfold rmcp.model.content.ContentBlock.resource
  step with rmcp.model.content.EmbeddedResource.new_spec as ⟨er, her⟩
  simp only [her]

/-- **Spec theorem for `rmcp::model::content::ContentBlock::embedded_text`** (B21)

`ContentBlock::Resource` of `EmbeddedResource::new` (line 297) of the `TextResourceContents` of
lines 298–303: `uri` and `text` are the results of the caller's two `into` conversions, `mime_type`
is `Some("text/plain".to_owned())`, i.e. `some "text/plain"` (line 300 after hunk C1 of patch 12;
law `to_owned_toStr`), the resource's `meta` is `None` (line 302), and the block's `meta` and
`annotations` are `None` (B10, lines 155, 156). The conversions run in the order `uri` (line 299),
the literal (line 300), `content` (line 301). The preset MIME type does not depend on the content,
and the URI comes first, unlike `ResourceContents::text` (R2, bug, decision BS2). Premise: caller
code. Placement: top-level, `Specs`. -/
@[step]
theorem embedded_text_spec {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) (content : T1)
    (uri_string content_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string)
    (h_content_into : coreconvertIntoT1StringInst.into content = ok content_string) :
    embedded_text coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri content ⦃
      (result : model.content.ContentBlock) =>
      result =
        .Resource
          { resource :=
              .TextResourceContents uri_string (some "text/plain") content_string none,
            «meta» := none, annotations := none } ⦄ := by
  simp only [rmcp.model.content.ContentBlock.embedded_text, h_uri_into,
    Proofs.External.ElicitationSchema.to_owned_toStr, h_content_into, bind_ok,
    rmcp.model.content.EmbeddedResource.new, WP.spec_ok]

/-- **B21 failure companion (`uri`)**: if the conversion of `uri` fails, `embedded_text` fails
with the same error (line 299 is evaluated first; neither the literal nor `content` is
converted). Placement: top-level, `Specs`. -/
theorem embedded_text_fail_uri {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) (content : T1)
    (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    embedded_text coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri content =
      fail e := by
  simp only [rmcp.model.content.ContentBlock.embedded_text, h_uri_into, bind_fail]

/-- **B21 failure companion (`content`)**: if `uri` converts and the conversion of `content`
fails, `embedded_text` fails with that error (line 301, after line 299 and the literal of line
300, which cannot fail under the model: law `to_owned_toStr`). Placement: top-level, `Specs`. -/
theorem embedded_text_fail_content {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) (content : T1)
    (uri_string : String) (e : Error)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string)
    (h_content_into : coreconvertIntoT1StringInst.into content = fail e) :
    embedded_text coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri content =
      fail e := by
  simp only [rmcp.model.content.ContentBlock.embedded_text, h_uri_into,
    Proofs.External.ElicitationSchema.to_owned_toStr, h_content_into, bind_ok, bind_fail]

/-- **Spec theorem for `rmcp::model::content::ContentBlock::resource_link`** (B22)

`ContentBlock::ResourceLink` of the resource unchanged (line 308). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem resource_link_spec (resource : model.resource.Resource) :
    resource_link resource ⦃ (result : model.content.ContentBlock) =>
      result = .ResourceLink resource ⦄ := by
  simp only [rmcp.model.content.ContentBlock.resource_link, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::ContentBlock::as_text`** (B23)

`some t` exactly when `self` is `Text t` (line 313), `none` for the four other variants (line
314). The Rust result is a reference into `self` (not stated, see "Not covered"). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem as_text_spec (self : model.content.ContentBlock) :
    self.as_text ⦃ (result : Option model.content.TextContent) =>
      result =
        match self with
        | .Text t => some t
        | _ => none ⦄ := by
  cases self <;> simp only [rmcp.model.content.ContentBlock.as_text, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::ContentBlock::as_image`** (B24)

`some i` exactly when `self` is `Image i` (line 320), `none` for the four other variants (line
321). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem as_image_spec (self : model.content.ContentBlock) :
    self.as_image ⦃ (result : Option model.content.ImageContent) =>
      result =
        match self with
        | .Image i => some i
        | _ => none ⦄ := by
  cases self <;> simp only [rmcp.model.content.ContentBlock.as_image, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::ContentBlock::as_resource`** (B25)

`some r` exactly when `self` is `Resource r` (line 327), `none` for the four other variants (line
328). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem as_resource_spec (self : model.content.ContentBlock) :
    self.as_resource ⦃ (result : Option model.content.EmbeddedResource) =>
      result =
        match self with
        | .Resource r => some r
        | _ => none ⦄ := by
  cases self <;> simp only [rmcp.model.content.ContentBlock.as_resource, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::ContentBlock::as_resource_link`** (B26)

`some l` exactly when `self` is `ResourceLink l` (line 334), `none` for the four other variants
(line 335). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem as_resource_link_spec (self : model.content.ContentBlock) :
    self.as_resource_link ⦃ (result : Option model.resource.Resource) =>
      result =
        match self with
        | .ResourceLink l => some l
        | _ => none ⦄ := by
  cases self <;> simp only [rmcp.model.content.ContentBlock.as_resource_link, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::content::ContentBlock::as_audio`** (B27)

`some a` exactly when `self` is `Audio a` (line 341), `none` for the four other variants (line
342). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem as_audio_spec (self : model.content.ContentBlock) :
    self.as_audio ⦃ (result : Option model.content.AudioContent) =>
      result =
        match self with
        | .Audio a => some a
        | _ => none ⦄ := by
  cases self <;> simp only [rmcp.model.content.ContentBlock.as_audio, WP.spec_ok]

/-- **B17 then B23**: `ContentBlock::text(text).as_text()` is `Some` of the `TextContent` with
the converted text and no `_meta` or annotations (lines 280–282, 311–316; B01). Premise: caller
code. Placement: mentions the intermediate B17, `Internal`. -/
theorem as_text_text {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    (do
      let b ← ContentBlock.text coreconvertIntoT0StringInst text
      b.as_text) ⦃ (result : Option model.content.TextContent) =>
      result = some { text := text_string, «meta» := none, annotations := none } ⦄ := by
  step with text_spec as ⟨b, hb⟩
  step with as_text_spec as ⟨r, hr⟩
  simp only [hr, hb]

/-- **B18 then B23**: `ContentBlock::image(data, mime_type).as_text()` is `None` (lines 284–286,
311–316). Premise: caller code (both conversions succeed). Placement: top-level, `Specs`. -/
theorem as_text_image {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string mime_type_string : String)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = ok mime_type_string) :
    (do
      let b ← image coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type
      b.as_text) ⦃ (result : Option model.content.TextContent) =>
      result = none ⦄ := by
  step with image_spec as ⟨b, hb⟩
  step with as_text_spec as ⟨r, hr⟩
  simp only [hr, hb]

/-- **B21 = B20 after U16**: `ContentBlock::embedded_text(uri, content)` and
`ContentBlock::resource(ResourceContents::text(content, uri))` (`resource.rs` lines 193–200) are
the same `Result`, for every `Into` instance and argument, failures included: both convert `uri`,
then the literal `"text/plain"` (line 300 here, `to_owned` after hunk C1; `resource.rs` line 196,
`into` through `From<&str> for String`, the same model: `from_eq_to_owned`), then the content,
and wrap the same `TextResourceContents` in `EmbeddedResource::new`. The two take URI and content
in opposite argument order (R2, bug, decision BS2). With the U16 statement
(`Theorems.resource.ResourceContents.text`) this gives `embedded_text_spec` again. No premise.
Placement: top-level, `Specs`. -/
theorem embedded_text_eq_resource_text {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) (content : T1) :
    embedded_text coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri content =
      (do
        let c ← model.resource.ResourceContents.text coreconvertIntoT1StringInst
          coreconvertIntoT0StringInst content uri
        ContentBlock.resource c) := by
  simp only [rmcp.model.content.ContentBlock.embedded_text,
    rmcp.model.resource.ResourceContents.text, rmcp.model.content.ContentBlock.resource,
    Proofs.External.ElicitationSchema.to_owned_toStr, Proofs.External.Resource.into_toStr,
    bind_ok, Std.bind_assoc]

end rmcp.model.content.ContentBlock

namespace rmcp.model.content.ContentBlock.Insts.RmcpModelContentIntoContents

/-! ## B28–B30: the `IntoContents` impls (upstream lines 363–379) -/

/-- **Spec theorem for `<ContentBlock as IntoContents>::into_contents`** (B28)

The vector `vec![self]` (line 365): its list is `[self]`. No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem into_contents_spec (self : model.content.ContentBlock) :
    into_contents self ⦃ (result : alloc.vec.Vec model.content.ContentBlock) =>
      result.val = [self] ⦄ := by
  simp only [rmcp.model.content.ContentBlock.Insts.RmcpModelContentIntoContents.into_contents,
    lift, Std.Array.to_slice, alloc.slice.Slice.into_vec, bind_ok, WP.spec_ok,
    alloc.vec.Vec.val, Slice.from_val, Std.Array.make_val]

end rmcp.model.content.ContentBlock.Insts.RmcpModelContentIntoContents

namespace rmcp.alloc.string.String.Insts.RmcpModelContentIntoContents

/-- **Spec theorem for `<String as IntoContents>::into_contents`** (B29)

The vector `vec![ContentBlock::text(self)]` (line 371): its list is the one `Text` block whose text
is `self`, with `meta` and `annotations` `None` (B17, B01; the `Into<String>` of `String` is the
identity). Also for `self = ""`: one block with empty text, not the empty vector (R6, bug, decision
BS2). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem into_contents_spec (self : String) :
    into_contents self ⦃ (result : alloc.vec.Vec model.content.ContentBlock) =>
      result.val = [.Text { text := self, «meta» := none, annotations := none }] ⦄ := by
  simp only [rmcp.alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents,
    rmcp.model.content.ContentBlock.text, rmcp.model.content.TextContent.new,
    core.convert.IntoFrom.into, core.convert.FromSame.from, lift, Std.Array.to_slice,
    alloc.slice.Slice.into_vec, bind_ok, WP.spec_ok, alloc.vec.Vec.val, Slice.from_val,
    Std.Array.make_val]

end rmcp.alloc.string.String.Insts.RmcpModelContentIntoContents

namespace rmcp.Tuple.Insts.RmcpModelContentIntoContents

/-- **Spec theorem for `<() as IntoContents>::into_contents`** (B30)

The vector `vec![]` (line 377): its list is empty (R6, bug, decision BS2). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem into_contents_spec (self : Unit) :
    into_contents self ⦃ (result : alloc.vec.Vec model.content.ContentBlock) =>
      result.val = [] ⦄ := by
  simp only [rmcp.Tuple.Insts.RmcpModelContentIntoContents.into_contents, alloc.vec.Vec.new,
    alloc.vec.Vec.from_val, WP.spec_ok]

end rmcp.Tuple.Insts.RmcpModelContentIntoContents
