/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Proofs.External.Resource

@[expose] public section

/-!
# Spec theorems for the resource model (U01–U19)

The `Resource` constructor and builders (U01 `new`, U02–U08 `with_title`, `with_description`,
`with_mime_type`, `with_size`, `with_icons`, `with_meta`, `with_annotations`), the
`ResourceTemplate` constructor and builders (U09 `new`, U10–U15), and the `ResourceContents`
constructors (U16 `text`, U17 `blob`) and builders (U18 `with_mime_type`, U19 `with_meta`), with
the failure companions of their caller `Into` conversions, then the compositions of U16 and U17
with U18. Statements as signed off on 2026-11-30 (decision US1); restated in
`formal/specs/Specs/Model/Resource.lean`. Proved by unfolding (U16 with the law `into_toStr` of
the `From<&str> for String` model for the literal `"text/plain"`; U18 and U19 by cases on the
variant); the compositions follow from the spec theorems by `step`.

Source: "crates/rmcp/src/model/resource.rs", lines 40–226 at upstream `7caec76` (all targets
unmodified). The per-function lines in the theorem docstrings are upstream lines.
-/

open Aeneas Aeneas.Std Result

namespace rmcp.model.resource.Resource

/-! ## U01–U08: `Resource` (upstream lines 40–89) -/

/-- **Spec theorem for `rmcp::model::resource::Resource::new`** (U01)

Exactly the struct of lines 42–52: `uri` and `name` are the results of the caller's two `into`
conversions (evaluated in this order, lines 43, 44); `title`, `description`, `mime_type`, `size`,
`icons`, `meta`, `annotations` are `None` (lines 45–51). Premise: caller code. -/
@[step]
theorem new_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) («name» : T1)
    (uri_string name_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri «name» ⦃
      (result : model.resource.Resource) =>
      result =
        { uri := uri_string, «name» := name_string, title := none, description := none,
          mime_type := none, size := none, icons := none, «meta» := none,
          annotations := none } ⦄ := by
  simp only [new, h_uri_into, h_name_into, bind_ok, WP.spec_ok]

/-- **U01 failure companion (`uri`)**: if the conversion of `uri` fails, `new` fails with the
same error (line 43 is evaluated first; `name` is not converted). -/
theorem new_fail_uri {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) («name» : T1)
    (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri «name» = fail e := by
  simp only [new, h_uri_into, bind_fail]

/-- **U01 failure companion (`name`)**: if `uri` converts and the conversion of `name` fails,
`new` fails with that error (line 44 after line 43). -/
theorem new_fail_name {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) («name» : T1)
    (uri_string : String) (e : Error)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri «name» = fail e := by
  simp only [new, h_uri_into, h_name_into, bind_ok, bind_fail]

/-- **Spec theorem for `rmcp::model::resource::Resource::with_title`** (U02)

`self` with `title := Some(title.into())`, every other field unchanged (lines 55–58). Premise:
caller code. -/
@[step]
theorem with_title_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃ (result : model.resource.Resource) =>
      result = { self with title := some title_string } ⦄ := by
  simp only [rmcp.model.resource.Resource.with_title, h_title_into, bind_ok, WP.spec_ok]

/-- **U02 failure companion**: if the caller's conversion fails, `with_title` fails with the
same error (line 56, the only fallible step). -/
theorem with_title_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e := by
  simp only [rmcp.model.resource.Resource.with_title, h_title_into, bind_fail]

/-- **Spec theorem for `rmcp::model::resource::Resource::with_description`** (U03)

`self` with `description := Some(description.into())`, every other field unchanged (lines
60–63). Premise: caller code. -/
@[step]
theorem with_description_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (description : T0) (description_string : String)
    (h_description_into : coreconvertIntoT0StringInst.into description = ok description_string) :
    with_description coreconvertIntoT0StringInst self description ⦃
      (result : model.resource.Resource) =>
      result = { self with description := some description_string } ⦄ := by
  simp only [rmcp.model.resource.Resource.with_description, h_description_into, bind_ok,
    WP.spec_ok]

/-- **U03 failure companion**: if the caller's conversion fails, `with_description` fails with
the same error (line 61, the only fallible step). -/
theorem with_description_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (description : T0) (e : Error)
    (h_description_into : coreconvertIntoT0StringInst.into description = fail e) :
    with_description coreconvertIntoT0StringInst self description = fail e := by
  simp only [rmcp.model.resource.Resource.with_description, h_description_into, bind_fail]

/-- **Spec theorem for `rmcp::model::resource::Resource::with_mime_type`** (U04)

`self` with `mime_type := Some(mime_type.into())`, every other field unchanged (lines 65–68).
The string is not checked to be a MIME type (R4, bug, decision US2). Premise:
caller code. -/
@[step]
theorem with_mime_type_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (mime_type : T0) (mime_type_string : String)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = ok mime_type_string) :
    with_mime_type coreconvertIntoT0StringInst self mime_type ⦃
      (result : model.resource.Resource) =>
      result = { self with mime_type := some mime_type_string } ⦄ := by
  simp only [rmcp.model.resource.Resource.with_mime_type, h_mime_type_into, bind_ok, WP.spec_ok]

/-- **U04 failure companion**: if the caller's conversion fails, `with_mime_type` fails with the
same error (line 66, the only fallible step). -/
theorem with_mime_type_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (mime_type : T0) (e : Error)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = fail e) :
    with_mime_type coreconvertIntoT0StringInst self mime_type = fail e := by
  simp only [rmcp.model.resource.Resource.with_mime_type, h_mime_type_into, bind_fail]

/-- **Spec theorem for `rmcp::model::resource::Resource::with_size`** (U05)  `self` with `size :=
Some(size)`, every other field unchanged (lines 70–73), for every `u64` (no check against any
content, R4; `ResourceTemplate` has no such builder, R2; bugs, decision US2). No premise. -/
@[step]
theorem with_size_spec (self : model.resource.Resource) (size : U64) :
    self.with_size size ⦃ (result : model.resource.Resource) =>
      result = { self with size := some size } ⦄ := by
  simp only [rmcp.model.resource.Resource.with_size, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::resource::Resource::with_icons`** (U06)

`self` with `icons := Some(icons)`, every other field unchanged (lines 75–78); a previous list is
replaced, not extended (R5, bug, decision US2). No premise. -/
@[step]
theorem with_icons_spec (self : model.resource.Resource) (icons : alloc.vec.Vec model.Icon) :
    self.with_icons icons ⦃ (result : model.resource.Resource) =>
      result = { self with icons := some icons } ⦄ := by
  simp only [rmcp.model.resource.Resource.with_icons, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::resource::Resource::with_meta`** (U07)

`self` with `meta := Some(meta)`, every other field unchanged (lines 80–83); a previous `_meta` is
replaced, not merged (R5, bug, decision US2). The drop of the replaced
`MetaObject` is not modelled (stated exception, decision UD1). No premise. -/
@[step]
theorem with_meta_spec (self : model.resource.Resource) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.resource.Resource) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [rmcp.model.resource.Resource.with_meta, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::resource::Resource::with_annotations`** (U08)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 85–88). No
premise. -/
@[step]
theorem with_annotations_spec (self : model.resource.Resource)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.resource.Resource) =>
      result = { self with annotations := some annotations } ⦄ := by
  simp only [rmcp.model.resource.Resource.with_annotations, WP.spec_ok]

end rmcp.model.resource.Resource

namespace rmcp.model.resource.ResourceTemplate

/-! ## U09–U15: `ResourceTemplate` (upstream lines 121–164) -/

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::new`** (U09)

Exactly the struct of lines 123–132: `uri_template` and `name` are the results of the caller's
two `into` conversions (in this order, lines 124, 125); `title`, `description`, `mime_type`,
`icons`, `meta`, `annotations` are `None` (lines 126–131). The struct has no `size` field (lines
96–119; R2, bug, decision US2), and the template is not checked to be an RFC
6570 template (R4). Premise: caller code. -/
@[step]
theorem new_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri_template : T0)
    («name» : T1) (uri_template_string name_string : String)
    (h_uri_template_into : coreconvertIntoT0StringInst.into uri_template = ok uri_template_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri_template «name» ⦃
      (result : model.resource.ResourceTemplate) =>
      result =
        { uri_template := uri_template_string, «name» := name_string, title := none,
          description := none, mime_type := none, icons := none, «meta» := none,
          annotations := none } ⦄ := by
  simp only [new, h_uri_template_into, h_name_into, bind_ok, WP.spec_ok]

/-- **U09 failure companion (`uri_template`)**: if the conversion of `uri_template` fails, `new`
fails with the same error (line 124 is evaluated first; `name` is not converted). -/
theorem new_fail_uri_template {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri_template : T0)
    («name» : T1) (e : Error)
    (h_uri_template_into : coreconvertIntoT0StringInst.into uri_template = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri_template «name» = fail e := by
  simp only [new, h_uri_template_into, bind_fail]

/-- **U09 failure companion (`name`)**: if `uri_template` converts and the conversion of `name`
fails, `new` fails with that error (line 125 after line 124). -/
theorem new_fail_name {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri_template : T0)
    («name» : T1) (uri_template_string : String) (e : Error)
    (h_uri_template_into : coreconvertIntoT0StringInst.into uri_template = ok uri_template_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri_template «name» = fail e := by
  simp only [new, h_uri_template_into, h_name_into, bind_ok, bind_fail]

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_title`** (U10)

`self` with `title := Some(title.into())`, every other field unchanged (lines 135–138). Premise:
caller code. -/
@[step]
theorem with_title_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃
      (result : model.resource.ResourceTemplate) =>
      result = { self with title := some title_string } ⦄ := by
  simp only [rmcp.model.resource.ResourceTemplate.with_title, h_title_into, bind_ok, WP.spec_ok]

/-- **U10 failure companion**: if the caller's conversion fails, `with_title` fails with the
same error (line 136, the only fallible step). -/
theorem with_title_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e := by
  simp only [rmcp.model.resource.ResourceTemplate.with_title, h_title_into, bind_fail]

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_description`** (U11)

`self` with `description := Some(description.into())`, every other field unchanged (lines
140–143). Premise: caller code. -/
@[step]
theorem with_description_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (description : T0) (description_string : String)
    (h_description_into : coreconvertIntoT0StringInst.into description = ok description_string) :
    with_description coreconvertIntoT0StringInst self description ⦃
      (result : model.resource.ResourceTemplate) =>
      result = { self with description := some description_string } ⦄ := by
  simp only [rmcp.model.resource.ResourceTemplate.with_description, h_description_into, bind_ok,
    WP.spec_ok]

/-- **U11 failure companion**: if the caller's conversion fails, `with_description` fails with
the same error (line 141, the only fallible step). -/
theorem with_description_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (description : T0) (e : Error)
    (h_description_into : coreconvertIntoT0StringInst.into description = fail e) :
    with_description coreconvertIntoT0StringInst self description = fail e := by
  simp only [rmcp.model.resource.ResourceTemplate.with_description, h_description_into,
    bind_fail]

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_mime_type`** (U12)

`self` with `mime_type := Some(mime_type.into())`, every other field unchanged (lines 145–148).
The string is not checked to be a MIME type (R4, bug, decision US2). Premise:
caller code. -/
@[step]
theorem with_mime_type_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (mime_type : T0) (mime_type_string : String)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = ok mime_type_string) :
    with_mime_type coreconvertIntoT0StringInst self mime_type ⦃
      (result : model.resource.ResourceTemplate) =>
      result = { self with mime_type := some mime_type_string } ⦄ := by
  simp only [rmcp.model.resource.ResourceTemplate.with_mime_type, h_mime_type_into, bind_ok,
    WP.spec_ok]

/-- **U12 failure companion**: if the caller's conversion fails, `with_mime_type` fails with the
same error (line 146, the only fallible step). -/
theorem with_mime_type_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (mime_type : T0) (e : Error)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = fail e) :
    with_mime_type coreconvertIntoT0StringInst self mime_type = fail e := by
  simp only [rmcp.model.resource.ResourceTemplate.with_mime_type, h_mime_type_into, bind_fail]

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_icons`** (U13)

`self` with `icons := Some(icons)`, every other field unchanged (lines 150–153); a previous list
is replaced, not extended (R5, bug, decision US2). No premise. -/
@[step]
theorem with_icons_spec (self : model.resource.ResourceTemplate)
    (icons : alloc.vec.Vec model.Icon) :
    self.with_icons icons ⦃ (result : model.resource.ResourceTemplate) =>
      result = { self with icons := some icons } ⦄ := by
  simp only [rmcp.model.resource.ResourceTemplate.with_icons, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_meta`** (U14)

`self` with `meta := Some(meta)`, every other field unchanged (lines 155–158); a previous `_meta`
is replaced, not merged (R5, bug, decision US2). The drop of the replaced
`MetaObject` is not modelled (stated exception, decision UD1). No premise. -/
@[step]
theorem with_meta_spec (self : model.resource.ResourceTemplate)
    («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.resource.ResourceTemplate) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [rmcp.model.resource.ResourceTemplate.with_meta, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_annotations`** (U15)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 160–163). No
premise. -/
@[step]
theorem with_annotations_spec (self : model.resource.ResourceTemplate)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.resource.ResourceTemplate) =>
      result = { self with annotations := some annotations } ⦄ := by
  simp only [rmcp.model.resource.ResourceTemplate.with_annotations, WP.spec_ok]

end rmcp.model.resource.ResourceTemplate

namespace rmcp.model.resource.ResourceContents

/-! ## U16–U19: `ResourceContents` (upstream lines 192–226)

The function `text` (`blob`) is written `ResourceContents.text` (`ResourceContents.blob`) below,
since the parameter of the same name shadows it inside the statement. -/

/-- **Spec theorem for `rmcp::model::resource::ResourceContents::text`** (U16)

Exactly `TextResourceContents` of lines 194–199: `uri` and `text` are the results of the caller's
two `into` conversions, `mime_type` is `Some("text/plain".into())`, i.e. `some "text/plain"`
(line 196; law `into_toStr` of the `From<&str> for String` model), and `meta` is `None` (line
198). The conversions run in the order `uri` (line 195), the literal (line 196), `text` (line
197), although `text` is the first parameter (line 193; R3). The preset MIME type does not depend
on the text (R1). Bugs, decision US2. Premise: caller code. -/
@[step]
theorem text_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (text : T0) (uri : T1)
    (text_string uri_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string)
    (h_uri_into : coreconvertIntoT1StringInst.into uri = ok uri_string) :
    ResourceContents.text coreconvertIntoT0StringInst coreconvertIntoT1StringInst text uri ⦃
      (result : model.resource.ResourceContents) =>
      result = .TextResourceContents uri_string (some "text/plain") text_string none ⦄ := by
  simp only [rmcp.model.resource.ResourceContents.text, h_uri_into,
    Proofs.External.Resource.into_toStr, h_text_into, bind_ok, WP.spec_ok]

/-- **U16 failure companion (`uri`)**: if the conversion of `uri` fails, `text` fails with the
same error (line 195 is evaluated first; neither the literal nor `text` is converted; R3). -/
theorem text_fail_uri {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (text : T0) (uri : T1)
    (e : Error) (h_uri_into : coreconvertIntoT1StringInst.into uri = fail e) :
    ResourceContents.text coreconvertIntoT0StringInst coreconvertIntoT1StringInst text uri =
      fail e := by
  simp only [rmcp.model.resource.ResourceContents.text, h_uri_into, bind_fail]

/-- **U16 failure companion (`text`)**: if `uri` converts and the conversion of `text` fails,
`text` fails with that error (line 197, after line 195 and the literal of line 196, which cannot
fail under the model: law `into_toStr`). -/
theorem text_fail_text {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (text : T0) (uri : T1)
    (uri_string : String) (e : Error)
    (h_uri_into : coreconvertIntoT1StringInst.into uri = ok uri_string)
    (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    ResourceContents.text coreconvertIntoT0StringInst coreconvertIntoT1StringInst text uri =
      fail e := by
  simp only [rmcp.model.resource.ResourceContents.text, h_uri_into,
    Proofs.External.Resource.into_toStr, h_text_into, bind_ok, bind_fail]

/-- **Spec theorem for `rmcp::model::resource::ResourceContents::blob`** (U17)

Exactly `BlobResourceContents` of lines 203–208: `uri` and `blob` are the results of the caller's
two `into` conversions (in the order `uri`, line 204, then `blob`, line 206, although `blob` is
the first parameter, line 202; R3); `mime_type` (line 205, unlike `text`: R1) and `meta` (line
207) are `None`. The string is not checked to be Base64 (R4). Bugs, decision
US2. Premise: caller code. -/
@[step]
theorem blob_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (blob : T0) (uri : T1)
    (blob_string uri_string : String)
    (h_blob_into : coreconvertIntoT0StringInst.into blob = ok blob_string)
    (h_uri_into : coreconvertIntoT1StringInst.into uri = ok uri_string) :
    ResourceContents.blob coreconvertIntoT0StringInst coreconvertIntoT1StringInst blob uri ⦃
      (result : model.resource.ResourceContents) =>
      result = .BlobResourceContents uri_string none blob_string none ⦄ := by
  simp only [rmcp.model.resource.ResourceContents.blob, h_uri_into, h_blob_into, bind_ok,
    WP.spec_ok]

/-- **U17 failure companion (`uri`)**: if the conversion of `uri` fails, `blob` fails with the
same error (line 204 is evaluated first; `blob` is not converted; R3). -/
theorem blob_fail_uri {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (blob : T0) (uri : T1)
    (e : Error) (h_uri_into : coreconvertIntoT1StringInst.into uri = fail e) :
    ResourceContents.blob coreconvertIntoT0StringInst coreconvertIntoT1StringInst blob uri =
      fail e := by
  simp only [rmcp.model.resource.ResourceContents.blob, h_uri_into, bind_fail]

/-- **U17 failure companion (`blob`)**: if `uri` converts and the conversion of `blob` fails,
`blob` fails with that error (line 206 after line 204). -/
theorem blob_fail_blob {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (blob : T0) (uri : T1)
    (uri_string : String) (e : Error)
    (h_uri_into : coreconvertIntoT1StringInst.into uri = ok uri_string)
    (h_blob_into : coreconvertIntoT0StringInst.into blob = fail e) :
    ResourceContents.blob coreconvertIntoT0StringInst coreconvertIntoT1StringInst blob uri =
      fail e := by
  simp only [rmcp.model.resource.ResourceContents.blob, h_uri_into, h_blob_into, bind_ok,
    bind_fail]

/-- **Spec theorem for `rmcp::model::resource::ResourceContents::with_mime_type`** (U18)

The same variant as `self`, with `mime_type := Some(mime_type.into())` and `uri`, the text or
blob, and `meta` unchanged (lines 211–217: one arm per variant, lines 213, 214, each assigning
only `mime_type`). Premise: caller code. -/
@[step]
theorem with_mime_type_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceContents) (mime_type : T0) (mime_type_string : String)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = ok mime_type_string) :
    with_mime_type coreconvertIntoT0StringInst self mime_type ⦃
      (result : model.resource.ResourceContents) =>
      result =
        match self with
        | .TextResourceContents uri _ text «meta» =>
          .TextResourceContents uri (some mime_type_string) text «meta»
        | .BlobResourceContents uri _ blob «meta» =>
          .BlobResourceContents uri (some mime_type_string) blob «meta» ⦄ := by
  cases self <;>
    simp only [rmcp.model.resource.ResourceContents.with_mime_type, h_mime_type_into, bind_ok,
      WP.spec_ok]

/-- **U18 failure companion**: for either variant of `self`, if the caller's conversion fails,
`with_mime_type` fails with the same error (lines 213, 214: each arm's only fallible step). -/
theorem with_mime_type_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceContents) (mime_type : T0) (e : Error)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = fail e) :
    with_mime_type coreconvertIntoT0StringInst self mime_type = fail e := by
  cases self <;>
    simp only [rmcp.model.resource.ResourceContents.with_mime_type, h_mime_type_into, bind_fail]

/-- **Spec theorem for `rmcp::model::resource::ResourceContents::with_meta`** (U19)

The same variant as `self`, with `meta := Some(meta)` and `uri`, `mime_type` and the text or blob
unchanged (lines 219–225: one arm per variant, lines 221, 222, each assigning only `meta`); a
previous `_meta` is replaced, not merged (R5, bug, decision US2). The drop of
the replaced `MetaObject` is not modelled (stated exception, decision UD1). No premise. -/
@[step]
theorem with_meta_spec (self : model.resource.ResourceContents)
    («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.resource.ResourceContents) =>
      result =
        match self with
        | .TextResourceContents uri mime_type text _ =>
          .TextResourceContents uri mime_type text (some «meta»)
        | .BlobResourceContents uri mime_type blob _ =>
          .BlobResourceContents uri mime_type blob (some «meta») ⦄ := by
  cases self <;> simp only [rmcp.model.resource.ResourceContents.with_meta, WP.spec_ok]

/-- **U16 then U18**: `ResourceContents::text(text, uri).with_mime_type(mime_type)` is the text
variant with the given MIME type in place of the preset `"text/plain"` and no `_meta` (lines
193–200, 211–217; R1). Premise: caller code (the three conversions). -/
theorem with_mime_type_text {T0 T1 T2 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String)
    (coreconvertIntoT2StringInst : core.convert.Into T2 String) (text : T0) (uri : T1)
    (mime_type : T2) (text_string uri_string mime_type_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string)
    (h_uri_into : coreconvertIntoT1StringInst.into uri = ok uri_string)
    (h_mime_type_into : coreconvertIntoT2StringInst.into mime_type = ok mime_type_string) :
    (do
      let c ← ResourceContents.text coreconvertIntoT0StringInst coreconvertIntoT1StringInst text uri
      with_mime_type coreconvertIntoT2StringInst c mime_type) ⦃
      (result : model.resource.ResourceContents) =>
      result = .TextResourceContents uri_string (some mime_type_string) text_string none ⦄ := by
  step with text_spec as ⟨c, hc⟩
  step with with_mime_type_spec as ⟨r, hr⟩
  simp only [hr, hc]

/-- **U17 then U18**: `ResourceContents::blob(blob, uri).with_mime_type(mime_type)` is the blob
variant with the given MIME type and no `_meta` (lines 202–209, 211–217). Premise: caller code
(the three conversions). -/
theorem with_mime_type_blob {T0 T1 T2 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String)
    (coreconvertIntoT2StringInst : core.convert.Into T2 String) (blob : T0) (uri : T1)
    (mime_type : T2) (blob_string uri_string mime_type_string : String)
    (h_blob_into : coreconvertIntoT0StringInst.into blob = ok blob_string)
    (h_uri_into : coreconvertIntoT1StringInst.into uri = ok uri_string)
    (h_mime_type_into : coreconvertIntoT2StringInst.into mime_type = ok mime_type_string) :
    (do
      let c ← ResourceContents.blob coreconvertIntoT0StringInst coreconvertIntoT1StringInst blob uri
      with_mime_type coreconvertIntoT2StringInst c mime_type) ⦃
      (result : model.resource.ResourceContents) =>
      result = .BlobResourceContents uri_string (some mime_type_string) blob_string none ⦄ := by
  step with blob_spec as ⟨c, hc⟩
  step with with_mime_type_spec as ⟨r, hr⟩
  simp only [hr, hc]

end rmcp.model.resource.ResourceContents
