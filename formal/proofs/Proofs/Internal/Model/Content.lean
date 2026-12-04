/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Model.Content

@[expose] public section

/-!
# Internal spec file for `content.rs` (intermediate functions)

The public API of `content.rs` that `formal/specs/` states is its **top-level** public functions
only: those that no other verified function calls (`formal/specs/Specs/Model/Content.lean`). This
file holds the rest of the verified content-model statements (B01–B30): the **intermediate
public functions**, `pub` in upstream rmcp but called by a top-level one, with their failure
companions and the compositions that mention one of them.

| ID | Function | Class | Called by | File |
|---|---|---|---|---|
| B01 | `TextContent::new` | intermediate | B17 | Internal |
| B04 | `ImageContent::new` | intermediate | B18 | Internal |
| B07 | `AudioContent::new` | intermediate | B19 | Internal |
| B10 | `EmbeddedResource::new` | intermediate | B20, B21 | Internal |
| B14 | `ToolUseContent::new` | intermediate | O12 (`model.rs`) | Internal |
| B15 | `ToolResultContent::new` | intermediate | O13 (`model.rs`) | Internal |
| B17 | `ContentBlock::text` | intermediate | B29, P11 (`prompt.rs`) | Internal |
| B23 | `ContentBlock::as_text` | intermediate | D07 (`model.rs`) | Internal |

One row per theorem below, or per group of failure companions; the theorem is
`Theorems.content.<Statement>` without `_spec`.

| ID | Function | Statement | Guarantee | Premises | Class |
|---|---|---|---|---|---|
| B01 | `TextContent::new` | `TextContent.new_spec` | exactly the struct: `text` the `into` result, `meta`, `annotations` `None` | caller code | intermediate (B17) |
| B01 | `TextContent::new` | `TextContent.new_fail` | a failing conversion is the outcome | caller code | intermediate (B17) |
| B04 | `ImageContent::new` | `ImageContent.new_spec` | exactly the struct: `data`, `mime_type` the two `into` results, `meta`, `annotations` `None` (R4) | caller code | intermediate (B18) |
| B04 | `ImageContent::new` | `ImageContent.new_fail_data`, `ImageContent.new_fail_mime_type` | the first failing conversion, in Rust's order, is the outcome | caller code | intermediate (B18) |
| B07 | `AudioContent::new` | `AudioContent.new_spec` | as B04 (R4) | caller code | intermediate (B19) |
| B07 | `AudioContent::new` | `AudioContent.new_fail_data`, `AudioContent.new_fail_mime_type` | as for B04 | caller code | intermediate (B19) |
| B10 | `EmbeddedResource::new` | `EmbeddedResource.new_spec` | exactly the struct: the resource unchanged, `meta`, `annotations` `None` | none | intermediate (B20, B21) |
| B14 | `ToolUseContent::new` | `ToolUseContent.new_spec` | exactly the struct: `id`, `name` the two `into` results, `input` unchanged, `meta` `None` (R5) | caller code | intermediate (O12) |
| B14 | `ToolUseContent::new` | `ToolUseContent.new_fail_id`, `ToolUseContent.new_fail_name` | the first failing conversion, in Rust's order, is the outcome | caller code | intermediate (O12) |
| B15 | `ToolResultContent::new` | `ToolResultContent.new_spec` | exactly the struct: `tool_use_id` the `into` result, `content` unchanged, `meta`, `structured_content`, `is_error` `None` (R5) | caller code | intermediate (O13) |
| B15 | `ToolResultContent::new` | `ToolResultContent.new_fail` | a failing conversion is the outcome | caller code | intermediate (O13) |
| B17 | `ContentBlock::text` | `ContentBlock.text_spec` | `Text` of the B01 struct | caller code | intermediate (B29, P11) |
| B17 | `ContentBlock::text` | `ContentBlock.text_fail` | a failing conversion is the outcome | caller code | intermediate (B29, P11) |
| B23 | `ContentBlock::as_text` | `ContentBlock.as_text_spec` | `some t` for `Text t`, `none` for the other four variants | none | intermediate (D07) |
| B17+B23 | `text(t).as_text()` | `ContentBlock.as_text_text` | `some` of the B01 struct | caller code | internal composition |
| B18+B23 | `image(d, m).as_text()` | `ContentBlock.as_text_image` | `none` | caller code | internal composition |

So 8 targets, 9 failure companions and 2 compositions: 19 statements. Their text, IDs, proofs and
sign-off (spec owner, 2026-11-30, decision BS1) are those of the signed-off statements; only their
place differs. B14 `ToolUseContent::new` and B15 `ToolResultContent::new` are here since
2026-12-03 (decision OD8): the sampling API of `model.rs` calls them (O12
`SamplingMessageContentBlock::tool_use`, O13 `tool_result`, `model.rs` upstream lines 3059–3065),
which makes them intermediate; their five statements and restatements moved here from
`formal/specs/Specs/Model/Content.lean` unchanged, so their docstrings still read "Placement:
top-level, `Specs`" as signed off. B23 `ContentBlock::as_text` is here since 2026-12-04 (decision
DD6): the tool-call API of `model.rs` calls it (D07 `CallToolResult::into_typed`, `model.rs`
upstream line 4378), which makes it intermediate; its statement and the composition
`as_text_image` (B18+B23), which mentions it, moved here from
`formal/specs/Specs/Model/Content.lean` unchanged, with the same signed-off "Placement: top-level,
`Specs`" in their docstrings. The premise keys, the external models, the exceptions not
covered, the bugs (R4, bug H35, and R5, bug H36, here, decision BS2), the Rust tests, the
translated configuration, line citations and linkage are as stated in
`formal/specs/Specs/Model/Content.lean` ("Premises", "External models used", "Not covered", "Bugs
H32–H37 (decision BS2)", "Rust tests", "Provenance"). All eight targets are translated from the
unmodified source (`ORIGINAL`).

## Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.content.<Type>.<function>`
(compositions and companions keep the name of their statement), proved by its spec theorem in
`formal/proofs/Proofs/Model/Content.lean`, and followed by the assumptions its proof depends on,
checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace of the
function (`theorem _root_.Theorems.…`), so that the statement text is unchanged.

*External models used:* none beyond the caller's `Into` instances, which the premises fix. No
statement reaches a native-code assumption.
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statement; theorem named in full

namespace rmcp.model.content.TextContent

/-! ## B01–B03: `TextContent` (upstream lines 37–55) -/

/-- **Spec theorem for `rmcp::model::content::TextContent::new`** (B01)

Exactly the struct of lines 39–43: `text` is the result of the caller's `into` conversion (line
40); `meta` and `annotations` are `None` (lines 41, 42). The text is stored as converted, not
trimmed or checked (R4, bug, decision BS2). Premise: caller code.
Placement: intermediate (called by B17), `Internal`. -/
theorem _root_.Theorems.content.TextContent.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    new coreconvertIntoT0StringInst text ⦃ (result : model.content.TextContent) =>
      result = { text := text_string, «meta» := none, annotations := none } ⦄ :=
  rmcp.model.content.TextContent.new_spec coreconvertIntoT0StringInst text text_string h_text_into

/--
info: 'Theorems.content.TextContent.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.TextContent.new

/-- **B01 failure companion**: if the caller's conversion fails, `new` fails with the same error
(line 40, the only fallible step). Placement: intermediate, `Internal`. -/
theorem _root_.Theorems.content.TextContent.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (e : Error) (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    new coreconvertIntoT0StringInst text = fail e :=
  rmcp.model.content.TextContent.new_fail coreconvertIntoT0StringInst text e h_text_into

/--
info: 'Theorems.content.TextContent.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.TextContent.new_fail

end rmcp.model.content.TextContent

namespace rmcp.model.content.ImageContent

/-! ## B04–B06: `ImageContent` (upstream lines 75–94) -/

/-- **Spec theorem for `rmcp::model::content::ImageContent::new`** (B04)

Exactly the struct of lines 77–82: `data` and `mime_type` are the results of the caller's two
`into` conversions (evaluated in this order, lines 78, 79); `meta` and `annotations` are `None`
(lines 80, 81). Neither string is checked (Base64, MIME type; R4, bug, decision
BS2). Premise: caller code. Placement: intermediate (called by B18), `Internal`. -/
theorem _root_.Theorems.content.ImageContent.new
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string mime_type_string : String)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = ok mime_type_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type ⦃
      (result : model.content.ImageContent) =>
      result =
        { data := data_string, mime_type := mime_type_string, «meta» := none,
          annotations := none } ⦄ :=
  rmcp.model.content.ImageContent.new_spec coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    data mime_type data_string mime_type_string h_data_into h_mime_type_into

/--
info: 'Theorems.content.ImageContent.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ImageContent.new

/-- **B04 failure companion (`data`)**: if the conversion of `data` fails, `new` fails with the
same error (line 78 is evaluated first; `mime_type` is not converted). Placement: intermediate,
`Internal`. -/
theorem _root_.Theorems.content.ImageContent.new_fail_data
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (e : Error) (h_data_into : coreconvertIntoT0StringInst.into data = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e :=
  rmcp.model.content.ImageContent.new_fail_data coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst data mime_type e h_data_into

/--
info: 'Theorems.content.ImageContent.new_fail_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ImageContent.new_fail_data

/-- **B04 failure companion (`mime_type`)**: if `data` converts and the conversion of
`mime_type` fails, `new` fails with that error (line 79 after line 78). Placement: intermediate,
`Internal`. -/
theorem _root_.Theorems.content.ImageContent.new_fail_mime_type {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string : String) (e : Error)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e :=
  rmcp.model.content.ImageContent.new_fail_mime_type coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst data mime_type data_string e h_data_into h_mime_type_into

/--
info: 'Theorems.content.ImageContent.new_fail_mime_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ImageContent.new_fail_mime_type

end rmcp.model.content.ImageContent

namespace rmcp.model.content.AudioContent

/-! ## B07–B09: `AudioContent` (upstream lines 114–133) -/

/-- **Spec theorem for `rmcp::model::content::AudioContent::new`** (B07)

Exactly the struct of lines 116–121: `data` and `mime_type` are the results of the caller's two
`into` conversions (evaluated in this order, lines 117, 118); `meta` and `annotations` are `None`
(lines 119, 120). Neither string is checked (Base64, MIME type; R4, bug, decision
BS2). Premise: caller code. Placement: intermediate (called by B19), `Internal`. -/
theorem _root_.Theorems.content.AudioContent.new
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string mime_type_string : String)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = ok mime_type_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type ⦃
      (result : model.content.AudioContent) =>
      result =
        { data := data_string, mime_type := mime_type_string, «meta» := none,
          annotations := none } ⦄ :=
  rmcp.model.content.AudioContent.new_spec coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    data mime_type data_string mime_type_string h_data_into h_mime_type_into

/--
info: 'Theorems.content.AudioContent.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.AudioContent.new

/-- **B07 failure companion (`data`)**: if the conversion of `data` fails, `new` fails with the
same error (line 117 is evaluated first; `mime_type` is not converted). Placement: intermediate,
`Internal`. -/
theorem _root_.Theorems.content.AudioContent.new_fail_data
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (e : Error) (h_data_into : coreconvertIntoT0StringInst.into data = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e :=
  rmcp.model.content.AudioContent.new_fail_data coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst data mime_type e h_data_into

/--
info: 'Theorems.content.AudioContent.new_fail_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.AudioContent.new_fail_data

/-- **B07 failure companion (`mime_type`)**: if `data` converts and the conversion of
`mime_type` fails, `new` fails with that error (line 118 after line 117). Placement:
intermediate, `Internal`. -/
theorem _root_.Theorems.content.AudioContent.new_fail_mime_type {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string : String) (e : Error)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e :=
  rmcp.model.content.AudioContent.new_fail_mime_type coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst data mime_type data_string e h_data_into h_mime_type_into

/--
info: 'Theorems.content.AudioContent.new_fail_mime_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.AudioContent.new_fail_mime_type

end rmcp.model.content.AudioContent

namespace rmcp.model.content.EmbeddedResource

/-! ## B10–B13: `EmbeddedResource` (upstream lines 151–176) -/

/-- **Spec theorem for `rmcp::model::content::EmbeddedResource::new`** (B10)

Exactly the struct of lines 153–157: `resource` is the argument unchanged (line 154; its own
`_meta`, if any, is kept); `meta` and `annotations` are `None` (lines 155, 156). No premise.
Placement: intermediate (called by B20, B21), `Internal`. -/
theorem _root_.Theorems.content.EmbeddedResource.new (resource : model.resource.ResourceContents) :
    new resource ⦃ (result : model.content.EmbeddedResource) =>
      result = { resource, «meta» := none, annotations := none } ⦄ :=
  rmcp.model.content.EmbeddedResource.new_spec resource

/--
info: 'Theorems.content.EmbeddedResource.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.EmbeddedResource.new

end rmcp.model.content.EmbeddedResource

namespace rmcp.model.content.ToolUseContent

/-! ## B14: `ToolUseContent` (upstream lines 215–224; deprecated, doc observation) -/

/-- **Spec theorem for `rmcp::model::content::ToolUseContent::new`** (B14)

Exactly the struct of lines 217–222: `id` and `name` are the results of the caller's two `into`
conversions (evaluated in this order, lines 218, 219); `input` is the argument unchanged (line
220); `meta` is `None` (line 221; R5, bug, decision BS2). The type is
deprecated (lines 183–186; doc observation, not stated); neither string is checked (R4).
Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ToolUseContent.new
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string name_string : String)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input ⦃
      (result : model.content.ToolUseContent) =>
      result = { id := id_string, «name» := name_string, input, «meta» := none } ⦄ :=
  rmcp.model.content.ToolUseContent.new_spec coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    id «name» input id_string name_string h_id_into h_name_into

/--
info: 'Theorems.content.ToolUseContent.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ToolUseContent.new

/-- **B14 failure companion (`id`)**: if the conversion of `id` fails, `new` fails with the same
error (line 218 is evaluated first; `name` is not converted). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ToolUseContent.new_fail_id
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input = fail e :=
  rmcp.model.content.ToolUseContent.new_fail_id coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst id «name» input e h_id_into

/--
info: 'Theorems.content.ToolUseContent.new_fail_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ToolUseContent.new_fail_id

/-- **B14 failure companion (`name`)**: if `id` converts and the conversion of `name` fails,
`new` fails with that error (line 219 after line 218). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ToolUseContent.new_fail_name
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string : String) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input = fail e :=
  rmcp.model.content.ToolUseContent.new_fail_name coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst id «name» input id_string e h_id_into h_name_into

/--
info: 'Theorems.content.ToolUseContent.new_fail_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ToolUseContent.new_fail_name

end rmcp.model.content.ToolUseContent

namespace rmcp.model.content.ToolResultContent

/-! ## B15: `ToolResultContent::new` (in upstream lines 226–246; deprecated, doc observation) -/

/-- **Spec theorem for `rmcp::model::content::ToolResultContent::new`** (B15)

Exactly the struct of lines 228–234: `tool_use_id` is the result of the caller's `into`
conversion (line 230); `content` is the argument unchanged (line 231); `meta`,
`structured_content` and `is_error` are `None` (lines 229, 232, 233; `is_error` is not
`Some(false)`; R5, bug, decision BS2). The type is deprecated (lines 200–203;
doc observation, not stated). Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ToolResultContent.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock)
    (tool_use_id_string : String)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = ok tool_use_id_string) :
    new coreconvertIntoT0StringInst tool_use_id content ⦃
      (result : model.content.ToolResultContent) =>
      result =
        { «meta» := none, tool_use_id := tool_use_id_string, content,
          structured_content := none, is_error := none } ⦄ :=
  rmcp.model.content.ToolResultContent.new_spec coreconvertIntoT0StringInst tool_use_id content
    tool_use_id_string h_tool_use_id_into

/--
info: 'Theorems.content.ToolResultContent.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ToolResultContent.new

/-- **B15 failure companion**: if the caller's conversion fails, `new` fails with the same error
(line 230, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ToolResultContent.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock) (e : Error)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = fail e) :
    new coreconvertIntoT0StringInst tool_use_id content = fail e :=
  rmcp.model.content.ToolResultContent.new_fail coreconvertIntoT0StringInst tool_use_id content e
    h_tool_use_id_into

/--
info: 'Theorems.content.ToolResultContent.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ToolResultContent.new_fail

end rmcp.model.content.ToolResultContent

namespace rmcp.model.content.ContentBlock

/-! ## B17–B27: `ContentBlock` (upstream lines 267–345)

The function `text` (`image`, `audio`, `resource`) is written `ContentBlock.text` (and so on)
below where a parameter of the same name shadows it inside the statement. -/

/-- **Spec theorem for `rmcp::model::content::ContentBlock::text`** (B17)

`ContentBlock::Text` of `TextContent::new(text)` (line 281): `text` is the result of the caller's
`into` conversion, `meta` and `annotations` are `None` (B01). Premise: caller code.
Placement: intermediate (called by B29), `Internal`. -/
theorem _root_.Theorems.content.ContentBlock.text
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    ContentBlock.text coreconvertIntoT0StringInst text ⦃ (result : model.content.ContentBlock) =>
      result = .Text { text := text_string, «meta» := none, annotations := none } ⦄ :=
  rmcp.model.content.ContentBlock.text_spec coreconvertIntoT0StringInst text text_string h_text_into

/--
info: 'Theorems.content.ContentBlock.text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.text

/-- **B17 failure companion**: if the caller's conversion fails, `text` fails with the same
error (line 281, through B01 line 40, the only fallible step). Placement: intermediate,
`Internal`. -/
theorem _root_.Theorems.content.ContentBlock.text_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (e : Error) (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    ContentBlock.text coreconvertIntoT0StringInst text = fail e :=
  rmcp.model.content.ContentBlock.text_fail coreconvertIntoT0StringInst text e h_text_into

/--
info: 'Theorems.content.ContentBlock.text_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.text_fail

/-- **Spec theorem for `rmcp::model::content::ContentBlock::as_text`** (B23)

`some t` exactly when `self` is `Text t` (line 313), `none` for the four other variants (line
314). The Rust result is a reference into `self` (not stated, see "Not covered"). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.as_text (self : model.content.ContentBlock) :
    self.as_text ⦃ (result : Option model.content.TextContent) =>
      result =
        match self with
        | .Text t => some t
        | _ => none ⦄ :=
  rmcp.model.content.ContentBlock.as_text_spec self

/--
info: 'Theorems.content.ContentBlock.as_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.as_text

/-- **B17 then B23**: `ContentBlock::text(text).as_text()` is `Some` of the `TextContent` with
the converted text and no `_meta` or annotations (lines 280–282, 311–316; B01). Premise: caller
code. Placement: mentions the intermediate B17, `Internal`. -/
theorem _root_.Theorems.content.ContentBlock.as_text_text
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    (do
      let b ← ContentBlock.text coreconvertIntoT0StringInst text
      b.as_text) ⦃ (result : Option model.content.TextContent) =>
      result = some { text := text_string, «meta» := none, annotations := none } ⦄ :=
  rmcp.model.content.ContentBlock.as_text_text coreconvertIntoT0StringInst text text_string
    h_text_into

/--
info: 'Theorems.content.ContentBlock.as_text_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.as_text_text

/-- **B18 then B23**: `ContentBlock::image(data, mime_type).as_text()` is `None` (lines 284–286,
311–316). Premise: caller code (both conversions succeed). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.as_text_image {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string mime_type_string : String)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = ok mime_type_string) :
    (do
      let b ← image coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type
      b.as_text) ⦃ (result : Option model.content.TextContent) =>
      result = none ⦄ :=
  rmcp.model.content.ContentBlock.as_text_image coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst data mime_type data_string mime_type_string h_data_into
    h_mime_type_into

/--
info: 'Theorems.content.ContentBlock.as_text_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.as_text_image

end rmcp.model.content.ContentBlock
