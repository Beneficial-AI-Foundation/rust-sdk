/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Model.Content

@[expose] public section

/-!
# Public API of `crates/rmcp/src/model/content.rs`: the content model (B01–B30)

The 37 top-level statements of the content model, signed off by the spec owner on 2026-11-30
(decision BS1) and proved in `formal/proofs/Proofs/Model/Content.lean`; the 12 statements about
the intermediate functions B01, B04, B07, B10 and B17 are restated in
`formal/proofs/Proofs/Internal/Model/Content.lean`. The theorem docstrings below are unchanged
signed-off text.

## Targets and placement

All 30 targets are `pub` functions of `content.rs`: the methods of `TextContent` (B01–B03,
upstream lines 37–55), `ImageContent` (B04–B06, lines 75–94), `AudioContent` (B07–B09, lines
114–133), `EmbeddedResource` (B10–B13, lines 151–176), `ToolUseContent` (B14, lines 215–224),
`ToolResultContent` (B15–B16, lines 226–246), `ContentBlock` (B17–B27, lines 267–345), and the
three `IntoContents` impls (B28–B30, lines 363–379).

Placement (lead decision, computed from the bodies in `Rmcp/Funs.lean`, namespace
`model.content`): B01 `TextContent::new` (called by B17), B04 `ImageContent::new` (by B18), B07
`AudioContent::new` (by B19), B10 `EmbeddedResource::new` (by B20, B21) and B17
`ContentBlock::text` (by B29) are **intermediate**: their statements, their failure companions
and the compositions that mention them are restated in
`formal/proofs/Proofs/Internal/Model/Content.lean` (as the `task.rs` precedent,
`Proofs/Internal/Model/Task.lean`). Every other target is **top-level**: its statements are
restated here, as `Theorems.content.<Type>.<function>`.
The three `IntoContents` impls (B28–B30) are restated under their full generated paths (lead
decision): `Theorems.content.ContentBlock.Insts.RmcpModelContentIntoContents.into_contents`,
`Theorems.content.alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents` and
`Theorems.content.Tuple.Insts.RmcpModelContentIntoContents.into_contents`. Here
`rmcp.alloc.string.String` and `rmcp.Tuple` are Aeneas's paths for impls on the foreign types
`String` and `()`, so B30's parameter is `Unit`. Column "Place": `Internal` or `Specs`. One row
per statement, or per group of failure companions; the theorem is `Theorems.content.<Statement>`
without `_spec` (for B28–B30, the names given above).

| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| B01 | `TextContent::new` | `TextContent.new_spec` | exactly the struct: `text` the `into` result, `meta`, `annotations` `None` | caller code | Internal |
| B01 | `TextContent::new` | `TextContent.new_fail` | a failing conversion is the outcome | caller code | Internal |
| B02 | `TextContent::with_meta` | `TextContent.with_meta_spec` | `meta := Some(m)`, others unchanged (R3) | none | Specs |
| B03 | `TextContent::with_annotations` | `TextContent.with_annotations_spec` | `annotations := Some(a)`, others unchanged (R3) | none | Specs |
| B04 | `ImageContent::new` | `ImageContent.new_spec` | exactly the struct: `data`, `mime_type` the two `into` results, `meta`, `annotations` `None` (R4) | caller code | Internal |
| B04 | `ImageContent::new` | `ImageContent.new_fail_data`, `ImageContent.new_fail_mime_type` | the first failing conversion, in Rust's order, is the outcome | caller code | Internal |
| B05 | `ImageContent::with_meta` | `ImageContent.with_meta_spec` | `meta := Some(m)`, others unchanged (R3) | none | Specs |
| B06 | `ImageContent::with_annotations` | `ImageContent.with_annotations_spec` | `annotations := Some(a)`, others unchanged (R3) | none | Specs |
| B07 | `AudioContent::new` | `AudioContent.new_spec` | as B04 (R4) | caller code | Internal |
| B07 | `AudioContent::new` | `AudioContent.new_fail_data`, `AudioContent.new_fail_mime_type` | as for B04 | caller code | Internal |
| B08 | `AudioContent::with_meta` | `AudioContent.with_meta_spec` | `meta := Some(m)`, others unchanged (R3) | none | Specs |
| B09 | `AudioContent::with_annotations` | `AudioContent.with_annotations_spec` | `annotations := Some(a)`, others unchanged (R3) | none | Specs |
| B10 | `EmbeddedResource::new` | `EmbeddedResource.new_spec` | exactly the struct: the resource unchanged, `meta`, `annotations` `None` | none | Internal |
| B11 | `EmbeddedResource::get_text` | `EmbeddedResource.get_text_spec` | the text of a text resource, `""` for a blob (R1) | none | Specs |
| B12 | `EmbeddedResource::with_meta` | `EmbeddedResource.with_meta_spec` | `meta := Some(m)`, others unchanged (R3) | none | Specs |
| B13 | `EmbeddedResource::with_annotations` | `EmbeddedResource.with_annotations_spec` | `annotations := Some(a)`, others unchanged (R3) | none | Specs |
| B14 | `ToolUseContent::new` | `ToolUseContent.new_spec` | exactly the struct: `id`, `name` the two `into` results, `input` unchanged, `meta` `None` (R5) | caller code | Specs |
| B14 | `ToolUseContent::new` | `ToolUseContent.new_fail_id`, `ToolUseContent.new_fail_name` | as for B04 | caller code | Specs |
| B15 | `ToolResultContent::new` | `ToolResultContent.new_spec` | exactly the struct: `tool_use_id` the `into` result, `content` unchanged, `meta`, `structured_content`, `is_error` `None` (R5) | caller code | Specs |
| B15 | `ToolResultContent::new` | `ToolResultContent.new_fail` | a failing conversion is the outcome | caller code | Specs |
| B16 | `ToolResultContent::error` | `ToolResultContent.error_spec` | as B15, but `is_error` `Some(true)` (R5) | caller code | Specs |
| B16 | `ToolResultContent::error` | `ToolResultContent.error_fail` | a failing conversion is the outcome | caller code | Specs |
| B17 | `ContentBlock::text` | `ContentBlock.text_spec` | `Text` of the B01 struct | caller code | Internal |
| B17 | `ContentBlock::text` | `ContentBlock.text_fail` | a failing conversion is the outcome | caller code | Internal |
| B18 | `ContentBlock::image` | `ContentBlock.image_spec` | `Image` of the B04 struct | caller code | Specs |
| B18 | `ContentBlock::image` | `ContentBlock.image_fail_data`, `ContentBlock.image_fail_mime_type` | as for B04 | caller code | Specs |
| B19 | `ContentBlock::audio` | `ContentBlock.audio_spec` | `Audio` of the B07 struct | caller code | Specs |
| B19 | `ContentBlock::audio` | `ContentBlock.audio_fail_data`, `ContentBlock.audio_fail_mime_type` | as for B04 | caller code | Specs |
| B20 | `ContentBlock::resource` | `ContentBlock.resource_spec` | `Resource` of the B10 struct | none | Specs |
| B21 | `ContentBlock::embedded_text` | `ContentBlock.embedded_text_spec` | `Resource` of a text resource: `uri`, `content` the two `into` results, `mime_type` `some "text/plain"`, both `meta`s and `annotations` `None` (R2) | caller code | Specs |
| B21 | `ContentBlock::embedded_text` | `ContentBlock.embedded_text_fail_uri`, `ContentBlock.embedded_text_fail_content` | as for B04 (the literal between them cannot fail) | caller code | Specs |
| B22 | `ContentBlock::resource_link` | `ContentBlock.resource_link_spec` | `ResourceLink` of the resource unchanged | none | Specs |
| B23 | `ContentBlock::as_text` | `ContentBlock.as_text_spec` | `some t` for `Text t`, `none` for the other four variants | none | Specs |
| B24 | `ContentBlock::as_image` | `ContentBlock.as_image_spec` | likewise for `Image` | none | Specs |
| B25 | `ContentBlock::as_resource` | `ContentBlock.as_resource_spec` | likewise for `Resource` | none | Specs |
| B26 | `ContentBlock::as_resource_link` | `ContentBlock.as_resource_link_spec` | likewise for `ResourceLink` | none | Specs |
| B27 | `ContentBlock::as_audio` | `ContentBlock.as_audio_spec` | likewise for `Audio` | none | Specs |
| B28 | `IntoContents for ContentBlock` | `rmcp.model.content.ContentBlock.Insts.RmcpModelContentIntoContents.into_contents_spec` | the list `[self]` | none | Specs |
| B29 | `IntoContents for String` | `rmcp.alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents_spec` | the list of the one `Text` block of `self` (R6) | none | Specs |
| B30 | `IntoContents for ()` | `rmcp.Tuple.Insts.RmcpModelContentIntoContents.into_contents_spec` | the empty list (R6) | none | Specs |
| B17+B23 | `text(t).as_text()` | `ContentBlock.as_text_text` | `some` of the B01 struct | caller code | Internal |
| B18+B23 | `image(d, m).as_text()` | `ContentBlock.as_text_image` | `none` | caller code | Specs |
| B21 = B20 ∘ U16 | `embedded_text(u, c)` vs `resource(ResourceContents::text(c, u))` | `ContentBlock.embedded_text_eq_resource_text` | the same `Result` for every instance and argument (R2) | none | Specs |

So 30 targets, the 16 failure companions (B04, B07, B14, B18, B19, B21 two each; B01, B15, B16,
B17 one each) and 3 compositions: 49 statements. Of these, 12 go to `Internal` (the 5 spec
theorems of B01, B04, B07, B10, B17, their 6 failure companions and `as_text_text`) and 37 to
`Specs` (this file).

## What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). No target returns a Rust `Result`. Every
postcondition determines the result: a whole-structure equality, an equality with one constructor
of `ContentBlock`, a `match` on the input whose every arm is one value (B11, B23–B27), or the list
of a vector (B28–B30; `alloc.vec.Vec.eq_iff`, Aeneas `Std/Alloc/Vec.lean` line 64). The only
failure of the models is a failing caller `Into` conversion (B01, B04, B07, B14–B19, B21),
excluded by the caller-code premise; the `_fail` companions state the `fail e` case, in Rust's
order of evaluation (a diverging conversion is not stated). The literal
`"text/plain".to_owned()` of B21 (line 300, after hunk C1 of patch 12) never fails under the
model (law `to_owned_toStr`, `formal/proofs/Proofs/External/ElicitationSchema.lean`), so it has
no companion. B29 converts its `String` with the identity `Into` of the Aeneas library
(`core.convert.IntoFrom (core.convert.FromSame String)`, `Aeneas/Std/Core/Convert.lean` lines
16–25, 31–37), which never fails, so it has no premise and no companion.

## Premises (caller must ensure)

* **caller code** (`h_…_into`): the caller's `Into<String>` conversion returns the value the
  hypothesis names, following lead decision QR4 for `task.rs` Q01/Q02 (`formal/docs/DECISIONS.md`,
  row QD1–QD3; as the `tool.rs` statements L03, L10–L12 and the `resource.rs` statements U01–U04,
  U09–U12, U16–U18). The `Into` instance is quantified over; no model of a `From` impl is used for
  it. Side effects of the conversion are not described.
* No other premise.

## External models used

`formal/trusted/Rmcp/FunsExternal.lean`:
* section "`content.rs` content blocks" (decisions BD1, BD2): `alloc.string.String.new` (the
  `String::new` of the blob branch of B11, line 163), `ok ""`;
* `alloc.string.String.Insts.CoreCloneClone.clone` (the `text.clone()` of B11, line 162), `ok`
  of the same string (existing model);
* `Str.Insts.AllocBorrowToOwnedString.to_owned` (the `"text/plain".to_owned()` of B21, line 300,
  after hunk C1 of patch 12; existing model of patch 03), with the law `to_owned_toStr`;
* section "`resource.rs` builders" (decision UD1):
  `alloc.string.String.Insts.CoreConvertFromShared0Str.from` (`From<&str> for String`), with its
  laws `from_toStr`, `into_toStr` and `from_eq_to_owned`
  (`formal/proofs/Proofs/External/Resource.lean`); only `embedded_text_eq_resource_text`
  reaches it, through U16 `ResourceContents::text` (`resource.rs` line 196).
From the Aeneas library (`nightly-2026.11.28-b434e6e`): `Std.Array.to_slice` and
`alloc.slice.Slice.into_vec` (the `vec![x]` of B28, B29), `alloc.vec.Vec.new` (the `vec![]` of
B30), `core.convert.IntoFrom` with `core.convert.FromSame` (the `Into<String>` of `String` in
B29). No statement reaches a native-code assumption (the `toStr` side condition of the literal of
B21 is discharged by the default kernel-checked argument of `toStr`, Aeneas
`backends/lean/Aeneas/Std/String.lean` line 31).

## Not covered

Allocation failure; the drop of a deeply nested replaced `_meta` (an `Option<MetaObject>` map of
`Value`s) in B02 (line 47), B05 (line 86), B08 (line 125) and B12 (line 168), which recurses and
may overflow the stack (stated exception of the BD2 model section, to be listed in
`formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models"; drop glue is not
modelled), so no theorem states it; the drop glue of the replaced `annotations` (B03, B06, B09,
B13) and, after a panic in the caller's `into`, the unwinding drop of the values already
converted and the arguments not yet converted, e.g. in B04, B07, B18, B19 the converted `data`
when `mime_type` panics, in B14 the `input` map, in B15 and B16 the blocks, in B21 the URI and
the MIME type, which are `String`s (BD2 model section; the Lean result is already `fail`);
caller `Into` side effects; that the accessors B23–B27 return a reference into `self` (Rust
`Option<&T>`; the model returns the value, so pointer identity is not stated); the derived
`Debug`, `Clone`, `PartialEq`, `Serialize`, `Deserialize` (and, with feature `schemars`,
`JsonSchema`) impls of the content types (lines 22, 58, 97, 136, 179, 196, 255, 351), in
particular the `#[serde(tag = "type", rename_all = "snake_case")]` encoding of `ContentBlock`
(line 256) and the `camelCase`/`_meta` renames; `ContentBlock::json` (lines 268–278, generic over
`Serialize`, not a target); `JsonContent` (line 352); `SamplingMessageContentBlock` (defined in
`model.rs`, not a target here).

## Bugs H32–H37 (decision BS2)

Stated exactly; signed off and proved 2026-11-30 (decision BS1). Classified on 2026-11-30
(decision BS2): R1–R6 are bugs H32–H37, of low severity (`formal/docs/FINDINGS.md`, "Bugs
found").

* **R1** (bug H32, low severity; `get_text` of a blob is `""`): `get_text` returns the text of a
  `TextResourceContents` (line 162) and `String::new()`, the empty string, for a
  `BlobResourceContents` (line 163). So a blob resource and a text resource with empty text give the
  same result, and the caller cannot tell them apart through `get_text`; `EmbeddedResource` has no
  blob getter. `get_text_spec` (B11).
* **R2** (bug H33, low severity; `embedded_text` presets a MIME type; argument order):
  `embedded_text` sets the resource's `mime_type` to `Some("text/plain")` (line 300) whatever the
  content is, as `ResourceContents::text` does (`resource.rs` line 196; compare H27). It takes the
  URI first and the content second (`embedded_text(uri, content)`, line 296), while
  `ResourceContents::text` takes them the other way round (`text(text, uri)`, `resource.rs` line
  193; compare H29); both convert the URI first. Both `_meta`s (the resource's, line 302, and the
  block's, through `EmbeddedResource::new`, line 155) and the annotations are `None`.
  `embedded_text_spec` (B21), `embedded_text_eq_resource_text`.
* **R3** (bug H34, low severity; `with_meta` and `with_annotations` replace, they do not merge): the
  setters set the field to `Some(arg)` (lines 47, 52, 86, 91, 125, 130, 168, 173), discarding a
  previous `_meta` map or annotations whole rather than merging keys or fields (compare H31).
  `with_meta_spec`, `with_annotations_spec` (B02, B03, B05, B06, B08, B09, B12, B13).
* **R4** (bug H35, low severity; no validation of the stored strings): every builder stores its
  arguments unchanged. The `data` of `ImageContent` and `AudioContent` is not checked to be Base64
  (field docs lines 63, 102, "The base64-encoded image data", "… audio data"), the `mime_type` not
  to be a MIME type, nor an image or audio type (field docs lines 65, 104, "(e.g. `image/png`)",
  "(e.g. `audio/wav`)"): `ImageContent::new` accepts `"audio/wav"`. The URI of `embedded_text` is
  not checked to be a URI, and the `id`, `name` of `ToolUseContent::new` and the `tool_use_id` of
  `ToolResultContent` are not checked. Empty strings are accepted (compare H30). Every `_spec`
  statement of B01, B04, B07, B14–B19, B21, for arbitrary arguments.
* **R5** (bug H36, low severity; the constructors of the deprecated `ToolUseContent` and
  `ToolResultContent`, lines 183–186, 200–203): `ToolUseContent::new` sets `_meta` to `None` (line
  221); `ToolResultContent::new` leaves `is_error` `None` (line 233), not `Some(false)`; `error`
  sets `Some(true)` (line 243); neither sets `structured_content` or `_meta` (lines 229, 232, 239,
  242), and this file has no builder for them; `error` accepts an empty `content`.
  `ToolUseContent.new_spec` (B14), `ToolResultContent.new_spec` (B15),
  `ToolResultContent.error_spec` (B16).
* **R6** (bug H37, low severity; `into_contents` of an empty string): the `String` impl always gives
  one `Text` block (line 371), also for `""` (one block with empty text), while `()` gives no block
  (line 377). `rmcp.alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents_spec`
  (B29), `rmcp.Tuple.Insts.RmcpModelContentIntoContents.into_contents_spec` (B30).

Accessors: each of the five variants of `ContentBlock` (lines 260–264) has exactly one accessor
(B23–B27, lines 311–344); none is missing.

Doc observation (no statement): the module doc (line 3) and the doc of `ContentBlock` (line 254)
list the union as `text | image | audio | resource_link | resource`, while the declaration (lines
260–264) orders the variants `Text`, `Image`, `Audio`, `Resource`, `ResourceLink`; only the serde
tag names, not the order, reach the wire. The targets themselves (lines 38–378) have no doc
comments.

Doc observation (no statement): `ToolUseContent` and `ToolResultContent` are deprecated by
SEP-2577 through the attribute `#[deprecated(since = "2.0.0", note = …)]` (lines 183–186,
200–203), with the warning suppressed for the whole module (`#![expect(deprecated)]`, line 11);
the `///` comments (lines 178, 195) and the module doc (lines 7–8) do not mention the
deprecation, which only the attribute's `note` and the non-doc comment of line 10 state.

## Rust tests

Upstream `mod tests` (lines 381–464) checks the serialization, which no statement covers; it runs
the builders only as setup: `test_image_content_serialization` (B04),
`test_audio_content_serialization` (B07), `test_audio_content_has_meta` (B07, B08),
`test_resource_link_serialization` and `test_resource_link_deserialization` (no target: the
variant is built literally or decoded), `test_content_block_text_with_annotations` (B01, B03; the
variant is built literally).

The BD tests of translation patch 02 (`formal/trusted/patches/02-phase2-tests.patch`, `mod
content_boundary_tests` appended to `content.rs`, not feature-gated; expected values from the
upstream source, not from the Lean models):
* `b12_string_models`: the external model `String::new` (B11, R1) and the claim of hunk C1
  (`"text/plain".to_owned()` is the 10-byte literal, as `to_string`);
* `b12_flat_builders`: B01–B09 (`&str` and `String` arguments, the whole expected value,
  arguments in order; no trimming; each setter on the all-`None` value and on a value with every
  field set, changing only its own field and replacing the old value whole: R3);
* `b12_embedded_resource`: B10–B13 (`get_text` on a multi-byte text, an empty text and a blob:
  R1);
* `b12_tool_use_and_result`: B14–B16 (R5; `error` also with no blocks);
* `b12_content_block_builders`: B17–B22 (B21 with `&str` and `String` arguments, the MIME type as
  bytes: R2); so `embedded_text_eq_resource_text` on one successful vector;
* `b12_content_block_accessors`: B23–B27 on one block of each variant (built literally, not by
  B17–B22), with pointer equality for `as_text` and `as_resource_link` (not stated, see "Not
  covered");
* `b12_into_contents`: B28 (each variant), B29 (`""`, ASCII and multi-byte: R6), B30.

No Rust test: the 16 `_fail` companions (a failing `Into` is caller code); the compositions
`as_text_text` and `as_text_image` (the accessor test builds its blocks literally).

## Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.content.<Type>.<function>`
(compositions and companions keep the name of their statement; B28–B30 under their full generated
paths, see "Targets and placement"), proved by its spec theorem in
`formal/proofs/Proofs/Model/Content.lean` (function spec theorems
`rmcp.model.content.<Type>.<function>_spec`, companions and compositions
`rmcp.model.content.<Type>.<statement>`), and followed by the assumptions its proof depends on,
checked by `#print axioms` under `#guard_msgs`. The restated text is that of the signed-off
statements; the restatements stay in the namespace of the function (`theorem
_root_.Theorems.…`), so that the statement text is unchanged.

*Sign-off.* The 49 statements (37 here, 12 in `formal/proofs/Proofs/Internal/Model/Content.lean`):
signed off by the spec owner (Hoang Le Truong) on 2026-11-30 (decision BS1) and proved; drafted
by AI (Claude Code `mcp-spec`, `claude-opus-5-5`). R1–R6 are bugs H32–H37 (decision
BS2).

*Definitions:* none beyond plain Lean. *External models used*: see "External models used" above
(decisions BD1, BD2; exact models, no opaque constant). No statement reaches a native-code
assumption.

*Linkage and line citations.* "line" is `crates/rmcp/src/model/content.rs` at upstream `7caec76`
(blob `11b2f0e`). Translation patch 12 changes only line 300 in place (hunk C1, `.to_string()` to
`.to_owned()`) and patch 02 only appends `mod content_boundary_tests` after line 464, so no
generated `Source:` line moves: they equal the upstream lines for all targets. B21 is translated
through patch 12 (linkage `patch-12`, decision BD1); the other 29 targets from the unmodified
source (`ORIGINAL`), certified by the linkage check.

*Translated configuration* (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan
Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan Section 1). Aeneas
`nightly-2026.11.28-b434e6e`. The translation (`8490007`) is of upstream origin/main `7caec76`
with translation patches 01–12 applied in order (`scripts/apply-patches.sh`).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statement; theorem named in full

namespace rmcp.model.content.TextContent

/-! ## B01–B03: `TextContent` (upstream lines 37–55) -/

/-- **Spec theorem for `rmcp::model::content::TextContent::with_meta`** (B02)

`self` with `meta := Some(meta)`, every other field unchanged (lines 46–49); a previous `_meta`
is replaced, not merged (R3, bug, decision BS2). The drop of the replaced
`MetaObject` is not modelled (stated exception, decision BD2). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.TextContent.with_meta
    (self : model.content.TextContent) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.content.TextContent) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.content.TextContent.with_meta_spec self «meta»

/--
info: 'Theorems.content.TextContent.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.TextContent.with_meta

/-- **Spec theorem for `rmcp::model::content::TextContent::with_annotations`** (B03)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 51–54);
previous annotations are replaced whole (R3, bug, decision BS2). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.TextContent.with_annotations (self : model.content.TextContent)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.content.TextContent) =>
      result = { self with annotations := some annotations } ⦄ :=
  rmcp.model.content.TextContent.with_annotations_spec self annotations

/--
info: 'Theorems.content.TextContent.with_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.TextContent.with_annotations

end rmcp.model.content.TextContent

namespace rmcp.model.content.ImageContent

/-! ## B04–B06: `ImageContent` (upstream lines 75–94) -/

/-- **Spec theorem for `rmcp::model::content::ImageContent::with_meta`** (B05)

`self` with `meta := Some(meta)`, every other field unchanged (lines 85–88); a previous `_meta`
is replaced, not merged (R3, bug, decision BS2). The drop of the replaced
`MetaObject` is not modelled (stated exception, decision BD2). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ImageContent.with_meta
    (self : model.content.ImageContent) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.content.ImageContent) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.content.ImageContent.with_meta_spec self «meta»

/--
info: 'Theorems.content.ImageContent.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ImageContent.with_meta

/-- **Spec theorem for `rmcp::model::content::ImageContent::with_annotations`** (B06)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 90–93);
previous annotations are replaced whole (R3, bug, decision BS2). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ImageContent.with_annotations (self : model.content.ImageContent)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.content.ImageContent) =>
      result = { self with annotations := some annotations } ⦄ :=
  rmcp.model.content.ImageContent.with_annotations_spec self annotations

/--
info: 'Theorems.content.ImageContent.with_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ImageContent.with_annotations

end rmcp.model.content.ImageContent

namespace rmcp.model.content.AudioContent

/-! ## B07–B09: `AudioContent` (upstream lines 114–133) -/

/-- **Spec theorem for `rmcp::model::content::AudioContent::with_meta`** (B08)

`self` with `meta := Some(meta)`, every other field unchanged (lines 124–127); a previous `_meta`
is replaced, not merged (R3, bug, decision BS2). The drop of the replaced
`MetaObject` is not modelled (stated exception, decision BD2). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.AudioContent.with_meta
    (self : model.content.AudioContent) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.content.AudioContent) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.content.AudioContent.with_meta_spec self «meta»

/--
info: 'Theorems.content.AudioContent.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.AudioContent.with_meta

/-- **Spec theorem for `rmcp::model::content::AudioContent::with_annotations`** (B09)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 129–132);
previous annotations are replaced whole (R3, bug, decision BS2). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.AudioContent.with_annotations (self : model.content.AudioContent)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.content.AudioContent) =>
      result = { self with annotations := some annotations } ⦄ :=
  rmcp.model.content.AudioContent.with_annotations_spec self annotations

/--
info: 'Theorems.content.AudioContent.with_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.AudioContent.with_annotations

end rmcp.model.content.AudioContent

namespace rmcp.model.content.EmbeddedResource

/-! ## B10–B13: `EmbeddedResource` (upstream lines 151–176) -/

/-- **Spec theorem for `rmcp::model::content::EmbeddedResource::get_text`** (B11)

The `text` of a `TextResourceContents` (line 162, a clone: model `String` `Clone`), and the empty
string for a `BlobResourceContents` (line 163, `String::new()`: model of decision BD2). A blob and
an empty text give the same result (R1, bug, decision BS2). `self` is only
borrowed. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.EmbeddedResource.get_text (self : model.content.EmbeddedResource) :
    self.get_text ⦃ (result : String) =>
      result =
        match self.resource with
        | .TextResourceContents _ _ text _ => text
        | .BlobResourceContents _ _ _ _ => "" ⦄ :=
  rmcp.model.content.EmbeddedResource.get_text_spec self

/--
info: 'Theorems.content.EmbeddedResource.get_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.EmbeddedResource.get_text

/-- **Spec theorem for `rmcp::model::content::EmbeddedResource::with_meta`** (B12)

`self` with `meta := Some(meta)`, every other field unchanged (lines 167–170), in particular the
`_meta` of the resource inside; a previous block `_meta` is replaced, not merged (R3, bug, decision
BS2). The drop of the replaced `MetaObject` is not modelled (stated exception, decision BD2). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.EmbeddedResource.with_meta (self : model.content.EmbeddedResource)
    («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.content.EmbeddedResource) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.content.EmbeddedResource.with_meta_spec self «meta»

/--
info: 'Theorems.content.EmbeddedResource.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.EmbeddedResource.with_meta

/-- **Spec theorem for `rmcp::model::content::EmbeddedResource::with_annotations`** (B13)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 172–175);
previous annotations are replaced whole (R3, bug, decision BS2). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.EmbeddedResource.with_annotations
    (self : model.content.EmbeddedResource)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.content.EmbeddedResource) =>
      result = { self with annotations := some annotations } ⦄ :=
  rmcp.model.content.EmbeddedResource.with_annotations_spec self annotations

/--
info: 'Theorems.content.EmbeddedResource.with_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.EmbeddedResource.with_annotations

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

/-! ## B15–B16: `ToolResultContent` (upstream lines 226–246; deprecated, doc observation) -/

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

/-- **Spec theorem for `rmcp::model::content::ToolResultContent::error`** (B16)

Exactly the struct of lines 238–244: as B15, but `is_error` is `Some(true)` (line 243); `meta`
and `structured_content` are `None` (lines 239, 242); `content` is the argument unchanged, also
when empty (line 241); R5, bug, decision BS2. The type is deprecated (lines
200–203; doc observation, not stated). Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ToolResultContent.error
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock)
    (tool_use_id_string : String)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = ok tool_use_id_string) :
    error coreconvertIntoT0StringInst tool_use_id content ⦃
      (result : model.content.ToolResultContent) =>
      result =
        { «meta» := none, tool_use_id := tool_use_id_string, content,
          structured_content := none, is_error := some true } ⦄ :=
  rmcp.model.content.ToolResultContent.error_spec coreconvertIntoT0StringInst tool_use_id content
    tool_use_id_string h_tool_use_id_into

/--
info: 'Theorems.content.ToolResultContent.error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ToolResultContent.error

/-- **B16 failure companion**: if the caller's conversion fails, `error` fails with the same
error (line 240, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ToolResultContent.error_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock) (e : Error)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = fail e) :
    error coreconvertIntoT0StringInst tool_use_id content = fail e :=
  rmcp.model.content.ToolResultContent.error_fail coreconvertIntoT0StringInst tool_use_id content e
    h_tool_use_id_into

/--
info: 'Theorems.content.ToolResultContent.error_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ToolResultContent.error_fail

end rmcp.model.content.ToolResultContent

namespace rmcp.model.content.ContentBlock

/-! ## B17–B27: `ContentBlock` (upstream lines 267–345)

The function `text` (`image`, `audio`, `resource`) is written `ContentBlock.text` (and so on)
below where a parameter of the same name shadows it inside the statement. -/

/-- **Spec theorem for `rmcp::model::content::ContentBlock::image`** (B18)

`ContentBlock::Image` of `ImageContent::new(data, mime_type)` (line 285): `data` and `mime_type`
are the results of the caller's two `into` conversions (in this order, B04 lines 78, 79), `meta`
and `annotations` are `None`. Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.image
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string mime_type_string : String)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = ok mime_type_string) :
    image coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type ⦃
      (result : model.content.ContentBlock) =>
      result =
        .Image
          { data := data_string, mime_type := mime_type_string, «meta» := none,
            annotations := none } ⦄ :=
  rmcp.model.content.ContentBlock.image_spec coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    data mime_type data_string mime_type_string h_data_into h_mime_type_into

/--
info: 'Theorems.content.ContentBlock.image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.image

/-- **B18 failure companion (`data`)**: if the conversion of `data` fails, `image` fails with
the same error (B04 line 78 is evaluated first; `mime_type` is not converted). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.image_fail_data {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (e : Error) (h_data_into : coreconvertIntoT0StringInst.into data = fail e) :
    image coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e :=
  rmcp.model.content.ContentBlock.image_fail_data coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst data mime_type e h_data_into

/--
info: 'Theorems.content.ContentBlock.image_fail_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.image_fail_data

/-- **B18 failure companion (`mime_type`)**: if `data` converts and the conversion of
`mime_type` fails, `image` fails with that error (B04 line 79 after line 78). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.image_fail_mime_type {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string : String) (e : Error)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = fail e) :
    image coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e :=
  rmcp.model.content.ContentBlock.image_fail_mime_type coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst data mime_type data_string e h_data_into h_mime_type_into

/--
info: 'Theorems.content.ContentBlock.image_fail_mime_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.image_fail_mime_type

/-- **Spec theorem for `rmcp::model::content::ContentBlock::audio`** (B19)

`ContentBlock::Audio` of `AudioContent::new(data, mime_type)` (line 289): `data` and `mime_type`
are the results of the caller's two `into` conversions (in this order, B07 lines 117, 118),
`meta` and `annotations` are `None`. Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.audio
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string mime_type_string : String)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = ok mime_type_string) :
    audio coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type ⦃
      (result : model.content.ContentBlock) =>
      result =
        .Audio
          { data := data_string, mime_type := mime_type_string, «meta» := none,
            annotations := none } ⦄ :=
  rmcp.model.content.ContentBlock.audio_spec coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    data mime_type data_string mime_type_string h_data_into h_mime_type_into

/--
info: 'Theorems.content.ContentBlock.audio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.audio

/-- **B19 failure companion (`data`)**: if the conversion of `data` fails, `audio` fails with
the same error (B07 line 117 is evaluated first; `mime_type` is not converted). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.audio_fail_data {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (e : Error) (h_data_into : coreconvertIntoT0StringInst.into data = fail e) :
    audio coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e :=
  rmcp.model.content.ContentBlock.audio_fail_data coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst data mime_type e h_data_into

/--
info: 'Theorems.content.ContentBlock.audio_fail_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.audio_fail_data

/-- **B19 failure companion (`mime_type`)**: if `data` converts and the conversion of
`mime_type` fails, `audio` fails with that error (B07 line 118 after line 117). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.audio_fail_mime_type {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (data : T0) (mime_type : T1)
    (data_string : String) (e : Error)
    (h_data_into : coreconvertIntoT0StringInst.into data = ok data_string)
    (h_mime_type_into : coreconvertIntoT1StringInst.into mime_type = fail e) :
    audio coreconvertIntoT0StringInst coreconvertIntoT1StringInst data mime_type = fail e :=
  rmcp.model.content.ContentBlock.audio_fail_mime_type coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst data mime_type data_string e h_data_into h_mime_type_into

/--
info: 'Theorems.content.ContentBlock.audio_fail_mime_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.audio_fail_mime_type

/-- **Spec theorem for `rmcp::model::content::ContentBlock::resource`** (B20)

`ContentBlock::Resource` of `EmbeddedResource::new(resource)` (line 293): the resource unchanged,
block `meta` and `annotations` `None` (B10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.resource (resource : model.resource.ResourceContents) :
    ContentBlock.resource resource ⦃ (result : model.content.ContentBlock) =>
      result = .Resource { resource, «meta» := none, annotations := none } ⦄ :=
  rmcp.model.content.ContentBlock.resource_spec resource

/--
info: 'Theorems.content.ContentBlock.resource' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.resource

/-- **Spec theorem for `rmcp::model::content::ContentBlock::embedded_text`** (B21)

`ContentBlock::Resource` of `EmbeddedResource::new` (line 297) of the `TextResourceContents` of
lines 298–303: `uri` and `text` are the results of the caller's two `into` conversions, `mime_type`
is `Some("text/plain".to_owned())`, i.e. `some "text/plain"` (line 300 after hunk C1 of patch 12;
law `to_owned_toStr`), the resource's `meta` is `None` (line 302), and the block's `meta` and
`annotations` are `None` (B10, lines 155, 156). The conversions run in the order `uri` (line 299),
the literal (line 300), `content` (line 301). The preset MIME type does not depend on the content,
and the URI comes first, unlike `ResourceContents::text` (R2, bug, decision BS2). Premise: caller
code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.embedded_text {T0 T1 : Type}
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
            «meta» := none, annotations := none } ⦄ :=
  rmcp.model.content.ContentBlock.embedded_text_spec coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst uri content uri_string content_string h_uri_into h_content_into

/--
info: 'Theorems.content.ContentBlock.embedded_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.embedded_text

/-- **B21 failure companion (`uri`)**: if the conversion of `uri` fails, `embedded_text` fails
with the same error (line 299 is evaluated first; neither the literal nor `content` is
converted). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.embedded_text_fail_uri {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) (content : T1)
    (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    embedded_text coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri content =
      fail e :=
  rmcp.model.content.ContentBlock.embedded_text_fail_uri coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst uri content e h_uri_into

/--
info: 'Theorems.content.ContentBlock.embedded_text_fail_uri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.embedded_text_fail_uri

/-- **B21 failure companion (`content`)**: if `uri` converts and the conversion of `content`
fails, `embedded_text` fails with that error (line 301, after line 299 and the literal of line
300, which cannot fail under the model: law `to_owned_toStr`). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.embedded_text_fail_content {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) (content : T1)
    (uri_string : String) (e : Error)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string)
    (h_content_into : coreconvertIntoT1StringInst.into content = fail e) :
    embedded_text coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri content =
      fail e :=
  rmcp.model.content.ContentBlock.embedded_text_fail_content coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst uri content uri_string e h_uri_into h_content_into

/--
info: 'Theorems.content.ContentBlock.embedded_text_fail_content' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.embedded_text_fail_content

/-- **Spec theorem for `rmcp::model::content::ContentBlock::resource_link`** (B22)

`ContentBlock::ResourceLink` of the resource unchanged (line 308). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.resource_link (resource : model.resource.Resource) :
    resource_link resource ⦃ (result : model.content.ContentBlock) =>
      result = .ResourceLink resource ⦄ :=
  rmcp.model.content.ContentBlock.resource_link_spec resource

/--
info: 'Theorems.content.ContentBlock.resource_link' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.resource_link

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

/-- **Spec theorem for `rmcp::model::content::ContentBlock::as_image`** (B24)

`some i` exactly when `self` is `Image i` (line 320), `none` for the four other variants (line
321). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.as_image (self : model.content.ContentBlock) :
    self.as_image ⦃ (result : Option model.content.ImageContent) =>
      result =
        match self with
        | .Image i => some i
        | _ => none ⦄ :=
  rmcp.model.content.ContentBlock.as_image_spec self

/--
info: 'Theorems.content.ContentBlock.as_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.as_image

/-- **Spec theorem for `rmcp::model::content::ContentBlock::as_resource`** (B25)

`some r` exactly when `self` is `Resource r` (line 327), `none` for the four other variants (line
328). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.as_resource (self : model.content.ContentBlock) :
    self.as_resource ⦃ (result : Option model.content.EmbeddedResource) =>
      result =
        match self with
        | .Resource r => some r
        | _ => none ⦄ :=
  rmcp.model.content.ContentBlock.as_resource_spec self

/--
info: 'Theorems.content.ContentBlock.as_resource' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.as_resource

/-- **Spec theorem for `rmcp::model::content::ContentBlock::as_resource_link`** (B26)

`some l` exactly when `self` is `ResourceLink l` (line 334), `none` for the four other variants
(line 335). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.as_resource_link (self : model.content.ContentBlock) :
    self.as_resource_link ⦃ (result : Option model.resource.Resource) =>
      result =
        match self with
        | .ResourceLink l => some l
        | _ => none ⦄ :=
  rmcp.model.content.ContentBlock.as_resource_link_spec self

/--
info: 'Theorems.content.ContentBlock.as_resource_link' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.as_resource_link

/-- **Spec theorem for `rmcp::model::content::ContentBlock::as_audio`** (B27)

`some a` exactly when `self` is `Audio a` (line 341), `none` for the four other variants (line
342). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.as_audio (self : model.content.ContentBlock) :
    self.as_audio ⦃ (result : Option model.content.AudioContent) =>
      result =
        match self with
        | .Audio a => some a
        | _ => none ⦄ :=
  rmcp.model.content.ContentBlock.as_audio_spec self

/--
info: 'Theorems.content.ContentBlock.as_audio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.as_audio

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

/-- **B21 = B20 after U16**: `ContentBlock::embedded_text(uri, content)` and
`ContentBlock::resource(ResourceContents::text(content, uri))` (`resource.rs` lines 193–200) are
the same `Result`, for every `Into` instance and argument, failures included: both convert `uri`,
then the literal `"text/plain"` (line 300 here, `to_owned` after hunk C1; `resource.rs` line 196,
`into` through `From<&str> for String`, the same model: `from_eq_to_owned`), then the content,
and wrap the same `TextResourceContents` in `EmbeddedResource::new`. The two take URI and content
in opposite argument order (R2, bug, decision BS2). With the U16 statement
(`Theorems.resource.ResourceContents.text`) this gives `embedded_text_spec` again. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.embedded_text_eq_resource_text {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) (content : T1) :
    embedded_text coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri content =
      (do
        let c ← model.resource.ResourceContents.text coreconvertIntoT1StringInst
          coreconvertIntoT0StringInst content uri
        ContentBlock.resource c) :=
  rmcp.model.content.ContentBlock.embedded_text_eq_resource_text coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst uri content

/--
info: 'Theorems.content.ContentBlock.embedded_text_eq_resource_text' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.embedded_text_eq_resource_text

end rmcp.model.content.ContentBlock

namespace rmcp.model.content.ContentBlock.Insts.RmcpModelContentIntoContents

/-! ## B28–B30: the `IntoContents` impls (upstream lines 363–379) -/

/-- **Spec theorem for `<ContentBlock as IntoContents>::into_contents`** (B28)

The vector `vec![self]` (line 365): its list is `[self]`. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.ContentBlock.Insts.RmcpModelContentIntoContents.into_contents
    (self : model.content.ContentBlock) :
    into_contents self ⦃ (result : alloc.vec.Vec model.content.ContentBlock) =>
      result.val = [self] ⦄ :=
  rmcp.model.content.ContentBlock.Insts.RmcpModelContentIntoContents.into_contents_spec self

/--
info: 'Theorems.content.ContentBlock.Insts.RmcpModelContentIntoContents.into_contents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.ContentBlock.Insts.RmcpModelContentIntoContents.into_contents

end rmcp.model.content.ContentBlock.Insts.RmcpModelContentIntoContents

namespace rmcp.alloc.string.String.Insts.RmcpModelContentIntoContents

/-- **Spec theorem for `<String as IntoContents>::into_contents`** (B29)

The vector `vec![ContentBlock::text(self)]` (line 371): its list is the one `Text` block whose text
is `self`, with `meta` and `annotations` `None` (B17, B01; the `Into<String>` of `String` is the
identity). Also for `self = ""`: one block with empty text, not the empty vector (R6, bug, decision
BS2). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents
    (self : String) :
    into_contents self ⦃ (result : alloc.vec.Vec model.content.ContentBlock) =>
      result.val = [.Text { text := self, «meta» := none, annotations := none }] ⦄ :=
  rmcp.alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents_spec self

/--
info: 'Theorems.content.alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents

end rmcp.alloc.string.String.Insts.RmcpModelContentIntoContents

namespace rmcp.Tuple.Insts.RmcpModelContentIntoContents

/-- **Spec theorem for `<() as IntoContents>::into_contents`** (B30)

The vector `vec![]` (line 377): its list is empty (R6, bug, decision BS2). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.content.Tuple.Insts.RmcpModelContentIntoContents.into_contents
    (self : Unit) :
    into_contents self ⦃ (result : alloc.vec.Vec model.content.ContentBlock) =>
      result.val = [] ⦄ :=
  rmcp.Tuple.Insts.RmcpModelContentIntoContents.into_contents_spec self

/--
info: 'Theorems.content.Tuple.Insts.RmcpModelContentIntoContents.into_contents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.content.Tuple.Insts.RmcpModelContentIntoContents.into_contents

end rmcp.Tuple.Insts.RmcpModelContentIntoContents
