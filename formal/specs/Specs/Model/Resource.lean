/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Model.Resource

@[expose] public section

/-!
# Public API of `crates/rmcp/src/model/resource.rs`: the resource model (U01–U19)

All 19 targets are `pub` methods of `Resource` (U01–U08, upstream lines 40–89),
`ResourceTemplate` (U09–U15, lines 121–164) and `ResourceContents` (U16–U19, lines 192–226) and
**top-level**: no target calls another (computed from the bodies in `Rmcp/Funs.lean`, namespace
`model.resource`; they call only the caller's `Into<String>` instances and, in U16, the blanket
`Into` of `From<&str> for String`). So every statement is here, including the failure
companions and the compositions; none is in `formal/proofs/Proofs/Internal/`. The theorem
docstrings below are unchanged signed-off text.

One row per statement, or per group of failure companions; the theorem is
`Theorems.resource.<Statement>` without `_spec`.

| ID | Function | Statement | Guarantee | Premises |
|---|---|---|---|---|
| U01 | `Resource::new` | `Resource.new_spec` | exactly the struct: `uri`, `name` the two `into` results, every other field `None` | caller code |
| U01 | `Resource::new` | `Resource.new_fail_uri`, `Resource.new_fail_name` | the first failing conversion, in Rust's order, is the outcome | caller code |
| U02 | `Resource::with_title` | `Resource.with_title_spec` | `title := Some(into)`, others unchanged | caller code |
| U02 | `Resource::with_title` | `Resource.with_title_fail` | a failing conversion is the outcome | caller code |
| U03 | `Resource::with_description` | `Resource.with_description_spec` | `description := Some(into)`, others unchanged | caller code |
| U03 | `Resource::with_description` | `Resource.with_description_fail` | a failing conversion is the outcome | caller code |
| U04 | `Resource::with_mime_type` | `Resource.with_mime_type_spec` | `mime_type := Some(into)`, others unchanged | caller code |
| U04 | `Resource::with_mime_type` | `Resource.with_mime_type_fail` | a failing conversion is the outcome | caller code |
| U05 | `Resource::with_size` | `Resource.with_size_spec` | `size := Some(n)`, others unchanged (R2) | none |
| U06 | `Resource::with_icons` | `Resource.with_icons_spec` | `icons := Some(v)`, others unchanged | none |
| U07 | `Resource::with_meta` | `Resource.with_meta_spec` | `meta := Some(m)`, others unchanged (R5) | none |
| U08 | `Resource::with_annotations` | `Resource.with_annotations_spec` | `annotations := Some(a)`, others unchanged | none |
| U09 | `ResourceTemplate::new` | `ResourceTemplate.new_spec` | exactly the struct: `uri_template`, `name` the two `into` results, every other field `None` | caller code |
| U09 | `ResourceTemplate::new` | `ResourceTemplate.new_fail_uri_template`, `ResourceTemplate.new_fail_name` | as for U01 | caller code |
| U10 | `ResourceTemplate::with_title` | `ResourceTemplate.with_title_spec` | `title := Some(into)`, others unchanged | caller code |
| U10 | `ResourceTemplate::with_title` | `ResourceTemplate.with_title_fail` | a failing conversion is the outcome | caller code |
| U11 | `ResourceTemplate::with_description` | `ResourceTemplate.with_description_spec` | `description := Some(into)`, others unchanged | caller code |
| U11 | `ResourceTemplate::with_description` | `ResourceTemplate.with_description_fail` | a failing conversion is the outcome | caller code |
| U12 | `ResourceTemplate::with_mime_type` | `ResourceTemplate.with_mime_type_spec` | `mime_type := Some(into)`, others unchanged | caller code |
| U12 | `ResourceTemplate::with_mime_type` | `ResourceTemplate.with_mime_type_fail` | a failing conversion is the outcome | caller code |
| U13 | `ResourceTemplate::with_icons` | `ResourceTemplate.with_icons_spec` | `icons := Some(v)`, others unchanged | none |
| U14 | `ResourceTemplate::with_meta` | `ResourceTemplate.with_meta_spec` | `meta := Some(m)`, others unchanged (R5) | none |
| U15 | `ResourceTemplate::with_annotations` | `ResourceTemplate.with_annotations_spec` | `annotations := Some(a)`, others unchanged | none |
| U16 | `ResourceContents::text` | `ResourceContents.text_spec` | `TextResourceContents` of the `uri` and `text` conversions, `mime_type` `some "text/plain"`, `meta` `None` (R1, R3) | caller code |
| U16 | `ResourceContents::text` | `ResourceContents.text_fail_uri`, `ResourceContents.text_fail_text` | as for U01 (the literal conversion between them cannot fail) | caller code |
| U17 | `ResourceContents::blob` | `ResourceContents.blob_spec` | `BlobResourceContents` of the `uri` and `blob` conversions, `mime_type` and `meta` `None` (R1, R3) | caller code |
| U17 | `ResourceContents::blob` | `ResourceContents.blob_fail_uri`, `ResourceContents.blob_fail_blob` | as for U01 | caller code |
| U18 | `ResourceContents::with_mime_type` | `ResourceContents.with_mime_type_spec` | the same variant, only `mime_type := Some(into)` | caller code |
| U18 | `ResourceContents::with_mime_type` | `ResourceContents.with_mime_type_fail` | a failing conversion is the outcome, for both variants | caller code |
| U19 | `ResourceContents::with_meta` | `ResourceContents.with_meta_spec` | the same variant, only `meta := Some(m)` (R5) | none |
| U16+U18 | `text(t, u).with_mime_type(m)` | `ResourceContents.with_mime_type_text` | `TextResourceContents` with `mime_type` `Some(m)`, `meta` `None` | caller code |
| U17+U18 | `blob(b, u).with_mime_type(m)` | `ResourceContents.with_mime_type_blob` | `BlobResourceContents` with `mime_type` `Some(m)`, `meta` `None` | caller code |

So 19 targets, the 15 failure companions (U01, U09, U16, U17 two each; U02–U04, U10–U12, U18 one
each) and 2 compositions: 36 statements.

## What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). No target returns a Rust `Result`. Every
postcondition determines the result (a whole-structure equality, or an equality with one
constructor of `ResourceContents`). The only failure of the models is a failing caller `Into`
conversion (every target with an `impl Into<String>` parameter), excluded by the caller-code
premise; the `_fail` companions state the `fail e` case, in Rust's order of evaluation (a
diverging conversion is not stated). The literal conversion `"text/plain".into()` of U16 never
fails under the model (law `Proofs.External.Resource.into_toStr`), so it has no companion.

## Premises (caller must ensure)

* **caller code** (`h_…_into`): the caller's `Into<String>` conversion returns the value the
  hypothesis names, following lead decision QR4 for `task.rs` Q01/Q02 (`formal/docs/DECISIONS.md`,
  row QD1–QD3; as the `tool.rs` statements L03, L10–L12). The `Into` instance is quantified over;
  no model of a `From` impl is used for it. Side effects of the conversion are not described.
* No other premise.

## External models used

`formal/trusted/Rmcp/FunsExternal.lean`, section "`resource.rs` builders" (decision UD1):
`alloc.string.String.Insts.CoreConvertFromShared0Str.from` (`From<&str> for String`, the
`str::to_owned` model), reached in U16 through the Aeneas library's blanket instance
`core.convert.IntoFrom`; its law `into_toStr` (`formal/proofs/Proofs/External/Resource.lean`)
gives `ok "text/plain"` for the literal. No other external model. No statement reaches a
native-code assumption (the `toStr` side condition of the literal is discharged by the default
kernel-checked argument of `toStr` (Aeneas `nightly-2026.12.24-e70d34e`,
`backends/lean/Aeneas/Std/String.lean` line 31)).

## Not covered

Allocation failure; the drop of a deeply nested replaced `_meta` (an `Option<MetaObject>` map of
`Value`s) in U07 (line 81), U14 (line 156) and U19 (lines 221–222), which recurses and may
overflow the stack (stated exception of the UD1 model section; drop glue is not modelled); the
drop glue of the other replaced fields (`title`, `description`, `mime_type`, `size`, `icons`,
`annotations`) and, after a panic in the caller's `into`, the unwinding drop of `self` (the Lean
result is already `fail`); caller `Into` side effects; the derived `Debug`, `Serialize`,
`Deserialize`, `Clone`, `PartialEq` (and, with feature `schemars`, `JsonSchema`) impls of the three
types (lines 8, 92, 167), in particular the `#[serde(untagged)]` deserialization of
`ResourceContents` (line 168) and the `camelCase`/`_meta` renames; `Resource::is_directory`
(defined in `skill.rs`, not a target here).

## Bugs H27–H31 (decision US2)

Stated exactly; signed off and proved 2026-11-30 (decision US1). Classified on 2026-11-30
(decision US2): R1–R5 are bugs H27–H31, of low severity (`formal/docs/FINDINGS.md`, "Bugs
found").

* **R1** (bug H27, low severity; `text` presets a MIME type, `blob` does not): `text` sets
  `mime_type` to `Some("text/plain")` (line 196) whatever the text is, while `blob` sets it to
  `None` (line 205). `text_spec` (U16), `blob_spec` (U17). A later `with_mime_type` replaces the
  preset: `with_mime_type_text`.
* **R2** (bug H28, low severity; `size` only on `Resource`): `Resource` has the field `size:
  Option<u64>` (line 28) and the builder `with_size` (lines 70–73); `ResourceTemplate` has no size
  field (lines 96–119) and so no `with_size`. `with_size_spec` (U05), `ResourceTemplate.new_spec`
  (U09).
* **R3** (bug H29, low severity; argument order of `text` and `blob`): `text(text, uri)` (line 193)
  and `blob(blob, uri)` (line 202) take the content first and the URI second, unlike
  `Resource::new(uri, name)` (line 41) and `ResourceTemplate::new(uri_template, name)` (line 122),
  and unlike the field order of the variants (lines 174–179, 183–188); the URI is converted first
  (lines 195, 204), before the content (lines 197, 206). `text_spec`, `text_fail_uri`,
  `text_fail_text`, `blob_spec`, `blob_fail_uri`, `blob_fail_blob`.
* **R4** (bug H30, low severity; no validation of the stored strings and size): every builder stores
  its argument unchanged. The URI is not checked to be a URI (field doc line 13, "The URI of this
  resource"), the URI template not to be an RFC 6570 template (field doc line 97), the MIME type not
  to be a MIME type (field docs lines 23, 107; the variant fields, lines 176, 185, have no doc), the
  size not against any content (field doc line 26, "size of the raw resource content in bytes
  (before base64/tokenization)"), and the `blob` string is not checked to be Base64 (the field, line
  186, has no doc). Empty strings are accepted. Every `_spec` statement above, for arbitrary
  arguments.
* **R5** (bug H31, low severity; `with_meta` replaces, it does not merge): `with_meta` sets `meta`
  to `Some(meta)` (lines 81, 156, 221–222), discarding any previous `_meta` map entirely rather than
  merging the keys; likewise `with_icons` replaces the previous icon list (lines 76, 151).
  `with_meta_spec` (U07, U14, U19), `with_icons_spec` (U06, U13).

Doc observation (no statement): no doc comment of `resource.rs` disagrees with the code; the
targets themselves (lines 41–88, 122–163, 193–225) have no doc comments.

## Rust tests

Upstream `mod tests` (lines 228–310) checks the serialization, which no statement covers; it runs
the builders only as setup: `test_resource_serialization` (U01, U03, U04, U05),
`test_resource_contents_serialization` (no target: it builds the variant literally),
`test_resource_template_with_icons` (U09–U13), `test_resource_template_without_icons` (U09),
`test_resource_size_u64` (U01, U05 with `5_000_000_000`), `test_resource_with_annotations` (U01,
U08), `test_resource_template_with_meta` (U09, U14).

The UD tests of translation patch 02 (`formal/trusted/patches/02-phase2-tests.patch`, `mod
resource_boundary_tests` appended to `resource.rs`, not feature-gated; expected values from the
upstream source, not from the Lean models):
* `u_string_from_str_model`: the external model `From<&str> for String` and the form
  `"text/plain".into()` of U16 (the 10-byte literal), i.e. the law `into_toStr`;
* `u_resource_builders`: U01 (`&str` and `String` arguments, the whole expected `Resource`; URI
  and name in argument order), U02–U08 (each applied to the all-`None` value and to a value with
  every field set, changing only its own field; U02 with `String` equal to `&str`; U05 with `0`
  and `u64::MAX`);
* `u_resource_template_builders`: U09 and U10–U15, likewise;
* `u_resource_contents_builders`: U16 (also with `String` arguments), U17, U18 and U19 on each
  variant, also replacing an existing value, with `with_meta` keeping a MIME type set before it
  and `with_mime_type` a `_meta`; so `with_mime_type_text` (`"text/markdown"`) and
  `with_mime_type_blob` (`"image/png"`).

No Rust test: the 15 `_fail` companions (a failing `Into` is caller code).

## Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.resource.<Type>.<function>`
(compositions and companions keep the name of their statement), proved by its spec theorem in
`formal/proofs/Proofs/Model/Resource.lean` (function spec theorems
`rmcp.model.resource.<Type>.<function>_spec`, companions and compositions
`rmcp.model.resource.<Type>.<statement>`), and followed by the assumptions its proof depends on,
checked by `#print axioms` under `#guard_msgs`. The restated text is that of the signed-off
statements; the restatements stay in the namespace of the function (`theorem
_root_.Theorems.…`), so that the statement text is unchanged.

*Sign-off.* The 36 statements: signed off by the spec owner (Hoang Le Truong) on 2026-11-30
(decision US1) and proved; drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`),
specification stage round 2 (triage RS1–RS4). R1–R5 are bugs H27–H31 (decision
US2).

*Definitions:* none beyond plain Lean. *External models used*: see "External models used" above
(decision UD1; the `From<&str> for String` model, exact, no opaque constant). No statement
reaches a native-code assumption.

*Linkage and line citations.* "line" is `crates/rmcp/src/model/resource.rs` at upstream
`7caec76` (blob `9c27dce`). No translation patch changes `resource.rs` except patch 02, which
only appends `mod resource_boundary_tests` after line 310, so no generated `Source:` line moves:
they equal the upstream lines for all targets. All 19 targets are translated from the unmodified
source (`ORIGINAL`, decision UD1), certified by the linkage check.

*Translated configuration* (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan
Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan Section 1). Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 `nightly-2026.12.08-0a8562f`, until 2026-12-11
`nightly-2026.11.28-b434e6e`). The translation (`5561dfa`) is of upstream origin/main `7caec76` with
translation patches 01–11 applied in order (`scripts/apply-patches.sh`).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statement; theorem named in full
namespace rmcp.model.resource.Resource

/-! ## U01–U08: `Resource` (upstream lines 40–89) -/

/-- **Spec theorem for `rmcp::model::resource::Resource::new`** (U01)

Exactly the struct of lines 42–52: `uri` and `name` are the results of the caller's two `into`
conversions (evaluated in this order, lines 43, 44); `title`, `description`, `mime_type`, `size`,
`icons`, `meta`, `annotations` are `None` (lines 45–51). Premise: caller code. -/
theorem _root_.Theorems.resource.Resource.new {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) («name» : T1)
    (uri_string name_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri «name» ⦃
      (result : model.resource.Resource) =>
      result =
        { uri := uri_string, «name» := name_string, title := none, description := none,
          mime_type := none, size := none, icons := none, «meta» := none,
          annotations := none } ⦄ :=
  rmcp.model.resource.Resource.new_spec coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri
    «name» uri_string name_string h_uri_into h_name_into

/--
info: 'Theorems.resource.Resource.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.new

/-- **U01 failure companion (`uri`)**: if the conversion of `uri` fails, `new` fails with the
same error (line 43 is evaluated first; `name` is not converted). -/
theorem _root_.Theorems.resource.Resource.new_fail_uri {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) («name» : T1)
    (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri «name» = fail e :=
  rmcp.model.resource.Resource.new_fail_uri coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    uri «name» e h_uri_into

/--
info: 'Theorems.resource.Resource.new_fail_uri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.new_fail_uri

/-- **U01 failure companion (`name`)**: if `uri` converts and the conversion of `name` fails,
`new` fails with that error (line 44 after line 43). -/
theorem _root_.Theorems.resource.Resource.new_fail_name {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri : T0) («name» : T1)
    (uri_string : String) (e : Error)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri «name» = fail e :=
  rmcp.model.resource.Resource.new_fail_name coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    uri «name» uri_string e h_uri_into h_name_into

/--
info: 'Theorems.resource.Resource.new_fail_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.new_fail_name

/-- **Spec theorem for `rmcp::model::resource::Resource::with_title`** (U02)

`self` with `title := Some(title.into())`, every other field unchanged (lines 55–58). Premise:
caller code. -/
theorem _root_.Theorems.resource.Resource.with_title {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃ (result : model.resource.Resource) =>
      result = { self with title := some title_string } ⦄ :=
  rmcp.model.resource.Resource.with_title_spec coreconvertIntoT0StringInst self title title_string
    h_title_into

/--
info: 'Theorems.resource.Resource.with_title' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.with_title

/-- **U02 failure companion**: if the caller's conversion fails, `with_title` fails with the
same error (line 56, the only fallible step). -/
theorem _root_.Theorems.resource.Resource.with_title_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e :=
  rmcp.model.resource.Resource.with_title_fail coreconvertIntoT0StringInst self title e h_title_into

/--
info: 'Theorems.resource.Resource.with_title_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.with_title_fail

/-- **Spec theorem for `rmcp::model::resource::Resource::with_description`** (U03)

`self` with `description := Some(description.into())`, every other field unchanged (lines
60–63). Premise: caller code. -/
theorem _root_.Theorems.resource.Resource.with_description {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (description : T0) (description_string : String)
    (h_description_into : coreconvertIntoT0StringInst.into description = ok description_string) :
    with_description coreconvertIntoT0StringInst self description ⦃
      (result : model.resource.Resource) =>
      result = { self with description := some description_string } ⦄ :=
  rmcp.model.resource.Resource.with_description_spec coreconvertIntoT0StringInst self description
    description_string h_description_into

/--
info: 'Theorems.resource.Resource.with_description' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.with_description

/-- **U03 failure companion**: if the caller's conversion fails, `with_description` fails with
the same error (line 61, the only fallible step). -/
theorem _root_.Theorems.resource.Resource.with_description_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (description : T0) (e : Error)
    (h_description_into : coreconvertIntoT0StringInst.into description = fail e) :
    with_description coreconvertIntoT0StringInst self description = fail e :=
  rmcp.model.resource.Resource.with_description_fail coreconvertIntoT0StringInst self description e
    h_description_into

/--
info: 'Theorems.resource.Resource.with_description_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.with_description_fail

/-- **Spec theorem for `rmcp::model::resource::Resource::with_mime_type`** (U04)

`self` with `mime_type := Some(mime_type.into())`, every other field unchanged (lines 65–68).
The string is not checked to be a MIME type (R4, bug, decision US2). Premise:
caller code. -/
theorem _root_.Theorems.resource.Resource.with_mime_type {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (mime_type : T0) (mime_type_string : String)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = ok mime_type_string) :
    with_mime_type coreconvertIntoT0StringInst self mime_type ⦃
      (result : model.resource.Resource) =>
      result = { self with mime_type := some mime_type_string } ⦄ :=
  rmcp.model.resource.Resource.with_mime_type_spec coreconvertIntoT0StringInst self mime_type
    mime_type_string h_mime_type_into

/--
info: 'Theorems.resource.Resource.with_mime_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.with_mime_type

/-- **U04 failure companion**: if the caller's conversion fails, `with_mime_type` fails with the
same error (line 66, the only fallible step). -/
theorem _root_.Theorems.resource.Resource.with_mime_type_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.Resource) (mime_type : T0) (e : Error)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = fail e) :
    with_mime_type coreconvertIntoT0StringInst self mime_type = fail e :=
  rmcp.model.resource.Resource.with_mime_type_fail coreconvertIntoT0StringInst self mime_type e
    h_mime_type_into

/--
info: 'Theorems.resource.Resource.with_mime_type_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.with_mime_type_fail

/-- **Spec theorem for `rmcp::model::resource::Resource::with_size`** (U05)  `self` with `size :=
Some(size)`, every other field unchanged (lines 70–73), for every `u64` (no check against any
content, R4; `ResourceTemplate` has no such builder, R2; bugs, decision US2). No premise. -/
theorem _root_.Theorems.resource.Resource.with_size (self : model.resource.Resource) (size : U64) :
    self.with_size size ⦃ (result : model.resource.Resource) =>
      result = { self with size := some size } ⦄ :=
  rmcp.model.resource.Resource.with_size_spec self size

/--
info: 'Theorems.resource.Resource.with_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.with_size

/-- **Spec theorem for `rmcp::model::resource::Resource::with_icons`** (U06)

`self` with `icons := Some(icons)`, every other field unchanged (lines 75–78); a previous list is
replaced, not extended (R5, bug, decision US2). No premise. -/
theorem _root_.Theorems.resource.Resource.with_icons
    (self : model.resource.Resource) (icons : alloc.vec.Vec model.Icon) :
    self.with_icons icons ⦃ (result : model.resource.Resource) =>
      result = { self with icons := some icons } ⦄ :=
  rmcp.model.resource.Resource.with_icons_spec self icons

/--
info: 'Theorems.resource.Resource.with_icons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.with_icons

/-- **Spec theorem for `rmcp::model::resource::Resource::with_meta`** (U07)

`self` with `meta := Some(meta)`, every other field unchanged (lines 80–83); a previous `_meta` is
replaced, not merged (R5, bug, decision US2). The drop of the replaced
`MetaObject` is not modelled (stated exception, decision UD1). No premise. -/
theorem _root_.Theorems.resource.Resource.with_meta
    (self : model.resource.Resource) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.resource.Resource) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.resource.Resource.with_meta_spec self «meta»

/--
info: 'Theorems.resource.Resource.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.with_meta

/-- **Spec theorem for `rmcp::model::resource::Resource::with_annotations`** (U08)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 85–88). No
premise. -/
theorem _root_.Theorems.resource.Resource.with_annotations (self : model.resource.Resource)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.resource.Resource) =>
      result = { self with annotations := some annotations } ⦄ :=
  rmcp.model.resource.Resource.with_annotations_spec self annotations

/--
info: 'Theorems.resource.Resource.with_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.Resource.with_annotations

end rmcp.model.resource.Resource

namespace rmcp.model.resource.ResourceTemplate

/-! ## U09–U15: `ResourceTemplate` (upstream lines 121–164) -/

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::new`** (U09)

Exactly the struct of lines 123–132: `uri_template` and `name` are the results of the caller's
two `into` conversions (in this order, lines 124, 125); `title`, `description`, `mime_type`,
`icons`, `meta`, `annotations` are `None` (lines 126–131). The struct has no `size` field (lines
96–119; R2, bug, decision US2), and the template is not checked to be an RFC
6570 template (R4). Premise: caller code. -/
theorem _root_.Theorems.resource.ResourceTemplate.new {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri_template : T0)
    («name» : T1) (uri_template_string name_string : String)
    (h_uri_template_into : coreconvertIntoT0StringInst.into uri_template = ok uri_template_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri_template «name» ⦃
      (result : model.resource.ResourceTemplate) =>
      result =
        { uri_template := uri_template_string, «name» := name_string, title := none,
          description := none, mime_type := none, icons := none, «meta» := none,
          annotations := none } ⦄ :=
  rmcp.model.resource.ResourceTemplate.new_spec coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst uri_template «name» uri_template_string name_string
    h_uri_template_into h_name_into

/--
info: 'Theorems.resource.ResourceTemplate.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.new

/-- **U09 failure companion (`uri_template`)**: if the conversion of `uri_template` fails, `new`
fails with the same error (line 124 is evaluated first; `name` is not converted). -/
theorem _root_.Theorems.resource.ResourceTemplate.new_fail_uri_template {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri_template : T0)
    («name» : T1) (e : Error)
    (h_uri_template_into : coreconvertIntoT0StringInst.into uri_template = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri_template «name» = fail e :=
  rmcp.model.resource.ResourceTemplate.new_fail_uri_template coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst uri_template «name» e h_uri_template_into

/--
info: 'Theorems.resource.ResourceTemplate.new_fail_uri_template' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.new_fail_uri_template

/-- **U09 failure companion (`name`)**: if `uri_template` converts and the conversion of `name`
fails, `new` fails with that error (line 125 after line 124). -/
theorem _root_.Theorems.resource.ResourceTemplate.new_fail_name {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (uri_template : T0)
    («name» : T1) (uri_template_string : String) (e : Error)
    (h_uri_template_into : coreconvertIntoT0StringInst.into uri_template = ok uri_template_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst uri_template «name» = fail e :=
  rmcp.model.resource.ResourceTemplate.new_fail_name coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst uri_template «name» uri_template_string e h_uri_template_into
    h_name_into

/--
info: 'Theorems.resource.ResourceTemplate.new_fail_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.new_fail_name

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_title`** (U10)

`self` with `title := Some(title.into())`, every other field unchanged (lines 135–138). Premise:
caller code. -/
theorem _root_.Theorems.resource.ResourceTemplate.with_title {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃
      (result : model.resource.ResourceTemplate) =>
      result = { self with title := some title_string } ⦄ :=
  rmcp.model.resource.ResourceTemplate.with_title_spec coreconvertIntoT0StringInst self title
    title_string h_title_into

/--
info: 'Theorems.resource.ResourceTemplate.with_title' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.with_title

/-- **U10 failure companion**: if the caller's conversion fails, `with_title` fails with the
same error (line 136, the only fallible step). -/
theorem _root_.Theorems.resource.ResourceTemplate.with_title_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e :=
  rmcp.model.resource.ResourceTemplate.with_title_fail coreconvertIntoT0StringInst self title e
    h_title_into

/--
info: 'Theorems.resource.ResourceTemplate.with_title_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.with_title_fail

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_description`** (U11)

`self` with `description := Some(description.into())`, every other field unchanged (lines
140–143). Premise: caller code. -/
theorem _root_.Theorems.resource.ResourceTemplate.with_description {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (description : T0) (description_string : String)
    (h_description_into : coreconvertIntoT0StringInst.into description = ok description_string) :
    with_description coreconvertIntoT0StringInst self description ⦃
      (result : model.resource.ResourceTemplate) =>
      result = { self with description := some description_string } ⦄ :=
  rmcp.model.resource.ResourceTemplate.with_description_spec coreconvertIntoT0StringInst self
    description description_string h_description_into

/--
info: 'Theorems.resource.ResourceTemplate.with_description' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.with_description

/-- **U11 failure companion**: if the caller's conversion fails, `with_description` fails with
the same error (line 141, the only fallible step). -/
theorem _root_.Theorems.resource.ResourceTemplate.with_description_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (description : T0) (e : Error)
    (h_description_into : coreconvertIntoT0StringInst.into description = fail e) :
    with_description coreconvertIntoT0StringInst self description = fail e :=
  rmcp.model.resource.ResourceTemplate.with_description_fail coreconvertIntoT0StringInst self
    description e h_description_into

/--
info: 'Theorems.resource.ResourceTemplate.with_description_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.with_description_fail

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_mime_type`** (U12)

`self` with `mime_type := Some(mime_type.into())`, every other field unchanged (lines 145–148).
The string is not checked to be a MIME type (R4, bug, decision US2). Premise:
caller code. -/
theorem _root_.Theorems.resource.ResourceTemplate.with_mime_type {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (mime_type : T0) (mime_type_string : String)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = ok mime_type_string) :
    with_mime_type coreconvertIntoT0StringInst self mime_type ⦃
      (result : model.resource.ResourceTemplate) =>
      result = { self with mime_type := some mime_type_string } ⦄ :=
  rmcp.model.resource.ResourceTemplate.with_mime_type_spec coreconvertIntoT0StringInst self
    mime_type mime_type_string h_mime_type_into

/--
info: 'Theorems.resource.ResourceTemplate.with_mime_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.with_mime_type

/-- **U12 failure companion**: if the caller's conversion fails, `with_mime_type` fails with the
same error (line 146, the only fallible step). -/
theorem _root_.Theorems.resource.ResourceTemplate.with_mime_type_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceTemplate) (mime_type : T0) (e : Error)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = fail e) :
    with_mime_type coreconvertIntoT0StringInst self mime_type = fail e :=
  rmcp.model.resource.ResourceTemplate.with_mime_type_fail coreconvertIntoT0StringInst self
    mime_type e h_mime_type_into

/--
info: 'Theorems.resource.ResourceTemplate.with_mime_type_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.with_mime_type_fail

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_icons`** (U13)

`self` with `icons := Some(icons)`, every other field unchanged (lines 150–153); a previous list
is replaced, not extended (R5, bug, decision US2). No premise. -/
theorem _root_.Theorems.resource.ResourceTemplate.with_icons
    (self : model.resource.ResourceTemplate)
    (icons : alloc.vec.Vec model.Icon) :
    self.with_icons icons ⦃ (result : model.resource.ResourceTemplate) =>
      result = { self with icons := some icons } ⦄ :=
  rmcp.model.resource.ResourceTemplate.with_icons_spec self icons

/--
info: 'Theorems.resource.ResourceTemplate.with_icons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.with_icons

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_meta`** (U14)

`self` with `meta := Some(meta)`, every other field unchanged (lines 155–158); a previous `_meta`
is replaced, not merged (R5, bug, decision US2). The drop of the replaced
`MetaObject` is not modelled (stated exception, decision UD1). No premise. -/
theorem _root_.Theorems.resource.ResourceTemplate.with_meta (self : model.resource.ResourceTemplate)
    («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.resource.ResourceTemplate) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.resource.ResourceTemplate.with_meta_spec self «meta»

/--
info: 'Theorems.resource.ResourceTemplate.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.with_meta

/-- **Spec theorem for `rmcp::model::resource::ResourceTemplate::with_annotations`** (U15)

`self` with `annotations := Some(annotations)`, every other field unchanged (lines 160–163). No
premise. -/
theorem _root_.Theorems.resource.ResourceTemplate.with_annotations
    (self : model.resource.ResourceTemplate)
    (annotations : model.annotated.Annotations) :
    self.with_annotations annotations ⦃ (result : model.resource.ResourceTemplate) =>
      result = { self with annotations := some annotations } ⦄ :=
  rmcp.model.resource.ResourceTemplate.with_annotations_spec self annotations

/--
info: 'Theorems.resource.ResourceTemplate.with_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceTemplate.with_annotations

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
theorem _root_.Theorems.resource.ResourceContents.text {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (text : T0) (uri : T1)
    (text_string uri_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string)
    (h_uri_into : coreconvertIntoT1StringInst.into uri = ok uri_string) :
    ResourceContents.text coreconvertIntoT0StringInst coreconvertIntoT1StringInst text uri ⦃
      (result : model.resource.ResourceContents) =>
      result = .TextResourceContents uri_string (some "text/plain") text_string none ⦄ :=
  rmcp.model.resource.ResourceContents.text_spec coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst text uri text_string uri_string h_text_into h_uri_into

/--
info: 'Theorems.resource.ResourceContents.text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.text

/-- **U16 failure companion (`uri`)**: if the conversion of `uri` fails, `text` fails with the
same error (line 195 is evaluated first; neither the literal nor `text` is converted; R3). -/
theorem _root_.Theorems.resource.ResourceContents.text_fail_uri {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (text : T0) (uri : T1)
    (e : Error) (h_uri_into : coreconvertIntoT1StringInst.into uri = fail e) :
    ResourceContents.text coreconvertIntoT0StringInst coreconvertIntoT1StringInst text uri =
      fail e :=
  rmcp.model.resource.ResourceContents.text_fail_uri coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst text uri e h_uri_into

/--
info: 'Theorems.resource.ResourceContents.text_fail_uri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.text_fail_uri

/-- **U16 failure companion (`text`)**: if `uri` converts and the conversion of `text` fails,
`text` fails with that error (line 197, after line 195 and the literal of line 196, which cannot
fail under the model: law `into_toStr`). -/
theorem _root_.Theorems.resource.ResourceContents.text_fail_text {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (text : T0) (uri : T1)
    (uri_string : String) (e : Error)
    (h_uri_into : coreconvertIntoT1StringInst.into uri = ok uri_string)
    (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    ResourceContents.text coreconvertIntoT0StringInst coreconvertIntoT1StringInst text uri =
      fail e :=
  rmcp.model.resource.ResourceContents.text_fail_text coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst text uri uri_string e h_uri_into h_text_into

/--
info: 'Theorems.resource.ResourceContents.text_fail_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.text_fail_text

/-- **Spec theorem for `rmcp::model::resource::ResourceContents::blob`** (U17)

Exactly `BlobResourceContents` of lines 203–208: `uri` and `blob` are the results of the caller's
two `into` conversions (in the order `uri`, line 204, then `blob`, line 206, although `blob` is
the first parameter, line 202; R3); `mime_type` (line 205, unlike `text`: R1) and `meta` (line
207) are `None`. The string is not checked to be Base64 (R4). Bugs, decision
US2. Premise: caller code. -/
theorem _root_.Theorems.resource.ResourceContents.blob {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (blob : T0) (uri : T1)
    (blob_string uri_string : String)
    (h_blob_into : coreconvertIntoT0StringInst.into blob = ok blob_string)
    (h_uri_into : coreconvertIntoT1StringInst.into uri = ok uri_string) :
    ResourceContents.blob coreconvertIntoT0StringInst coreconvertIntoT1StringInst blob uri ⦃
      (result : model.resource.ResourceContents) =>
      result = .BlobResourceContents uri_string none blob_string none ⦄ :=
  rmcp.model.resource.ResourceContents.blob_spec coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst blob uri blob_string uri_string h_blob_into h_uri_into

/--
info: 'Theorems.resource.ResourceContents.blob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.blob

/-- **U17 failure companion (`uri`)**: if the conversion of `uri` fails, `blob` fails with the
same error (line 204 is evaluated first; `blob` is not converted; R3). -/
theorem _root_.Theorems.resource.ResourceContents.blob_fail_uri {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (blob : T0) (uri : T1)
    (e : Error) (h_uri_into : coreconvertIntoT1StringInst.into uri = fail e) :
    ResourceContents.blob coreconvertIntoT0StringInst coreconvertIntoT1StringInst blob uri =
      fail e :=
  rmcp.model.resource.ResourceContents.blob_fail_uri coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst blob uri e h_uri_into

/--
info: 'Theorems.resource.ResourceContents.blob_fail_uri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.blob_fail_uri

/-- **U17 failure companion (`blob`)**: if `uri` converts and the conversion of `blob` fails,
`blob` fails with that error (line 206 after line 204). -/
theorem _root_.Theorems.resource.ResourceContents.blob_fail_blob {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (blob : T0) (uri : T1)
    (uri_string : String) (e : Error)
    (h_uri_into : coreconvertIntoT1StringInst.into uri = ok uri_string)
    (h_blob_into : coreconvertIntoT0StringInst.into blob = fail e) :
    ResourceContents.blob coreconvertIntoT0StringInst coreconvertIntoT1StringInst blob uri =
      fail e :=
  rmcp.model.resource.ResourceContents.blob_fail_blob coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst blob uri uri_string e h_uri_into h_blob_into

/--
info: 'Theorems.resource.ResourceContents.blob_fail_blob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.blob_fail_blob

/-- **Spec theorem for `rmcp::model::resource::ResourceContents::with_mime_type`** (U18)

The same variant as `self`, with `mime_type := Some(mime_type.into())` and `uri`, the text or
blob, and `meta` unchanged (lines 211–217: one arm per variant, lines 213, 214, each assigning
only `mime_type`). Premise: caller code. -/
theorem _root_.Theorems.resource.ResourceContents.with_mime_type {T0 : Type}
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
          .BlobResourceContents uri (some mime_type_string) blob «meta» ⦄ :=
  rmcp.model.resource.ResourceContents.with_mime_type_spec coreconvertIntoT0StringInst self
    mime_type mime_type_string h_mime_type_into

/--
info: 'Theorems.resource.ResourceContents.with_mime_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.with_mime_type

/-- **U18 failure companion**: for either variant of `self`, if the caller's conversion fails,
`with_mime_type` fails with the same error (lines 213, 214: each arm's only fallible step). -/
theorem _root_.Theorems.resource.ResourceContents.with_mime_type_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.resource.ResourceContents) (mime_type : T0) (e : Error)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = fail e) :
    with_mime_type coreconvertIntoT0StringInst self mime_type = fail e :=
  rmcp.model.resource.ResourceContents.with_mime_type_fail coreconvertIntoT0StringInst self
    mime_type e h_mime_type_into

/--
info: 'Theorems.resource.ResourceContents.with_mime_type_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.with_mime_type_fail

/-- **Spec theorem for `rmcp::model::resource::ResourceContents::with_meta`** (U19)

The same variant as `self`, with `meta := Some(meta)` and `uri`, `mime_type` and the text or blob
unchanged (lines 219–225: one arm per variant, lines 221, 222, each assigning only `meta`); a
previous `_meta` is replaced, not merged (R5, bug, decision US2). The drop of
the replaced `MetaObject` is not modelled (stated exception, decision UD1). No premise. -/
theorem _root_.Theorems.resource.ResourceContents.with_meta (self : model.resource.ResourceContents)
    («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.resource.ResourceContents) =>
      result =
        match self with
        | .TextResourceContents uri mime_type text _ =>
          .TextResourceContents uri mime_type text (some «meta»)
        | .BlobResourceContents uri mime_type blob _ =>
          .BlobResourceContents uri mime_type blob (some «meta») ⦄ :=
  rmcp.model.resource.ResourceContents.with_meta_spec self «meta»

/--
info: 'Theorems.resource.ResourceContents.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.with_meta

/-- **U16 then U18**: `ResourceContents::text(text, uri).with_mime_type(mime_type)` is the text
variant with the given MIME type in place of the preset `"text/plain"` and no `_meta` (lines
193–200, 211–217; R1). Premise: caller code (the three conversions). -/
theorem _root_.Theorems.resource.ResourceContents.with_mime_type_text {T0 T1 T2 : Type}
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
      result = .TextResourceContents uri_string (some mime_type_string) text_string none ⦄ :=
  rmcp.model.resource.ResourceContents.with_mime_type_text coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst coreconvertIntoT2StringInst text uri mime_type text_string
    uri_string mime_type_string h_text_into h_uri_into h_mime_type_into

/--
info: 'Theorems.resource.ResourceContents.with_mime_type_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.with_mime_type_text

/-- **U17 then U18**: `ResourceContents::blob(blob, uri).with_mime_type(mime_type)` is the blob
variant with the given MIME type and no `_meta` (lines 202–209, 211–217). Premise: caller code
(the three conversions). -/
theorem _root_.Theorems.resource.ResourceContents.with_mime_type_blob {T0 T1 T2 : Type}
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
      result = .BlobResourceContents uri_string (some mime_type_string) blob_string none ⦄ :=
  rmcp.model.resource.ResourceContents.with_mime_type_blob coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst coreconvertIntoT2StringInst blob uri mime_type blob_string
    uri_string mime_type_string h_blob_into h_uri_into h_mime_type_into

/--
info: 'Theorems.resource.ResourceContents.with_mime_type_blob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.resource.ResourceContents.with_mime_type_blob

end rmcp.model.resource.ResourceContents
