/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Model.Prompt

@[expose] public section

/-!
# Public API of `crates/rmcp/src/model/prompt.rs`: the prompt model (P01–P14)

The 27 top-level statements of the prompt model, signed off by the spec owner on 2026-11-30
(decision PS1) and proved in `formal/proofs/Proofs/Model/Prompt.lean`; the one composition that
mentions the intermediate B17 `ContentBlock::text`, `new_text_eq_new_contentBlock_text`, is
restated in `formal/proofs/Proofs/Internal/Model/Prompt.lean`. The theorem docstrings below are
unchanged signed-off text.

## Targets and placement

All 14 targets are `pub` methods of `prompt.rs`: `Prompt` (P01–P05, upstream lines 28–77),
`PromptArgument` (P06–P09, lines 93–117) and `PromptMessage` (P10–P14, lines 130–244, without
the `base64` constructors `new_image`, `new_audio`, lines 142–188).

Placement (lead brief, computed from the bodies in `Rmcp/Funs.lean`, namespace `model.prompt`): no
target calls another target, so all 14 are **top-level** and their statements are restated here, as
`Theorems.prompt.<Type>.<function>`. P11 `new_text` calls the verified B17 `ContentBlock::text`
(`content.rs` lines 280–282), which is already intermediate
(`formal/proofs/Proofs/Internal/Model/Content.lean`); so the one composition that mentions B17,
`PromptMessage.new_text_eq_new_contentBlock_text`, is restated in
`formal/proofs/Proofs/Internal/Model/Prompt.lean`. Column "Place": `Internal` or `Specs`. One row
per statement, or per group of failure companions; the theorem is `Theorems.prompt.<Statement>`
without `_spec`.

| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| P01 | `Prompt::new` | `Prompt.new_spec` | exactly the struct: `name` the `into` result, `description` `None` or `Some` of the `into` result, `arguments` unchanged, `title`, `icons`, `meta` `None` | caller code | Specs |
| P01 | `Prompt::new` | `Prompt.new_fail_name`, `Prompt.new_fail_description` | the first failing conversion, in Rust's order, is the outcome; no description conversion on `None` | caller code | Specs |
| P02 | `Prompt::from_raw` | `Prompt.from_raw_spec` | as P01 (R1) | caller code | Specs |
| P02 | `Prompt::from_raw` | `Prompt.from_raw_fail_name`, `Prompt.from_raw_fail_description` | as for P01 | caller code | Specs |
| P03 | `Prompt::with_title` | `Prompt.with_title_spec` | `title := Some(into)`, others unchanged (R3) | caller code | Specs |
| P03 | `Prompt::with_title` | `Prompt.with_title_fail` | a failing conversion is the outcome | caller code | Specs |
| P04 | `Prompt::with_icons` | `Prompt.with_icons_spec` | `icons := Some(v)`, others unchanged (R3) | none | Specs |
| P05 | `Prompt::with_meta` | `Prompt.with_meta_spec` | `meta := Some(m)`, others unchanged (R3) | none | Specs |
| P06 | `PromptArgument::new` | `PromptArgument.new_spec` | exactly the struct: `name` the `into` result, `title`, `description`, `required` `None` (R2) | caller code | Specs |
| P06 | `PromptArgument::new` | `PromptArgument.new_fail` | a failing conversion is the outcome | caller code | Specs |
| P07 | `PromptArgument::with_title` | `PromptArgument.with_title_spec` | `title := Some(into)`, others unchanged (R3) | caller code | Specs |
| P07 | `PromptArgument::with_title` | `PromptArgument.with_title_fail` | a failing conversion is the outcome | caller code | Specs |
| P08 | `PromptArgument::with_description` | `PromptArgument.with_description_spec` | `description := Some(into)`, others unchanged (R3) | caller code | Specs |
| P08 | `PromptArgument::with_description` | `PromptArgument.with_description_fail` | a failing conversion is the outcome | caller code | Specs |
| P09 | `PromptArgument::with_required` | `PromptArgument.with_required_spec` | `required := Some(b)`, others unchanged | none | Specs |
| P10 | `PromptMessage::new` | `PromptMessage.new_spec` | exactly `{role, content}` | none | Specs |
| P11 | `PromptMessage::new_text` | `PromptMessage.new_text_spec` | the role and the `Text` block of the `into` result, `meta`, `annotations` `None` | caller code | Specs |
| P11 | `PromptMessage::new_text` | `PromptMessage.new_text_fail` | a failing conversion is the outcome | caller code | Specs |
| P12 | `PromptMessage::new_resource` | `PromptMessage.new_resource_spec` | the role and the `Resource` block: a `TextResourceContents` for `Some(t)`, a `BlobResourceContents` with blob `""` for `None` (R5, R7) | none | Specs |
| P13 | `PromptMessage::new_text_with_meta` | `PromptMessage.new_text_with_meta_spec` | the role and the `Text` block of the `into` result, the given `meta`, `annotations` `None` (R6) | caller code | Specs |
| P13 | `PromptMessage::new_text_with_meta` | `PromptMessage.new_text_with_meta_fail` | a failing conversion is the outcome | caller code | Specs |
| P14 | `PromptMessage::new_resource_link` | `PromptMessage.new_resource_link_spec` | the role and the `ResourceLink` block of the resource unchanged | none | Specs |
| P02 = P01 | `from_raw` vs `new` | `Prompt.from_raw_eq_new` | the same `Result` for every instance and argument (R1) | none | Specs |
| P11 = P10 ∘ B17 | `new_text(r, t)` vs `new(r, ContentBlock::text(t))` | `PromptMessage.new_text_eq_new_contentBlock_text` | the same `Result` for every instance and argument | none | Internal |
| P13 = P11 | `new_text_with_meta(r, t, None)` vs `new_text(r, t)` | `PromptMessage.new_text_with_meta_none_eq_new_text` | the same `Result` for every instance and argument (R6) | none | Specs |
| P14 = P10 ∘ B22 | `new_resource_link(r, res)` vs `new(r, ContentBlock::resource_link(res))` | `PromptMessage.new_resource_link_eq_new_contentBlock_resource_link` | the same `Result` for every argument | none | Specs |

So 14 targets, the 10 failure companions (P01, P02 two each; P03, P06, P07, P08, P11, P13 one
each) and 4 compositions: 28 statements. Of these, 1 goes to `Internal`
(`new_text_eq_new_contentBlock_text`) and 27 to `Specs` (this file).

## What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). No target returns a Rust `Result`. Every
postcondition determines the result: a whole-structure equality, in P12 with a `match` on `text`
whose two arms are one value each. The only failure of the models is a failing caller `Into`
conversion (P01–P03, P06–P08, P11, P13), excluded by the caller-code premise; the `_fail`
companions state the `fail e` case, in Rust's order of evaluation (a diverging conversion is not
stated). In P01 and P02 the struct literal converts `name` (line 39, resp. 54) before it maps
`description` (line 41, resp. 56); the description is converted only when it is `Some` (Rust
`Option::map`, rust-src `core/src/option.rs` lines 1160–1168 of `nightly-2026-11-25`; Lean
`core.option.Option.map`, Aeneas `backends/lean/Aeneas/Std/Core/CoreOption.lean` lines 41–50,
docstring 39–40; the `none` arm is line 50), so for `None` there is no premise on, and no failure
of, the description conversion. P12 has no conversion: its only external call, `String::new()`
(line 209), is `ok ""` under the model.

## Premises (caller must ensure)

* **caller code** (`h_…_into`): the caller's `Into<String>` conversion returns the value the
  hypothesis names, following lead decision QR4 for `task.rs` Q01/Q02 (`formal/docs/DECISIONS.md`,
  row QD1–QD3; as the `tool.rs`, `resource.rs` and `content.rs` builders). The `Into` instance is
  quantified over; no model of a `From` impl is used for it. Side effects of the conversion are
  not described. In P01 and P02 the description premise `h_description_into` is a `match` on the
  pair (`description`, `description_string`): for `none` it only requires `description_string =
  none` (no conversion runs), for `some d` it requires `into d = ok s` with `description_string =
  some s`; a mixed pair is `False`, so no premise can be given for it.
* No other premise.

## External models used

`formal/trusted/Rmcp/FunsExternal.lean`, section "`content.rs` content blocks" (decision BD2):
`alloc.string.String.new` (the `String::new()` of the blob branch of P12, line 209), `ok ""`. No
other external model. From the Aeneas library (`nightly-2026.12.24-e70d34e`):
`core.option.Option.map` (P01, P02; `CoreOption.lean` lines 41–50). The closures of hunk P1 of
translation patch 13 (`|d| d.into()`, lines 41 and 56 after the patch) are generated
(`model.prompt.Prompt.new.closure…call_once`, `model.prompt.Prompt.from_raw.closure…call_once` in
`Rmcp/Funs.lean`): their `call_once` is the caller's `Into` instance; they are not models. P11
reaches B17 and B01 (`content.rs` lines 280–282, 38–44), which call only the caller's instance.
No statement reaches a native-code assumption.

## Not covered

Allocation failure; the drop of a deeply nested replaced `_meta` (an `Option<MetaObject>` map of
`Value`s) in P05 `Prompt::with_meta` (line 74), on the success path, which recurses and may overflow
the stack (a stated exception of the trust base, to be listed for `prompt.rs` in
`formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models", as for B02, B05, B08, B12
under decision BD2; drop glue is not modelled), so no theorem states it; the drop glue of the other
replaced fields (`title`, `icons` in P03, P04; `title`, `description`, `required` in P07–P09) and,
after a panic in the caller's `into`, the unwinding drop of the values already converted and the
arguments not yet converted (in P01 and P02 the `description` and `arguments` when `name` panics,
the converted name and `arguments` when the description panics; in P03, P07, P08 `self`; in P11, P13
the role and, in P13, the `meta`), where the Lean result is already `fail`; caller `Into` side
effects; `PromptMessage::new_image` and `new_audio` (lines 142–188, feature `base64`, enabled in the
translated configuration through `request-state`, but not targets; decision PD2); the derived
`Default`, `Debug`, `Clone`, `PartialEq`, `Serialize`, `Deserialize` (and, with feature `schemars`,
`JsonSchema`) impls of `Prompt`, `PromptArgument` (lines 10–12, 80–81) and `Debug`, `Clone`,
`PartialEq`, `Serialize`, `Deserialize` (and, with feature `schemars`, `JsonSchema`) of
`PromptMessage` (lines 122–123), with the `camelCase`/`_meta` renames and the `skip_serializing_if`
attributes (lines 11, 16–24, 85–89); upstream's serde tests (lines 246–372, see "Rust tests").

## Bugs and recorded behaviours (decision PS2)

Stated exactly; signed off and proved 2026-11-30 (decision PS1). Classified on 2026-11-30
(decision PS2): R1 is bug **H38** and R2 is bug **H39**, both of low severity
(`formal/docs/FINDINGS.md`, "Bugs found"); R3–R8 are recorded behaviours, not bugs.

* **R1** (bug H38, low severity; `new` and `from_raw` are the same function): the two bodies (lines
  38–45 and 53–60) are identical; only the way the generic parameters are written differs (named
  `N`, `D` with a `where` clause, lines 29–37; `impl Into<String>`, lines 48–52). Neither has a doc
  comment that says how they differ. `from_raw` declares no named type parameters (lines 48–52), so
  it accepts no turbofish (rustc E0107), and a `None` description needs a type annotation on the
  `None` (for example `None::<String>` or an annotated binding), while `new` also accepts `new::<_,
  String>`. `new_spec` (P01), `from_raw_spec` (P02), `from_raw_eq_new`.
* **R2** (bug H39, low severity; `PromptArgument::new` leaves `required` unset): `required` is
  `None` (line 99), not `Some(false)`; `title` and `description` are `None` (lines 97, 98).
  `PromptArgument.new_spec` (P06).
* **R3** (recorded behaviour; the setters replace, they do not merge): `with_title` (lines 64, 104),
  `with_description` (line 109), `with_icons` (line 69), `with_meta` (line 74) and `with_required`
  (line 114) set the field to `Some(arg)`, discarding a previous value whole: a previous `_meta` map
  is not merged key by key, a previous icon list is not extended. There is no setter for
  `Prompt::description` or `Prompt::arguments` (only through `new`, `from_raw`), and none that
  resets a field to `None`. `with_title_spec`, `with_icons_spec`, `with_meta_spec` (P03–P05),
  `PromptArgument.with_title_spec`, `with_description_spec`, `with_required_spec` (P07–P09).
* **R4** (recorded behaviour; no validation): every builder stores its arguments unchanged. The
  prompt and argument names may be empty; the argument list is stored as given, with duplicate
  argument names, in any order (line 42, 57); the URI of `new_resource` is not checked to be a URI,
  its MIME type not to be a MIME type, nor to agree with the text or blob variant (lines 201–202,
  207–208). Every `_spec` statement above, for arbitrary arguments.
* **R5** (recorded behaviour; `new_resource` with `text = None` gives an empty blob): for `None` the
  contents are a `BlobResourceContents` whose `blob` is `String::new()`, the empty string (lines
  206–211), with the given URI and MIME type; for `Some("")` a `TextResourceContents` with empty
  text (lines 200–205). The blob is not checked to be Base64, and the function offers no way to pass
  blob data. `new_resource_spec` (P12).
* **R6** (recorded behaviour; `new_text_with_meta` and `new_text` set no annotations):
  `new_text_with_meta` sets `annotations` to `None` (line 233); `new_text` sets both `_meta` and
  `annotations` to `None` (through B17/B01, `content.rs` lines 41–42); `new_resource` takes
  `annotations` as an argument (line 197), the text constructors do not. `new_text_spec` (P11),
  `new_text_with_meta_spec` (P13), `new_text_with_meta_none_eq_new_text`.
* **R7** (recorded behaviour; `new_resource`: two adjacent `_meta` arguments): `resource_meta` (line
  195) becomes the `_meta` of the `EmbeddedResource` block (line 216), `resource_content_meta` (line
  196) the `_meta` of the contents (lines 204, 210); both have the type `Option<MetaObject>`, so an
  exchange of the two arguments type-checks. `new_resource_spec` (P12).
* **R8** (recorded behaviour; `new_resource` takes `String`, not `impl Into<String>`): `uri`,
  `mime_type` and `text` are `String`/`Option<String>` (lines 192–194), unlike the other text-taking
  constructors (lines 29–36, 49–50, 63, 94, 103, 108, 135, 223–225), so it converts nothing and
  cannot fail under the model. `new_resource_spec` (P12).

Doc observation (no statement): the type docs (lines 9, 79, 119–121) do not disagree with the code;
the targets themselves (lines 29–243) have no doc comments. The doc of `PromptMessage` (line 121)
lists the content union `text | image | audio | resource_link | resource`; the constructors build
`Text` (P11, P13), `Resource` (P12), `ResourceLink` (P14) and, with feature `base64` (enabled, but
these two are not targets, decision PD2), `Image` and `Audio`; P10 takes any block.

## Rust tests

Upstream `mod tests` (lines 246–372) checks the serialization, which no statement covers:
`test_prompt_message_image_serialization`,
`test_prompt_message_audio_serialization_and_deserialization` and
`test_prompt_message_content_resource_link_deserialization` call no target;
`test_prompt_message_new_audio_constructor` (feature `base64`) calls `new_audio`, not a target;
`test_prompt_message_resource_link_serialization` runs P14 as setup;
`test_prompt_message_resource_serialization_is_flat` runs P12 with `text = Some(…)` as setup.

The PD tests of translation patch 02 (`formal/trusted/patches/02-phase2-tests.patch`, `mod
prompt_boundary_tests` appended to `prompt.rs`, not feature-gated; expected values from the
upstream source, not from the Lean models; the test type `P13Shout` makes the caller's `Into`
instance visible):
* `p13_prompt_builders`: P01, P02 and hunk P1 (`&str`, `String` and `P13Shout` arguments, the
  whole expected `Prompt`; `None` description and arguments stay `None`, `Some("")` stays
  `Some("")`, `Some(vec![])` stays: `new_spec`, `from_raw_spec`, and so `from_raw_eq_new` on
  these vectors, R1); P03–P05 on the bare and the full prompt, replacing whole (R3);
* `p13_prompt_argument_builders`: P06 (`required` `None`, R2), P07–P09 on the bare and the full
  value (R3), the chain in two orders;
* `p13_prompt_message_builders`: P10, P11 (equal to `ContentBlock::text`, so
  `new_text_eq_new_contentBlock_text` on these vectors), P13 (`None` and `Some` `_meta`; equal to
  `new_text` for `None`: `new_text_with_meta_none_eq_new_text`, R6), P12 (text and blob branches,
  each `_meta` in its place, `Some("")` a text resource: R5, R7), P14 (equal to `new` with
  `ContentBlock::resource_link`: `new_resource_link_eq_new_contentBlock_resource_link`); each with
  both roles.

No Rust test: the 10 `_fail` companions (a failing `Into` is caller code).

## Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.prompt.<Type>.<function>`
(compositions and companions keep the name of their statement), proved by its spec theorem in
`formal/proofs/Proofs/Model/Prompt.lean` (function spec theorems
`rmcp.model.prompt.<Type>.<function>_spec`, companions and compositions
`rmcp.model.prompt.<Type>.<statement>`), and followed by the assumptions its proof depends on,
checked by `#print axioms` under `#guard_msgs`. The restated text is that of the signed-off
statements; the restatements stay in the namespace of the function (`theorem
_root_.Theorems.…`), so that the statement text is unchanged.

*Sign-off.* The 28 statements (27 here, 1 in `formal/proofs/Proofs/Internal/Model/Prompt.lean`):
signed off by the spec owner (Hoang Le Truong) on 2026-11-30 (decision PS1) and proved; drafted by
AI (Claude Code `mcp-spec`, `claude-opus-5-5`). R1 and R2 are bugs H38, H39; R3–R8 are recorded
behaviours (decision PS2).

*Definitions:* none beyond plain Lean. *External models used*: see "External models used" above
(decision BD2; exact model, no opaque constant). No statement reaches a native-code assumption.

*Linkage and line citations.* "line" is `crates/rmcp/src/model/prompt.rs` at upstream `7caec76`
(blob `062655a`). Translation patch 13 changes only lines 41 and 56 in place (hunk P1,
`description.map(Into::into)` to `description.map(|d| d.into())`, decision PD1), and patch 02
only appends `mod prompt_boundary_tests` after line 372, so no generated `Source:` line moves:
they equal the upstream lines for all targets. P01 and P02 are translated through patch 13
(linkage `patch-13`, decision PD1); P03–P14 from the unmodified source (`ORIGINAL`), certified by
the linkage check. `new_image` and `new_audio` are not translated (feature `base64`, decision
PD2).

*Translated configuration* (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan
Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan Section 1). Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 `nightly-2026.12.08-0a8562f`, until 2026-12-11
`nightly-2026.11.28-b434e6e`). The translation (`093f753`) is of upstream origin/main `7caec76` with
translation patches 01–13 applied in order (`scripts/apply-patches.sh`).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statement; theorem named in full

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
theorem _root_.Theorems.prompt.Prompt.new
    {N D : Type} (coreconvertIntoNStringInst : core.convert.Into N String)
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
          icons := none, «meta» := none } ⦄ :=
  rmcp.model.prompt.Prompt.new_spec coreconvertIntoNStringInst coreconvertIntoDStringInst «name»
    description arguments name_string description_string h_name_into h_description_into

/--
info: 'Theorems.prompt.Prompt.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.new

/-- **P01 failure companion (`name`)**: if the conversion of `name` fails, `new` fails with the
same error (line 39 is evaluated first; the description is not converted). Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.prompt.Prompt.new_fail_name
    {N D : Type} (coreconvertIntoNStringInst : core.convert.Into N String)
    (coreconvertIntoDStringInst : core.convert.Into D String) («name» : N)
    (description : Option D) (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument))
    (e : Error) (h_name_into : coreconvertIntoNStringInst.into «name» = fail e) :
    new coreconvertIntoNStringInst coreconvertIntoDStringInst «name» description arguments =
      fail e :=
  rmcp.model.prompt.Prompt.new_fail_name coreconvertIntoNStringInst coreconvertIntoDStringInst
    «name» description arguments e h_name_into

/--
info: 'Theorems.prompt.Prompt.new_fail_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.new_fail_name

/-- **P01 failure companion (`description`)**: if `name` converts and the description is
`Some(d)` whose conversion fails, `new` fails with that error (line 41 after line 39; for a
`None` description no conversion runs, so it cannot fail there). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.Prompt.new_fail_description {N D : Type}
    (coreconvertIntoNStringInst : core.convert.Into N String)
    (coreconvertIntoDStringInst : core.convert.Into D String) («name» : N) (d : D)
    (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument)) (name_string : String)
    (e : Error) (h_name_into : coreconvertIntoNStringInst.into «name» = ok name_string)
    (h_description_into : coreconvertIntoDStringInst.into d = fail e) :
    new coreconvertIntoNStringInst coreconvertIntoDStringInst «name» (some d) arguments =
      fail e :=
  rmcp.model.prompt.Prompt.new_fail_description coreconvertIntoNStringInst
    coreconvertIntoDStringInst «name» d arguments name_string e h_name_into h_description_into

/--
info: 'Theorems.prompt.Prompt.new_fail_description' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.new_fail_description

/-- **Spec theorem for `rmcp::model::prompt::Prompt::from_raw`** (P02)

Exactly the struct of lines 53–60, as P01: `name` is the result of the caller's `into` conversion
(line 54); `description` is `None` for `None` and `Some` of the caller's `into` result for `Some(d)`
(line 56, `description.map(|d| d.into())` after hunk P1 of patch 13); `arguments` is the argument
unchanged (line 57); `title`, `icons` and `meta` are `None` (lines 55, 58, 59). Premise: caller
code, as for P01. Same body as `new` (R1, bug H38, decision PS2). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.Prompt.from_raw
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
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
          icons := none, «meta» := none } ⦄ :=
  rmcp.model.prompt.Prompt.from_raw_spec coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    «name» description arguments name_string description_string h_name_into h_description_into

/--
info: 'Theorems.prompt.Prompt.from_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.from_raw

/-- **P02 failure companion (`name`)**: if the conversion of `name` fails, `from_raw` fails with
the same error (line 54 is evaluated first; the description is not converted). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.prompt.Prompt.from_raw_fail_name {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0)
    (description : Option T1) (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument))
    (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    from_raw coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» description
      arguments = fail e :=
  rmcp.model.prompt.Prompt.from_raw_fail_name coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst «name» description arguments e h_name_into

/--
info: 'Theorems.prompt.Prompt.from_raw_fail_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.from_raw_fail_name

/-- **P02 failure companion (`description`)**: if `name` converts and the description is
`Some(d)` whose conversion fails, `from_raw` fails with that error (line 56 after line 54; for a
`None` description no conversion runs). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.Prompt.from_raw_fail_description {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (d : T1)
    (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument)) (name_string : String)
    (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_description_into : coreconvertIntoT1StringInst.into d = fail e) :
    from_raw coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» (some d)
      arguments = fail e :=
  rmcp.model.prompt.Prompt.from_raw_fail_description coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst «name» d arguments name_string e h_name_into h_description_into

/--
info: 'Theorems.prompt.Prompt.from_raw_fail_description' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.from_raw_fail_description

/-- **Spec theorem for `rmcp::model::prompt::Prompt::with_title`** (P03)

`self` with `title := Some(title.into())`, every other field unchanged (lines 63–66); a previous
title is replaced (R3, recorded behaviour, decision PS2). Premise: caller code.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.Prompt.with_title
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.prompt.Prompt) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃ (result : model.prompt.Prompt) =>
      result = { self with title := some title_string } ⦄ :=
  rmcp.model.prompt.Prompt.with_title_spec coreconvertIntoT0StringInst self title title_string
    h_title_into

/--
info: 'Theorems.prompt.Prompt.with_title' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.with_title

/-- **P03 failure companion**: if the caller's conversion fails, `with_title` fails with the same
error (line 64, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.Prompt.with_title_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.prompt.Prompt) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e :=
  rmcp.model.prompt.Prompt.with_title_fail coreconvertIntoT0StringInst self title e h_title_into

/--
info: 'Theorems.prompt.Prompt.with_title_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.with_title_fail

/-- **Spec theorem for `rmcp::model::prompt::Prompt::with_icons`** (P04)

`self` with `icons := Some(icons)`, every other field unchanged (lines 68–71); a previous icon
list is replaced whole, not extended (R3, recorded behaviour, decision PS2). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.Prompt.with_icons
    (self : model.prompt.Prompt) (icons : alloc.vec.Vec model.Icon) :
    self.with_icons icons ⦃ (result : model.prompt.Prompt) =>
      result = { self with icons := some icons } ⦄ :=
  rmcp.model.prompt.Prompt.with_icons_spec self icons

/--
info: 'Theorems.prompt.Prompt.with_icons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.with_icons

/-- **Spec theorem for `rmcp::model::prompt::Prompt::with_meta`** (P05)

`self` with `meta := Some(meta)`, every other field unchanged (lines 73–76); a previous `_meta`
is replaced, not merged (R3, recorded behaviour, decision PS2). The drop of the replaced
`MetaObject` is not modelled (stated exception, see "Not covered"). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.Prompt.with_meta
    (self : model.prompt.Prompt) («meta» : model.meta.MetaObject) :
    self.with_meta «meta» ⦃ (result : model.prompt.Prompt) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.prompt.Prompt.with_meta_spec self «meta»

/--
info: 'Theorems.prompt.Prompt.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.with_meta

/-- **P02 = P01**: `Prompt::from_raw` and `Prompt::new` are the same `Result`, for every pair of
`Into` instances and every argument, failures included: both bodies (lines 53–60 and 38–45)
convert `name`, then map `description` with the caller's instance, and build the same struct (R1,
bug H38, decision PS2). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.Prompt.from_raw_eq_new {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0)
    (description : Option T1) (arguments : Option (alloc.vec.Vec model.prompt.PromptArgument)) :
    from_raw coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» description
        arguments =
      new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» description
        arguments :=
  rmcp.model.prompt.Prompt.from_raw_eq_new coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    «name» description arguments

/--
info: 'Theorems.prompt.Prompt.from_raw_eq_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.Prompt.from_raw_eq_new

end rmcp.model.prompt.Prompt

namespace rmcp.model.prompt.PromptArgument

/-! ## P06–P09: `PromptArgument` (upstream lines 93–117) -/

/-- **Spec theorem for `rmcp::model::prompt::PromptArgument::new`** (P06)

Exactly the struct of lines 95–100: `name` is the result of the caller's `into` conversion (line
96); `title`, `description` and `required` are `None` (lines 97–99; `required` is not
`Some(false)`: R2, bug H39, decision PS2). Premise: caller code.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptArgument.new
    {N : Type} (coreconvertIntoNStringInst : core.convert.Into N String)
    («name» : N) (name_string : String)
    (h_name_into : coreconvertIntoNStringInst.into «name» = ok name_string) :
    new coreconvertIntoNStringInst «name» ⦃ (result : model.prompt.PromptArgument) =>
      result =
        { «name» := name_string, title := none, description := none, required := none } ⦄ :=
  rmcp.model.prompt.PromptArgument.new_spec coreconvertIntoNStringInst «name» name_string
    h_name_into

/--
info: 'Theorems.prompt.PromptArgument.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptArgument.new

/-- **P06 failure companion**: if the caller's conversion fails, `new` fails with the same error
(line 96, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptArgument.new_fail
    {N : Type} (coreconvertIntoNStringInst : core.convert.Into N String)
    («name» : N) (e : Error) (h_name_into : coreconvertIntoNStringInst.into «name» = fail e) :
    new coreconvertIntoNStringInst «name» = fail e :=
  rmcp.model.prompt.PromptArgument.new_fail coreconvertIntoNStringInst «name» e h_name_into

/--
info: 'Theorems.prompt.PromptArgument.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptArgument.new_fail

/-- **Spec theorem for `rmcp::model::prompt::PromptArgument::with_title`** (P07)

`self` with `title := Some(title.into())`, every other field unchanged (lines 103–106); a
previous title is replaced (R3, recorded behaviour, decision PS2). Premise: caller code.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptArgument.with_title
    {T : Type} (coreconvertIntoTStringInst : core.convert.Into T String)
    (self : model.prompt.PromptArgument) (title : T) (title_string : String)
    (h_title_into : coreconvertIntoTStringInst.into title = ok title_string) :
    with_title coreconvertIntoTStringInst self title ⦃ (result : model.prompt.PromptArgument) =>
      result = { self with title := some title_string } ⦄ :=
  rmcp.model.prompt.PromptArgument.with_title_spec coreconvertIntoTStringInst self title
    title_string h_title_into

/--
info: 'Theorems.prompt.PromptArgument.with_title' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptArgument.with_title

/-- **P07 failure companion**: if the caller's conversion fails, `with_title` fails with the same
error (line 104, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptArgument.with_title_fail
    {T : Type} (coreconvertIntoTStringInst : core.convert.Into T String)
    (self : model.prompt.PromptArgument) (title : T) (e : Error)
    (h_title_into : coreconvertIntoTStringInst.into title = fail e) :
    with_title coreconvertIntoTStringInst self title = fail e :=
  rmcp.model.prompt.PromptArgument.with_title_fail coreconvertIntoTStringInst self title e
    h_title_into

/--
info: 'Theorems.prompt.PromptArgument.with_title_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptArgument.with_title_fail

/-- **Spec theorem for `rmcp::model::prompt::PromptArgument::with_description`** (P08)

`self` with `description := Some(description.into())`, every other field unchanged (lines
108–111); a previous description is replaced (R3, recorded behaviour, decision PS2). Premise:
caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptArgument.with_description {D : Type}
    (coreconvertIntoDStringInst : core.convert.Into D String)
    (self : model.prompt.PromptArgument) (description : D) (description_string : String)
    (h_description_into : coreconvertIntoDStringInst.into description = ok description_string) :
    with_description coreconvertIntoDStringInst self description ⦃
      (result : model.prompt.PromptArgument) =>
      result = { self with description := some description_string } ⦄ :=
  rmcp.model.prompt.PromptArgument.with_description_spec coreconvertIntoDStringInst self description
    description_string h_description_into

/--
info: 'Theorems.prompt.PromptArgument.with_description' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptArgument.with_description

/-- **P08 failure companion**: if the caller's conversion fails, `with_description` fails with
the same error (line 109, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptArgument.with_description_fail {D : Type}
    (coreconvertIntoDStringInst : core.convert.Into D String)
    (self : model.prompt.PromptArgument) (description : D) (e : Error)
    (h_description_into : coreconvertIntoDStringInst.into description = fail e) :
    with_description coreconvertIntoDStringInst self description = fail e :=
  rmcp.model.prompt.PromptArgument.with_description_fail coreconvertIntoDStringInst self description
    e h_description_into

/--
info: 'Theorems.prompt.PromptArgument.with_description_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptArgument.with_description_fail

/-- **Spec theorem for `rmcp::model::prompt::PromptArgument::with_required`** (P09)

`self` with `required := Some(required)`, every other field unchanged (lines 113–116); a previous
value is replaced (R3, recorded behaviour, decision PS2). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptArgument.with_required
    (self : model.prompt.PromptArgument) (required : Bool) :
    self.with_required required ⦃ (result : model.prompt.PromptArgument) =>
      result = { self with required := some required } ⦄ :=
  rmcp.model.prompt.PromptArgument.with_required_spec self required

/--
info: 'Theorems.prompt.PromptArgument.with_required' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptArgument.with_required

end rmcp.model.prompt.PromptArgument

namespace rmcp.model.prompt.PromptMessage

/-! ## P10–P14: `PromptMessage` (upstream lines 130–244, without `new_image`, `new_audio`) -/

/-- **Spec theorem for `rmcp::model::prompt::PromptMessage::new`** (P10)

Exactly `{ role, content }` (lines 131–133): the role and the block unchanged. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptMessage.new
    (role : model.Role) (content : model.content.ContentBlock) :
    new role content ⦃ (result : model.prompt.PromptMessage) =>
      result = { role, content } ⦄ :=
  rmcp.model.prompt.PromptMessage.new_spec role content

/--
info: 'Theorems.prompt.PromptMessage.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptMessage.new

/-- **Spec theorem for `rmcp::model::prompt::PromptMessage::new_text`** (P11)

The role unchanged and `ContentBlock::text(text)` (line 138), that is the `Text` block whose
`text` is the result of the caller's `into` conversion and whose `meta` and `annotations` are
`None` (B17, B01: `content.rs` lines 280–282, 38–44; R6, recorded behaviour, decision PS2).
Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptMessage.new_text
    {S : Type} (coreconvertIntoSStringInst : core.convert.Into S String)
    (role : model.Role) (text : S) (text_string : String)
    (h_text_into : coreconvertIntoSStringInst.into text = ok text_string) :
    new_text coreconvertIntoSStringInst role text ⦃ (result : model.prompt.PromptMessage) =>
      result =
        { role, content := .Text { text := text_string, «meta» := none, annotations := none } }
      ⦄ :=
  rmcp.model.prompt.PromptMessage.new_text_spec coreconvertIntoSStringInst role text text_string
    h_text_into

/--
info: 'Theorems.prompt.PromptMessage.new_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptMessage.new_text

/-- **P11 failure companion**: if the caller's conversion fails, `new_text` fails with the same
error (line 138, through B17 and B01 `content.rs` line 40, the only fallible step). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptMessage.new_text_fail
    {S : Type} (coreconvertIntoSStringInst : core.convert.Into S String)
    (role : model.Role) (text : S) (e : Error)
    (h_text_into : coreconvertIntoSStringInst.into text = fail e) :
    new_text coreconvertIntoSStringInst role text = fail e :=
  rmcp.model.prompt.PromptMessage.new_text_fail coreconvertIntoSStringInst role text e h_text_into

/--
info: 'Theorems.prompt.PromptMessage.new_text_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptMessage.new_text_fail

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
theorem _root_.Theorems.prompt.PromptMessage.new_resource
    (role : model.Role) (uri : String) (mime_type : Option String)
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
                «meta» := resource_meta, annotations } } ⦄ :=
  rmcp.model.prompt.PromptMessage.new_resource_spec role uri mime_type text resource_meta
    resource_content_meta annotations

/--
info: 'Theorems.prompt.PromptMessage.new_resource' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptMessage.new_resource

/-- **Spec theorem for `rmcp::model::prompt::PromptMessage::new_text_with_meta`** (P13)

The role unchanged and the `Text` block (lines 228–235) whose `text` is the result of the
caller's `into` conversion (line 231), whose `meta` is the argument `meta` (line 232) and whose
`annotations` are `None` (line 233; R6, recorded behaviour, decision PS2). Premise: caller
code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptMessage.new_text_with_meta {S : Type}
    (coreconvertIntoSStringInst : core.convert.Into S String) (role : model.Role) (text : S)
    («meta» : Option model.meta.MetaObject) (text_string : String)
    (h_text_into : coreconvertIntoSStringInst.into text = ok text_string) :
    new_text_with_meta coreconvertIntoSStringInst role text «meta» ⦃
      (result : model.prompt.PromptMessage) =>
      result = { role, content := .Text { text := text_string, «meta», annotations := none } }
      ⦄ :=
  rmcp.model.prompt.PromptMessage.new_text_with_meta_spec coreconvertIntoSStringInst role text
    «meta» text_string h_text_into

/--
info: 'Theorems.prompt.PromptMessage.new_text_with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptMessage.new_text_with_meta

/-- **P13 failure companion**: if the caller's conversion fails, `new_text_with_meta` fails with
the same error (line 231, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptMessage.new_text_with_meta_fail {S : Type}
    (coreconvertIntoSStringInst : core.convert.Into S String) (role : model.Role) (text : S)
    («meta» : Option model.meta.MetaObject) (e : Error)
    (h_text_into : coreconvertIntoSStringInst.into text = fail e) :
    new_text_with_meta coreconvertIntoSStringInst role text «meta» = fail e :=
  rmcp.model.prompt.PromptMessage.new_text_with_meta_fail coreconvertIntoSStringInst role text
    «meta» e h_text_into

/--
info: 'Theorems.prompt.PromptMessage.new_text_with_meta_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptMessage.new_text_with_meta_fail

/-- **Spec theorem for `rmcp::model::prompt::PromptMessage::new_resource_link`** (P14)

The role unchanged and the `ResourceLink` block of the resource unchanged (lines 238–243).
No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptMessage.new_resource_link
    (role : model.Role) (resource : model.resource.Resource) :
    new_resource_link role resource ⦃ (result : model.prompt.PromptMessage) =>
      result = { role, content := .ResourceLink resource } ⦄ :=
  rmcp.model.prompt.PromptMessage.new_resource_link_spec role resource

/--
info: 'Theorems.prompt.PromptMessage.new_resource_link' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptMessage.new_resource_link

/-- **P13 with `None` = P11**: `PromptMessage::new_text_with_meta(role, text, None)` and
`PromptMessage::new_text(role, text)` are the same `Result`, for every `Into` instance and
argument, failures included: both convert `text` once and build the `Text` block with `meta` and
`annotations` `None` (lines 228–235; line 138 with `content.rs` lines 38–44; R6, recorded
behaviour, decision PS2). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.prompt.PromptMessage.new_text_with_meta_none_eq_new_text {S : Type}
    (coreconvertIntoSStringInst : core.convert.Into S String) (role : model.Role) (text : S) :
    new_text_with_meta coreconvertIntoSStringInst role text none =
      new_text coreconvertIntoSStringInst role text :=
  rmcp.model.prompt.PromptMessage.new_text_with_meta_none_eq_new_text coreconvertIntoSStringInst
    role text

/--
info: 'Theorems.prompt.PromptMessage.new_text_with_meta_none_eq_new_text' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptMessage.new_text_with_meta_none_eq_new_text

/-- **P14 = P10 after B22**: `PromptMessage::new_resource_link(role, resource)` and
`PromptMessage::new(role, ContentBlock::resource_link(resource))` (`content.rs` lines 307–309)
are the same `Result`, for every argument (line 241). No premise. Placement: top-level, `Specs`
(B22 is top-level). -/
theorem _root_.Theorems.prompt.PromptMessage.new_resource_link_eq_new_contentBlock_resource_link
    (role : model.Role)
    (resource : model.resource.Resource) :
    new_resource_link role resource =
      (do
        let b ← model.content.ContentBlock.resource_link resource
        new role b) :=
  rmcp.model.prompt.PromptMessage.new_resource_link_eq_new_contentBlock_resource_link role resource

/--
info: 'Theorems.prompt.PromptMessage.new_resource_link_eq_new_contentBlock_resource_link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptMessage.new_resource_link_eq_new_contentBlock_resource_link

end rmcp.model.prompt.PromptMessage
