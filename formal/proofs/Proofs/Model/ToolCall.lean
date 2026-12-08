/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.External.WP
public import Proofs.External.String
public import Proofs.External.Base64Std
public import Proofs.External.Vec
public import Proofs.External.Json

@[expose] public section

/-!
# Spec theorems for the tool-call API of `model.rs` (D01–D11)

The `pub` functions of `model.rs` that build and read tool-call results and requests:
`CallToolResult` (D01 `Default`, D02 `success`, D03 `error`, D04 `structured`, D05
`structured_error`, D06 `with_meta`, D07 `into_typed<T>`) and `CallToolRequestParams` (D08 `new`,
D09 `with_arguments`, D10 `with_input_responses`, D11 `with_request_state`); the failure companions
of D04, D05, D07, D08 and D11, a corollary of D07, two concrete vectors of D04/D05 and seven
compositions. Statements as signed off on 2026-12-04 (decision DS1), 26 in all (all top-level when
signed off): 24 are restated in `formal/specs/Specs/Model.lean` (section "Tool-call API (D01–D11)"),
and the 2 that name D03 (`error_spec` and the composition `into_typed_error`, D07 ∘ D03; D03 is
called by another verified function since the `handler/server` cycle) in
`formal/proofs/Proofs/Internal/Model.lean` (decision HSS2). The theorem docstrings below are the
signed-off text, with the bug numbers of decision DS2 added (DR1: bug H54, DR3: bug H55, DR4: bug
H56; DR5, bug H57, concerns the Rust doc comment of `into_typed`). The definition they use is in
`formal/specs/Defs/ToolCall.lean` (`Defs.ToolCall.JsonTextFits`).

Proved by unfolding the translated bodies with the external models. D04 and D05 go through the
model of `prim::value_to_string` (`ExtModel.growString (ExtModel.jsonText value)`, rewritten by
`value_to_string_eq_ok` under (J) and `value_to_string_eq_fail` otherwise), B17
`ContentBlock::text` with the identity `Into<String>` and the one-element vector. D07 by cases on
`structured_content` and on the head of the content (`core.slice.Slice.first_vec_deref`,
`Proofs/External/Vec.lean`), with the `String` deref model (`exists_deref_eq_ok`, `deref_fail`);
the decoder outcomes `ExtModel.serdeJsonFromValue`, `ExtModel.serdeJsonFromStr` and the float text
`ExtModel.f64JsonText` are never opened. The two vectors compute the compact text by `simp`
(`ExtModel.jsonText_array`, `ExtModel.jsonText_object`, `Proofs/External/Json.lean`, and the
digits of `Nat.digitChar`) and discharge (J) by `decide +kernel` on the text's size with
`thousand_le_maxStringBytes`; the compositions with D04/D05 rewrite the successful call with
their spec theorems and use the corollary `into_typed_of_structured_content_eq_some`.

Source: "crates/rmcp/src/model.rs", upstream `7caec76`, lines 4227–4461 (per-target lines in
`formal/specs/Specs/Model.lean`, "Tool-call API (D01–D11)", "Source lines"). D04 and D05 through
hunk H1 and D07 through hunk T1 of translation patch 19 (with the functions `prim::value_to_string`
and `prim::null_value`, patched lines 3779–3785; patched copy
`.llbc/work/crates/rmcp/src/model.rs`); linkage `patch-19` for D04, D05 and D07, `ORIGINAL` for the
other eight targets (decision DD1). The per-function lines in the theorem docstrings are upstream
lines unless marked "patched". Bugs H54–H57, the recorded behaviours DR2, DR6–DR9, premises and
external models: see `formal/specs/Specs/Model.lean`, "Tool-call API (D01–D11)".
-/

open Aeneas Aeneas.Std Result
open rmcp

open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)
open Defs.ToolCall

/-! ## Rewrite lemmas -/

namespace Proofs.Model.ToolCall

/-- The model of `prim::value_to_string` (patch 19, hunk H1) under (J): the compact JSON text. -/
theorem value_to_string_eq_ok {value : serde_json.value.Value} (h : JsonTextFits value) :
    model.prim.value_to_string value = ok (ExtModel.jsonText value) := by
  unfold JsonTextFits at h
  simp only [model.prim.value_to_string, ExtModel.growString, h, ↓reduceIte]

/-- The model of `prim::value_to_string` (patch 19, hunk H1) without (J): the capacity-overflow
panic. -/
theorem value_to_string_eq_fail {value : serde_json.value.Value} (h : ¬ JsonTextFits value) :
    model.prim.value_to_string value = fail .panic := by
  unfold JsonTextFits at h
  simp only [model.prim.value_to_string, ExtModel.growString, h, ↓reduceIte]

end Proofs.Model.ToolCall

open Proofs.Model.ToolCall

/-! ## `CallToolResult` (upstream lines 4227–4392) -/

namespace rmcp.model.CallToolResult

/-- **Spec theorem for `rmcp::model::CallToolResult::default`** (D01, `Default`)

Exactly the struct of upstream lines 4228–4236: `result_type` `Some(ResultType::COMPLETE)`,
`content` empty (`Vec::new()`), `structured_content`, `is_error` and `meta` `None` (`is_error`
is `None`, not `Some(false)` as in `success`, DR6). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.CallToolResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE,
          content := alloc.vec.Vec.new model.content.ContentBlock, structured_content := none,
          is_error := none, «meta» := none } ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CallToolResult::success`** (D02)

Exactly the struct of upstream lines 4241–4249: `result_type` `Some(ResultType::COMPLETE)`,
`content` the argument unchanged (any blocks, also none), `structured_content` `None`, `is_error`
`Some(false)`, `meta` `None` (DR6). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem success_spec (content : alloc.vec.Vec model.content.ContentBlock) :
    success content ⦃ (result : model.CallToolResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, content, structured_content := none,
          is_error := some false, «meta» := none } ⦄ := by
  simp only [success, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CallToolResult::error`** (D03)

Exactly the struct of upstream lines 4299–4307: `result_type` `Some(ResultType::COMPLETE)`,
`content` the argument unchanged (any blocks, also none), `structured_content` `None`, `is_error`
`Some(true)`, `meta` `None` (DR6). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem error_spec (content : alloc.vec.Vec model.content.ContentBlock) :
    CallToolResult.error content ⦃ (result : model.CallToolResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, content, structured_content := none,
          is_error := some true, «meta» := none } ⦄ := by
  simp only [CallToolResult.error, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CallToolResult::structured`** (D04, patch 19)

The struct of upstream lines 4322–4330 (patched lines 4445–4455, hunk H1): `result_type`
`Some(ResultType::COMPLETE)`; `content` exactly one block, `ContentBlock::text` of
`value.to_string()`, i.e. `Text` of the `TextContent` with the compact JSON text
`ExtModel.jsonText value` and no `meta` or annotations (B17, B01; DR7; `serde_json` without the
features `preserve_order` and `arbitrary_precision`, as translated); `structured_content`
`Some(value)`, the argument itself; `is_error` `Some(false)`; `meta` `None`. The five fields
determine the result (a `Vec` is determined by its list). Premise (J), `JsonTextFits value`: the
text has at most `isize::MAX` bytes; `structured_fail` is the other case. Placement: top-level,
`Specs` (patch-19). -/
@[step]
theorem structured_spec (value : serde_json.value.Value) (h_fits : JsonTextFits value) :
    structured value ⦃ (result : model.CallToolResult) =>
      result.result_type = some model.ResultType.COMPLETE ∧
      result.content.val =
        [.Text { text := ExtModel.jsonText value, «meta» := none, annotations := none }] ∧
      result.structured_content = some value ∧
      result.is_error = some false ∧
      result.«meta» = none ⦄ := by
  simp only [structured, value_to_string_eq_ok h_fits, model.content.ContentBlock.text,
    model.content.TextContent.new, core.convert.IntoFrom.into,
    core.convert.FromSame.from, bind_ok, lift, WP.spec_ok, true_and, and_true]
  rfl

/-- **D04 failure companion**: if the compact JSON text of `value` has more than `isize::MAX`
UTF-8 bytes (not (J)), `structured` fails with `panic` (the capacity overflow of the text's
`String` in `value.to_string()`, line 4325; patched line 4450, `ExtModel.growString`). With
`structured_spec` this covers every input. Placement: top-level, `Specs` (patch-19). -/
theorem structured_fail (value : serde_json.value.Value) (h_big : ¬ JsonTextFits value) :
    structured value = fail .panic := by
  simp only [structured, value_to_string_eq_fail h_big, bind_fail]

/-- **Spec theorem for `rmcp::model::CallToolResult::structured_error`** (D05, patch 19)

The struct of upstream lines 4349–4357 (patched lines 4474–4484, hunk H1): as `structured`
(D04) with `is_error` `Some(true)`: `result_type` `Some(ResultType::COMPLETE)`; `content` exactly
one `Text` block with the compact JSON text `ExtModel.jsonText value` and no `meta` or
annotations (DR7; `serde_json` without the features `preserve_order` and `arbitrary_precision`,
as translated); `structured_content` `Some(value)`; `meta` `None`. The five fields determine
the result. Premise (J), `JsonTextFits value`; `structured_error_fail` is the other case.
Placement: top-level, `Specs` (patch-19). -/
@[step]
theorem structured_error_spec (value : serde_json.value.Value) (h_fits : JsonTextFits value) :
    structured_error value ⦃ (result : model.CallToolResult) =>
      result.result_type = some model.ResultType.COMPLETE ∧
      result.content.val =
        [.Text { text := ExtModel.jsonText value, «meta» := none, annotations := none }] ∧
      result.structured_content = some value ∧
      result.is_error = some true ∧
      result.«meta» = none ⦄ := by
  simp only [structured_error, value_to_string_eq_ok h_fits, model.content.ContentBlock.text,
    model.content.TextContent.new, core.convert.IntoFrom.into,
    core.convert.FromSame.from, bind_ok, lift, WP.spec_ok, true_and, and_true]
  rfl

/-- **D05 failure companion**: if the compact JSON text of `value` has more than `isize::MAX`
UTF-8 bytes (not (J)), `structured_error` fails with `panic` (line 4352; patched line 4479,
`ExtModel.growString`). With `structured_error_spec` this covers every input. Placement:
top-level, `Specs` (patch-19). -/
theorem structured_error_fail (value : serde_json.value.Value) (h_big : ¬ JsonTextFits value) :
    structured_error value = fail .panic := by
  simp only [structured_error, value_to_string_eq_fail h_big, bind_fail]

/-- **Spec theorem for `rmcp::model::CallToolResult::with_meta`** (D06)

`self` with `meta := meta`, every other field unchanged (upstream lines 4360–4363): `Some(m)`
replaces a previous meta, `None` clears it (DR8). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.CallToolResult) («meta» : Option model.meta.MetaObject) :
    with_meta self «meta» ⦃ (result : model.CallToolResult) =>
      result = { self with «meta» := «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CallToolResult::into_typed`** (D07, patch 19)

Which `serde_json` decoder is applied to what (upstream lines 4371–4391; patched lines
4498–4514, hunk T1, the same three cases in the same order), each an opaque outcome, unopened:
1. `structured_content` is `Some(v)`: `serde_json::from_value(v)`
   (`ExtModel.serdeJsonFromValue`), whatever the content (line 4376; also for `v = Null` or a `v`
   of the wrong shape: no fallback to the text, DR2);
2. otherwise, if the first content block (`self.content.first()`, line 4375) is `Text(t)`:
   `serde_json::from_str(&t.text)` (`ExtModel.serdeJsonFromStr` of the `Deserialize` instance
   that `DeserializeOwned` contains, on the UTF-8 bytes of `t.text`; lines 4377–4380, 4387–4388);
   later blocks are never read (DR1, bug H54);
3. otherwise (no block, or a non-text first block): `serde_json::from_value(Value::Null)` (line
   4390; patched `prim::null_value()`, DR4, bug H56).
`is_error`, `result_type` and `meta` are not read (DR3, bug H55). No statement relates the two
decoders or two of their outcomes. Premise (S): in case 2, `t.text` has at most `usize::MAX` UTF-8
bytes (Lean only: the `String` `Deref` model; every Rust `String` meets it); `into_typed_fail` is
the other case. Placement: top-level, `Specs` (patch-19). -/
@[step]
theorem into_typed_spec {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (self : model.CallToolResult)
    (h_text : ∀ t, self.structured_content = none →
      self.content.val.head? = some (.Text t) → UsizeFits t.text) :
    into_typed serde_coredeDeserializeOwnedInst self ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result =
        match self.structured_content, self.content.val.head? with
        | some value, _ => ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst value
        | none, some (.Text t) =>
          ExtModel.serdeJsonFromStr serde_coredeDeserializeOwnedInst.DeserializeInst
            (utf8Bytes t.text)
        | none, _ => ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst .Null ⦄ := by
  rcases self with ⟨rt, content, sc, ie, m⟩
  cases sc with
  | some v => simp only [into_typed, serde_json.value.from_value, WP.spec_ok]
  | none =>
    simp only at h_text ⊢
    unfold into_typed
    simp only [core.slice.Slice.first_vec_deref, bind_ok]
    rcases hc : content.val.head? with _ | b
    · simp only [model.prim.null_value, serde_json.value.from_value, bind_ok, WP.spec_ok]
    · cases b with
      | Text t =>
        obtain ⟨s, hs, hsv⟩ :=
          alloc.string.String.Insts.CoreOpsDerefDerefStr.exists_deref_eq_ok (h_text t trivial hc)
        simp only [model.content.ContentBlock.as_text, hs, serde_json.de.from_str, hsv, bind_ok,
          WP.spec_ok]
        rfl
      | _ =>
        simp only [model.content.ContentBlock.as_text, model.prim.null_value,
          serde_json.value.from_value, bind_ok, WP.spec_ok]

/-- **D07 failure companion (Lean only)**: if `structured_content` is `None`, the first content
block is `Text(t)` and `t.text` has more than `usize::MAX` UTF-8 bytes (not (S)), `into_typed`
fails with `maximumSizeExceeded` (the `String` `Deref` model: the deref coercion of `&text.text`
(line 4379) to `&str` in `serde_json::from_str(text)`, line 4388; patched line 4511). No Rust
`String` is that long. With `into_typed_spec` this covers every input. Placement: top-level,
`Specs` (patch-19). -/
theorem into_typed_fail {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (self : model.CallToolResult) (t : model.content.TextContent)
    (h_structured : self.structured_content = none)
    (h_first : self.content.val.head? = some (.Text t)) (h_big : ¬ UsizeFits t.text) :
    into_typed serde_coredeDeserializeOwnedInst self = fail .maximumSizeExceeded := by
  rcases self with ⟨rt, content, sc, ie, m⟩
  simp only at h_structured h_first
  subst h_structured
  unfold UsizeFits at h_big
  unfold into_typed
  simp only [core.slice.Slice.first_vec_deref, bind_ok, h_first,
    model.content.ContentBlock.as_text,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_fail t.text (Nat.lt_of_not_le h_big),
    bind_fail]

end rmcp.model.CallToolResult

/-! ## `CallToolRequestParams` (upstream lines 4432–4461) -/

namespace rmcp.model.CallToolRequestParams

/-- **Spec theorem for `rmcp::model::CallToolRequestParams::new`** (D08)

Exactly the struct of upstream lines 4434–4442: `name` the result of the caller's
`Into<Cow<'static, str>>` conversion (line 4437; borrowed or owned as the conversion returns it,
any text, the empty name included, DR8), `meta`, `arguments`, `input_responses` and
`request_state` `None`. Premise: the caller's conversion returns `name_cow` (caller code).
Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    («name» : T0) (name_cow : alloc.borrow.Cow Str String)
    (h_name_into : coreconvertIntoT0CowStaticStrStringInst.into «name» = ok name_cow) :
    new coreconvertIntoT0CowStaticStrStringInst «name» ⦃
      (result : model.CallToolRequestParams) =>
      result =
        { «meta» := none, «name» := name_cow, arguments := none, input_responses := none,
          request_state := none } ⦄ := by
  simp only [new, h_name_into, bind_ok, WP.spec_ok]

/-- **D08 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4437, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    («name» : T0) (e : Error)
    (h_name_into : coreconvertIntoT0CowStaticStrStringInst.into «name» = fail e) :
    new coreconvertIntoT0CowStaticStrStringInst «name» = fail e := by
  simp only [new, h_name_into, bind_fail]

/-- **Spec theorem for `rmcp::model::CallToolRequestParams::with_arguments`** (D09)

`self` with `arguments := Some(arguments)`, every other field unchanged (upstream lines
4445–4448; any map, an empty one gives `Some({})`; replaces a previous value, DR8). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_arguments_spec (self : model.CallToolRequestParams)
    (arguments : serde_json.map.Map String serde_json.value.Value) :
    with_arguments self arguments ⦃ (result : model.CallToolRequestParams) =>
      result = { self with arguments := some arguments } ⦄ := by
  simp only [with_arguments, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CallToolRequestParams::with_input_responses`** (D10)

`self` with `input_responses := Some(input_responses)`, every other field unchanged (upstream
lines 4451–4454; any map, `request_state` neither required nor touched, DR8). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_input_responses_spec (self : model.CallToolRequestParams)
    (input_responses :
      alloc.collections.btree.map.BTreeMap String serde_json.value.Value alloc.alloc.Global) :
    with_input_responses self input_responses ⦃ (result : model.CallToolRequestParams) =>
      result = { self with input_responses := some input_responses } ⦄ := by
  simp only [with_input_responses, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CallToolRequestParams::with_request_state`** (D11)

`self` with `request_state := Some(request_state.into())`, every other field unchanged (upstream
lines 4457–4460; any text, `input_responses` neither required nor touched, DR8). Premise: the
caller's conversion returns `request_state_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_request_state_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.CallToolRequestParams) (request_state : T0) (request_state_string : String)
    (h_request_state_into :
      coreconvertIntoT0StringInst.into request_state = ok request_state_string) :
    with_request_state coreconvertIntoT0StringInst self request_state ⦃
      (result : model.CallToolRequestParams) =>
      result = { self with request_state := some request_state_string } ⦄ := by
  simp only [with_request_state, h_request_state_into, bind_ok, WP.spec_ok]

/-- **D11 failure companion**: if the caller's conversion fails with `e`, `with_request_state`
fails with `e` (line 4458, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_request_state_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.CallToolRequestParams) (request_state : T0) (e : Error)
    (h_request_state_into : coreconvertIntoT0StringInst.into request_state = fail e) :
    with_request_state coreconvertIntoT0StringInst self request_state = fail e := by
  simp only [with_request_state, h_request_state_into, bind_fail]

end rmcp.model.CallToolRequestParams

/-! ## Corollary, vectors and compositions of the tool-call API (D01–D11) -/

namespace rmcp.model.CallToolResult

/-- **D07 with structured content (DR2)**: when `structured_content` is `Some(value)`,
`into_typed` returns `serde_json::from_value(value)` (`ExtModel.serdeJsonFromValue`, unopened),
whatever the content: the text blocks are never consulted, also for `value = Null` or a value of
the wrong shape (upstream line 4376; patched lines 4505–4507). No premise (the size premise (S)
of `into_typed_spec` only concerns the text case). A corollary of `into_typed_spec`. Placement:
top-level, `Specs` (patch-19). -/
theorem into_typed_of_structured_content_eq_some {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (self : model.CallToolResult) (value : serde_json.value.Value)
    (h_structured : self.structured_content = some value) :
    into_typed serde_coredeDeserializeOwnedInst self ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result = ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst value ⦄ := by
  rcases self with ⟨rt, content, sc, ie, m⟩
  simp only at h_structured
  subst h_structured
  simp only [into_typed, serde_json.value.from_value, WP.spec_ok]

/-- **D04 vector (DR7)**: `structured` of the value of
`json!({"b": 1, "a": [1, {"c": null}], "\n": "v"})` (the model's `entries` in ascending key byte
order `"\n"`, `"a"`, `"b"`, as the `BTreeMap` holds them for every Rust value) has the single text
block `{"\n":"v","a":[1,{"c":null}],"b":1}`: no whitespace, keys in the order of `entries`, the
newline of the key escaped as `\n` (upstream lines 4322–4330; patched 4445–4455; the vector of the
Rust test `d19_structured`), the value kept as structured content, `is_error` `Some(false)`. `items`
is the vector `[1, {"c": null}]`. No premise. Placement: top-level, `Specs` (patch-19). -/
theorem structured_nested_object (items : alloc.vec.Vec serde_json.value.Value)
    (h_items : items.val =
      [.Number (.posInt 1#u64), .Object ⟨[("c", .Null)]⟩]) :
    structured (.Object ⟨[("\n", .String "v"), ("a", .Array items),
        ("b", .Number (.posInt 1#u64))]⟩) ⦃ (result : model.CallToolResult) =>
      result.result_type = some model.ResultType.COMPLETE ∧
      result.content.val =
        [.Text
          { text := "{\"\\n\":\"v\",\"a\":[1,{\"c\":null}],\"b\":1}", «meta» := none,
            annotations := none }] ∧
      result.structured_content =
        some (.Object ⟨[("\n", .String "v"), ("a", .Array items),
          ("b", .Number (.posInt 1#u64))]⟩) ∧
      result.is_error = some false ∧
      result.«meta» = none ⦄ := by
  have hj : ExtModel.jsonText (.Object ⟨[("\n", .String "v"), ("a", .Array items),
        ("b", .Number (.posInt 1#u64))]⟩) =
      "{\"\\n\":\"v\",\"a\":[1,{\"c\":null}],\"b\":1}" := by
    simp only [ExtModel.jsonText_object, ExtModel.jsonMembers, ExtModel.jsonText_array, h_items]
    simp [ExtModel.jsonText, ExtModel.jsonMembers, ExtModel.jsonStringText,
      ExtModel.jsonEscapeChar, ExtModel.jsonNumberText, Nat.repr_of_lt, Nat.digitChar_eq_one.2 rfl]
  have hfits : JsonTextFits (.Object ⟨[("\n", .String "v"), ("a", .Array items),
        ("b", .Number (.posInt 1#u64))]⟩) := by
    unfold JsonTextFits
    rw [hj]
    exact le_trans (by decide +kernel) Proofs.External.Base64Std.thousand_le_maxStringBytes
  have h := structured_spec _ hfits
  rwa [hj] at h

/-- **D05 vector (DR7)**: `structured_error` of the string value
`"\n\t\r\u{8}\u{c}\u{0}\u{1f}\u{b}"` has the single text block
`"\n\t\r\b\f\u0000\u001f\u000b"` (the short escapes of `serde_json`'s `ESCAPE` table, and
`\u00` with two lower-case hexadecimal digits for the other controls; upstream lines 4349–4357;
patched 4474–4484; the vector of the Rust tests `d19_structured` and
`d19_external_models_json_text`), the value kept as structured content, `is_error` `Some(true)`.
No premise. Placement: top-level, `Specs` (patch-19). -/
theorem structured_error_control_chars :
    structured_error (.String "\n\t\r\x08\x0c\x00\x1f\x0b") ⦃ (result : model.CallToolResult) =>
      result.result_type = some model.ResultType.COMPLETE ∧
      result.content.val =
        [.Text
          { text := "\"\\n\\t\\r\\b\\f\\u0000\\u001f\\u000b\"", «meta» := none,
            annotations := none }] ∧
      result.structured_content = some (.String "\n\t\r\x08\x0c\x00\x1f\x0b") ∧
      result.is_error = some true ∧
      result.«meta» = none ⦄ := by
  have hj : ExtModel.jsonText (.String "\n\t\r\x08\x0c\x00\x1f\x0b") =
      "\"\\n\\t\\r\\b\\f\\u0000\\u001f\\u000b\"" := by
    simp [ExtModel.jsonText, ExtModel.jsonStringText, ExtModel.jsonEscapeChar,
      Nat.digitChar_eq_zero.2 rfl, Nat.digitChar_eq_one.2 rfl, Nat.digitChar_eq_b.2 rfl,
      Nat.digitChar_eq_f.2 rfl]
  have hfits : JsonTextFits (.String "\n\t\r\x08\x0c\x00\x1f\x0b") := by
    unfold JsonTextFits
    rw [hj]
    exact le_trans (by decide +kernel) Proofs.External.Base64Std.thousand_le_maxStringBytes
  have h := structured_error_spec _ hfits
  rwa [hj] at h

/-- **D04 then D07 (DR2)**: `CallToolResult::structured(value).into_typed()` is
`serde_json::from_value(value)` (`ExtModel.serdeJsonFromValue`, unopened): the structured content
is decoded, the text block that `structured` adds is never read (upstream lines 4322–4330,
4375–4376; patched 4445–4455, 4505–4507). Premise (J), `JsonTextFits value` (for `structured`).
Placement: top-level, `Specs` (patch-19). -/
theorem into_typed_structured {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (value : serde_json.value.Value) (h_fits : JsonTextFits value) :
    (do
      let r ← structured value
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result = ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst value ⦄ := by
  obtain ⟨r, hr, -, -, h3, -, -⟩ :=
    Proofs.External.WP.exists_ok_of_spec (structured_spec value h_fits)
  rw [hr, bind_ok]
  exact into_typed_of_structured_content_eq_some _ r value h3

/-- **D05 then D07 (DR3, bug H55)**: `CallToolResult::structured_error(value).into_typed()` is
`serde_json::from_value(value)`, the same outcome as for `structured(value)`: the error flag
`is_error: Some(true)` is not read (upstream lines 4349–4357, 4375–4376; patched 4474–4484,
4505–4507). Premise (J), `JsonTextFits value`. Placement: top-level, `Specs` (patch-19). -/
theorem into_typed_structured_error {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (value : serde_json.value.Value) (h_fits : JsonTextFits value) :
    (do
      let r ← structured_error value
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result = ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst value ⦄ := by
  obtain ⟨r, hr, -, -, h3, -, -⟩ :=
    Proofs.External.WP.exists_ok_of_spec (structured_error_spec value h_fits)
  rw [hr, bind_ok]
  exact into_typed_of_structured_content_eq_some _ r value h3

/-- **D02 then D07 (DR1, bug H54; DR4, bug H56)**: `CallToolResult::success(content).into_typed()`
is `serde_json::from_str` of the first block's text (`ExtModel.serdeJsonFromStr` on its UTF-8 bytes)
if the first block is `Text(t)`, and `serde_json::from_value(Value::Null)` if `content` is empty or
its first block is not text; later blocks are never read (upstream lines 4241–4249, 4375–4390;
patched 4508–4513). Premise (S) for `content`: a text first block has at most `usize::MAX` bytes
(Lean only). Placement: top-level, `Specs` (patch-19). -/
theorem into_typed_success {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (content : alloc.vec.Vec model.content.ContentBlock)
    (h_text : ∀ t, content.val.head? = some (.Text t) → UsizeFits t.text) :
    (do
      let r ← success content
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result =
        match content.val.head? with
        | some (.Text t) =>
          ExtModel.serdeJsonFromStr serde_coredeDeserializeOwnedInst.DeserializeInst
            (utf8Bytes t.text)
        | _ => ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst .Null ⦄ := by
  simp only [success, bind_ok]
  unfold into_typed
  simp only [core.slice.Slice.first_vec_deref, bind_ok]
  rcases hc : content.val.head? with _ | b
  · simp only [model.prim.null_value, serde_json.value.from_value, bind_ok, WP.spec_ok]
  · cases b with
    | Text t =>
      obtain ⟨s, hs, hsv⟩ :=
        alloc.string.String.Insts.CoreOpsDerefDerefStr.exists_deref_eq_ok (h_text t hc)
      simp only [model.content.ContentBlock.as_text, hs, serde_json.de.from_str, hsv, bind_ok,
        WP.spec_ok]
      rfl
    | _ =>
      simp only [model.content.ContentBlock.as_text, model.prim.null_value,
        serde_json.value.from_value, bind_ok, WP.spec_ok]

/-- **D03 then D07 (DR3, bug H55)**: `CallToolResult::error(content).into_typed()` is the same
outcome as for `success(content)`: `serde_json::from_str` of the first block's text if it is
`Text(t)`, else `serde_json::from_value(Value::Null)`; the error flag `is_error: Some(true)` is not
read (upstream lines 4299–4307, 4375–4390; patched 4508–4513). Premise (S) for `content`. Placement:
top-level, `Specs` (patch-19). -/
theorem into_typed_error {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (content : alloc.vec.Vec model.content.ContentBlock)
    (h_text : ∀ t, content.val.head? = some (.Text t) → UsizeFits t.text) :
    (do
      let r ← CallToolResult.error content
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result =
        match content.val.head? with
        | some (.Text t) =>
          ExtModel.serdeJsonFromStr serde_coredeDeserializeOwnedInst.DeserializeInst
            (utf8Bytes t.text)
        | _ => ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst .Null ⦄ := by
  simp only [CallToolResult.error, bind_ok]
  unfold into_typed
  simp only [core.slice.Slice.first_vec_deref, bind_ok]
  rcases hc : content.val.head? with _ | b
  · simp only [model.prim.null_value, serde_json.value.from_value, bind_ok, WP.spec_ok]
  · cases b with
    | Text t =>
      obtain ⟨s, hs, hsv⟩ :=
        alloc.string.String.Insts.CoreOpsDerefDerefStr.exists_deref_eq_ok (h_text t hc)
      simp only [model.content.ContentBlock.as_text, hs, serde_json.de.from_str, hsv, bind_ok,
        WP.spec_ok]
      rfl
    | _ =>
      simp only [model.content.ContentBlock.as_text, model.prim.null_value,
        serde_json.value.from_value, bind_ok, WP.spec_ok]

/-- **D01 then D07 (DR4, bug H56)**: `CallToolResult::default().into_typed()` is
`serde_json::from_value(Value::Null)`: no structured content and no block (upstream lines
4228–4236, 4390; patched 4513), so a `T` that accepts `null` decodes successfully. No premise.
Placement: top-level, `Specs` (patch-19). -/
theorem into_typed_default {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T) :
    (do
      let r ← Insts.CoreDefaultDefault.default
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result = ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst .Null ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, bind_ok]
  unfold into_typed
  simp only [core.slice.Slice.first_vec_deref, Proofs.External.WP.vec_new_val, List.head?_nil,
    bind_ok,
    model.prim.null_value, serde_json.value.from_value, WP.spec_ok]

/-- **D02 then D07, vector (DR1, bug H54)**: for the content `[Image(i), Text(t)]`,
`CallToolResult::success(content).into_typed()` is `serde_json::from_value(Value::Null)`: the
first block is not text, and the text block after it is never read (upstream line 4375; patched
lines 4508–4513; the case of the Rust test `d19_into_typed`). No premise (the text is not
borrowed). Placement: top-level, `Specs` (patch-19). -/
theorem into_typed_success_image_first {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (content : alloc.vec.Vec model.content.ContentBlock) (i : model.content.ImageContent)
    (t : model.content.TextContent) (h_content : content.val = [.Image i, .Text t]) :
    (do
      let r ← success content
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result = ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst .Null ⦄ := by
  simp only [success, bind_ok]
  unfold into_typed
  simp only [core.slice.Slice.first_vec_deref, h_content, List.head?_cons, bind_ok,
    model.content.ContentBlock.as_text, model.prim.null_value, serde_json.value.from_value,
    WP.spec_ok]

/-- **D02 then D07, vector (DR1, bug H54)**: for the content `[Text(t₁), Text(t₂)]`,
`CallToolResult::success(content).into_typed()` is `serde_json::from_str` of `t₁.text` only
(`ExtModel.serdeJsonFromStr` on its UTF-8 bytes); `t₂` is never read, whatever its size (upstream
line 4375; patched lines 4508–4512; the case of the Rust test `d19_into_typed`). Premise (S) for
`t₁`: at most `usize::MAX` bytes (Lean only). Placement: top-level, `Specs` (patch-19). -/
theorem into_typed_success_two_texts {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (content : alloc.vec.Vec model.content.ContentBlock) (t₁ t₂ : model.content.TextContent)
    (h_content : content.val = [.Text t₁, .Text t₂]) (h_fits : UsizeFits t₁.text) :
    (do
      let r ← success content
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result =
        ExtModel.serdeJsonFromStr serde_coredeDeserializeOwnedInst.DeserializeInst
          (utf8Bytes t₁.text) ⦄ := by
  obtain ⟨s, hs, hsv⟩ :=
    alloc.string.String.Insts.CoreOpsDerefDerefStr.exists_deref_eq_ok h_fits
  simp only [success, bind_ok]
  unfold into_typed
  simp only [core.slice.Slice.first_vec_deref, h_content, List.head?_cons, bind_ok,
    model.content.ContentBlock.as_text, hs, serde_json.de.from_str, hsv, WP.spec_ok]
  rfl

end rmcp.model.CallToolResult
