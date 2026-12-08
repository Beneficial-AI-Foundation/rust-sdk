/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs

@[expose] public section

/-!
# Spec theorems for the MRTR model (V01–V14)

The ten `From` impls of the three MRTR outcome enums (V01–V10: `CallToolResponse`,
`GetPromptResponse`, `ReadResourceResponse` from their payloads, and `ServerResult` from each
response) and the constructors and builder of `InputRequiredResult` (V11 `new`, V12
`from_input_requests`, V13 `from_request_state`, V14 `with_meta`), with the failure companion of V13
and nine compositions. Statements as signed off on 2026-12-01 (decision VS1); the 13 top-level ones
(21 when signed off) are restated in `formal/specs/Specs/Model/Mrtr.lean`, the 11 that mention an
intermediate function in `formal/proofs/Proofs/Internal/Model/Mrtr.lean`: the three that mention V11
(`InputRequiredResult.new_spec`, `from_input_requests_eq_new`, `from_request_state_eq_new`) and,
since the `handler/server` cycle (decision HSS2), the statements of V01, V02, V05, V06, which
another verified function calls, with the four `ServerResult` compositions that mention them. Proved
by unfolding the translated bodies with `simp`: V03, V07, V10 by cases on the response; V13 and its
failure companion with the caller-code hypothesis and `bind_ok`, `bind_fail`; the compositions with
`bind_ok`; `from_input_requests_eq_new` and `from_request_state_eq_new` by `rfl` (the right-hand
sides are the translated bodies). The global `model.ResultType.INPUT_REQUIRED` is `@[irreducible]`
and is never unfolded: the statements use it by name.

Source: "crates/rmcp/src/model/mrtr.rs", lines 115–205 and 292–318 at upstream `7caec76`, all
targets from the unmodified source (`ORIGINAL`). The per-function lines in the theorem docstrings
are upstream lines. Bugs H40, H41, H42 (all of low severity) and the recorded behaviours R3–R7
(decision VS2): see `formal/specs/Specs/Model/Mrtr.lean`, "Bugs and recorded behaviours (decision
VS2)".
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace rmcp.model.mrtr

/-! ## V01, V02, V04: `CallToolResponse` (upstream lines 102–141) -/

/-- **Spec theorem for `<rmcp::model::mrtr::CallToolResponse as From<CallToolResult>>::from`**
(V01)

Exactly `CallToolResponse::Complete(result)` (line 117), the payload unchanged (its `result_type`
not checked, R7). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem CallToolResponse.Insts.CoreConvertFromCallToolResult.from_spec
    (result : model.CallToolResult) :
    rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from result ⦃
      (response : model.mrtr.CallToolResponse) =>
      response = .Complete result ⦄ := by
  simp only [rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from, WP.spec_ok]

/-- **Spec theorem for
`<rmcp::model::mrtr::CallToolResponse as From<InputRequiredResult>>::from`** (V02)

Exactly `CallToolResponse::InputRequired(result)` (line 123), the payload unchanged (R7). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from_spec
    (result : model.mrtr.InputRequiredResult) :
    rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from result ⦃
      (response : model.mrtr.CallToolResponse) =>
      response = .InputRequired result ⦄ := by
  simp only [rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from,
    WP.spec_ok]

/-- **Spec theorem for `<rmcp::model::mrtr::CallToolResponse as From<CreateTaskResult>>::from`**
(V04)

Exactly `CallToolResponse::Task(result)` (line 139), the payload unchanged (its `result_type`
need not be `"task"`, R7). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from_spec
    (result : model.task.CreateTaskResult) :
    rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from result ⦃
      (response : model.mrtr.CallToolResponse) =>
      response = .Task result ⦄ := by
  simp only [rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from,
    WP.spec_ok]

/-! ## V05, V06: `GetPromptResponse` (upstream lines 143–163) -/

/-- **Spec theorem for `<rmcp::model::mrtr::GetPromptResponse as From<GetPromptResult>>::from`**
(V05)

Exactly `GetPromptResponse::Complete(result)` (line 155), the payload unchanged (R7). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from_spec
    (result : model.GetPromptResult) :
    rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from result ⦃
      (response : model.mrtr.GetPromptResponse) =>
      response = .Complete result ⦄ := by
  simp only [rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from,
    WP.spec_ok]

/-- **Spec theorem for
`<rmcp::model::mrtr::GetPromptResponse as From<InputRequiredResult>>::from`** (V06)

Exactly `GetPromptResponse::InputRequired(result)` (line 161), the payload unchanged (R7). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from_spec
    (result : model.mrtr.InputRequiredResult) :
    rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from result ⦃
      (response : model.mrtr.GetPromptResponse) =>
      response = .InputRequired result ⦄ := by
  simp only [rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from,
    WP.spec_ok]

/-! ## V08, V09: `ReadResourceResponse` (upstream lines 174–194) -/

/-- **Spec theorem for
`<rmcp::model::mrtr::ReadResourceResponse as From<ReadResourceResult>>::from`** (V08)

Exactly `ReadResourceResponse::Complete(result)` (line 186), the payload unchanged (R7). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from_spec
    (result : model.ReadResourceResult) :
    rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from result ⦃
      (response : model.mrtr.ReadResourceResponse) =>
      response = .Complete result ⦄ := by
  simp only [rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from,
    WP.spec_ok]

/-- **Spec theorem for
`<rmcp::model::mrtr::ReadResourceResponse as From<InputRequiredResult>>::from`** (V09)

Exactly `ReadResourceResponse::InputRequired(result)` (line 192), the payload unchanged (R7). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from_spec
    (result : model.mrtr.InputRequiredResult) :
    rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from result ⦃
      (response : model.mrtr.ReadResourceResponse) =>
      response = .InputRequired result ⦄ := by
  simp only [rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from,
    WP.spec_ok]

/-! ## V11–V14: `InputRequiredResult` (upstream lines 292–318) -/

/-- **Spec theorem for `rmcp::model::mrtr::InputRequiredResult::new`** (V11)

Exactly the struct of lines 295–300: `result_type` is `ResultType::INPUT_REQUIRED` (line 296,
`model.rs` line 1034, R5); `input_requests` and `request_state` are the arguments unchanged (lines
297, 298), with no check that one of them is `Some` (R1, bug H40: `new(None, None)` violates
the invariant of lines 210–211 that `Deserialize` enforces, lines 277–281; R2, bug H41: the doc,
line 293, says "both"); `meta` is `None` (line 299). No premise. Placement: called by V12
(line 305) and V13 (line 310), intermediate, `Internal`. -/
@[step]
theorem InputRequiredResult.new_spec
    (input_requests : Option (alloc.collections.btree.map.BTreeMap String
      model.mrtr.InputRequest alloc.alloc.Global))
    (request_state : Option String) :
    rmcp.model.mrtr.InputRequiredResult.new input_requests request_state ⦃
      (result : model.mrtr.InputRequiredResult) =>
      result =
        { result_type := model.ResultType.INPUT_REQUIRED, input_requests, request_state,
          «meta» := none } ⦄ := by
  simp only [rmcp.model.mrtr.InputRequiredResult.new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::mrtr::InputRequiredResult::from_input_requests`** (V12)

Exactly the struct `new(Some(input_requests), None)` builds (line 305, through lines 295–300):
`result_type` `INPUT_REQUIRED` (R5), `input_requests` `Some` of the map unchanged (keys
unchecked, R3; an empty map included, which the crate's own client rejects, R8, bug H42),
`request_state` and `meta` `None`. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem InputRequiredResult.from_input_requests_spec
    (input_requests : alloc.collections.btree.map.BTreeMap String model.mrtr.InputRequest
      alloc.alloc.Global) :
    rmcp.model.mrtr.InputRequiredResult.from_input_requests input_requests ⦃
      (result : model.mrtr.InputRequiredResult) =>
      result =
        { result_type := model.ResultType.INPUT_REQUIRED, input_requests := some input_requests,
          request_state := none, «meta» := none } ⦄ := by
  simp only [rmcp.model.mrtr.InputRequiredResult.from_input_requests,
    rmcp.model.mrtr.InputRequiredResult.new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::mrtr::InputRequiredResult::from_request_state`** (V13)

Exactly the struct `new(None, Some(request_state.into()))` builds (line 310, through lines
295–300): `result_type` `INPUT_REQUIRED` (R5), `input_requests` `None`, `request_state` `Some` of
the result of the caller's `into` conversion (the empty string included, R3), `meta` `None`.
Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem InputRequiredResult.from_request_state_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (request_state : T0)
    (request_state_string : String)
    (h_request_state_into :
      coreconvertIntoT0StringInst.into request_state = ok request_state_string) :
    rmcp.model.mrtr.InputRequiredResult.from_request_state coreconvertIntoT0StringInst
      request_state ⦃ (result : model.mrtr.InputRequiredResult) =>
      result =
        { result_type := model.ResultType.INPUT_REQUIRED, input_requests := none,
          request_state := some request_state_string, «meta» := none } ⦄ := by
  simp only [rmcp.model.mrtr.InputRequiredResult.from_request_state, h_request_state_into, bind_ok,
    rmcp.model.mrtr.InputRequiredResult.new, WP.spec_ok]

/-- **V13 failure companion**: if the caller's conversion fails, `from_request_state` fails with
the same error (line 310: the conversion is the only fallible step and runs before `new`).
Placement: top-level, `Specs`. -/
theorem InputRequiredResult.from_request_state_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (request_state : T0) (e : Error)
    (h_request_state_into : coreconvertIntoT0StringInst.into request_state = fail e) :
    rmcp.model.mrtr.InputRequiredResult.from_request_state coreconvertIntoT0StringInst
      request_state = fail e := by
  simp only [rmcp.model.mrtr.InputRequiredResult.from_request_state, h_request_state_into,
    bind_fail]

/-- **Spec theorem for `rmcp::model::mrtr::InputRequiredResult::with_meta`** (V14)

`self` with `meta := Some(meta)`, every other field unchanged, `result_type` included (lines
314–317; R5); a previous `_meta` is replaced whole, not merged (R4). The drop of the replaced
`_meta` (line 315), which may overflow the stack on deep nesting, is a stated exception, not
modelled (see "Not covered"). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem InputRequiredResult.with_meta_spec (self : model.mrtr.InputRequiredResult)
    («meta» : model.meta.MetaObject) :
    rmcp.model.mrtr.InputRequiredResult.with_meta self «meta» ⦃
      (result : model.mrtr.InputRequiredResult) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [rmcp.model.mrtr.InputRequiredResult.with_meta, WP.spec_ok]

/-- **V12 = V11**: `InputRequiredResult::from_input_requests(m)` and
`InputRequiredResult::new(Some(m), None)` are the same `Result` (line 305). Definitional: the
right-hand side is the translated body of `from_input_requests`, so it holds by `rfl`; it is kept
as the call-graph link from V12 to V11 (the role of `Prompt.from_raw_eq_new` for `prompt.rs`). No
premise. Placement: mentions the intermediate V11, `Internal`. -/
theorem InputRequiredResult.from_input_requests_eq_new
    (input_requests : alloc.collections.btree.map.BTreeMap String model.mrtr.InputRequest
      alloc.alloc.Global) :
    rmcp.model.mrtr.InputRequiredResult.from_input_requests input_requests =
      rmcp.model.mrtr.InputRequiredResult.new (some input_requests) none := by
  rfl

/-- **V13 = V11 after `into`**: `InputRequiredResult::from_request_state(s)` and
`InputRequiredResult::new(None, Some(s.into()))` are the same `Result`, for every `Into` instance
and argument, failures included (line 310). Definitional: the right-hand side is the translated
body of `from_request_state`, so it holds by `rfl`; it is kept as the call-graph link from V13 to
V11 (the role of `Prompt.from_raw_eq_new` for `prompt.rs`). It is the only statement that covers a
diverging conversion (`into` returning `div`): `from_request_state_spec` assumes `ok` and
`from_request_state_fail` assumes `fail`. No premise. Placement: mentions the intermediate V11,
`Internal`. -/
theorem InputRequiredResult.from_request_state_eq_new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (request_state : T0) :
    rmcp.model.mrtr.InputRequiredResult.from_request_state coreconvertIntoT0StringInst
      request_state =
      (do
        let s ← coreconvertIntoT0StringInst.into request_state
        rmcp.model.mrtr.InputRequiredResult.new none (some s)) := by
  rfl

end rmcp.model.mrtr

namespace rmcp.model.ServerResult

/-! ## V03, V07, V10: the three `From<…Response> for ServerResult` (upstream lines 127–135,
165–172, 196–205) -/

/-- **Spec theorem for `<rmcp::model::ServerResult as From<CallToolResponse>>::from`** (V03)

One arm per variant (lines 129–133): `Complete(r)` gives `ServerResult::CallToolResult(r)` (line
130), `InputRequired(r)` gives `ServerResult::InputRequiredResult(r)` (line 131), `Task(r)` gives
`ServerResult::CreateTaskResult(r)` (line 132); the payload unchanged (R7). The `InputRequired`
arm gives the same value as in V07 and V10 (R6). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreConvertFromCallToolResponse.from_spec
    (response : model.mrtr.CallToolResponse) :
    rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from response ⦃
      (result : model.ServerResult) =>
      result =
        match response with
        | .Complete r => .CallToolResult r
        | .InputRequired r => .InputRequiredResult r
        | .Task r => .CreateTaskResult r ⦄ := by
  cases response <;> simp only [Insts.CoreConvertFromCallToolResponse.from, WP.spec_ok]

/-- **Spec theorem for `<rmcp::model::ServerResult as From<GetPromptResponse>>::from`** (V07)

One arm per variant (lines 167–170): `Complete(r)` gives `ServerResult::GetPromptResult(r)` (line
168), `InputRequired(r)` gives `ServerResult::InputRequiredResult(r)` (line 169); the payload
unchanged (R7). The `InputRequired` arm gives the same value as in V03 and V10 (R6). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreConvertFromGetPromptResponse.from_spec
    (response : model.mrtr.GetPromptResponse) :
    rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from response ⦃
      (result : model.ServerResult) =>
      result =
        match response with
        | .Complete r => .GetPromptResult r
        | .InputRequired r => .InputRequiredResult r ⦄ := by
  cases response <;> simp only [Insts.CoreConvertFromGetPromptResponse.from, WP.spec_ok]

/-- **Spec theorem for `<rmcp::model::ServerResult as From<ReadResourceResponse>>::from`** (V10)

One arm per variant (lines 198–203): `Complete(r)` gives `ServerResult::ReadResourceResult(r)`
(line 199), `InputRequired(r)` gives `ServerResult::InputRequiredResult(r)` (lines 200–202); the
payload unchanged (R7). The `InputRequired` arm gives the same value as in V03 and V07 (R6). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreConvertFromReadResourceResponse.from_spec
    (response : model.mrtr.ReadResourceResponse) :
    rmcp.model.ServerResult.Insts.CoreConvertFromReadResourceResponse.from response ⦃
      (result : model.ServerResult) =>
      result =
        match response with
        | .Complete r => .ReadResourceResult r
        | .InputRequired r => .InputRequiredResult r ⦄ := by
  cases response <;> simp only [Insts.CoreConvertFromReadResourceResponse.from, WP.spec_ok]

/-! ### Compositions: wrapping, then converting to `ServerResult` -/

/-- **V03 after V01**: `ServerResult::from(CallToolResponse::from(r))` for a `CallToolResult` is
`ok (ServerResult::CallToolResult r)` (lines 117, 130). No premise. Placement: top-level,
`Specs`. -/
theorem from_callToolResponse_from_callToolResult (r : model.CallToolResult) :
    (do
      let c ← rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from c) =
      ok (.CallToolResult r) := by
  simp only [rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from, bind_ok,
    rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from]

/-- **V03 after V02**: `ServerResult::from(CallToolResponse::from(r))` for an
`InputRequiredResult` is `ok (ServerResult::InputRequiredResult r)` (lines 123, 131); the same
value as through V06/V07 and V09/V10 (R6). No premise. Placement: top-level, `Specs`. -/
theorem from_callToolResponse_from_inputRequiredResult (r : model.mrtr.InputRequiredResult) :
    (do
      let c ← rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from c) =
      ok (.InputRequiredResult r) := by
  simp only [rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from,
    bind_ok, rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from]

/-- **V03 after V04**: `ServerResult::from(CallToolResponse::from(r))` for a `CreateTaskResult`
is `ok (ServerResult::CreateTaskResult r)` (lines 139, 132). No premise. Placement: top-level,
`Specs`. -/
theorem from_callToolResponse_from_createTaskResult (r : model.task.CreateTaskResult) :
    (do
      let c ← rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from c) =
      ok (.CreateTaskResult r) := by
  simp only [rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from, bind_ok,
    rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from]

/-- **V07 after V05**: `ServerResult::from(GetPromptResponse::from(r))` for a `GetPromptResult`
is `ok (ServerResult::GetPromptResult r)` (lines 155, 168). No premise. Placement: top-level,
`Specs`. -/
theorem from_getPromptResponse_from_getPromptResult (r : model.GetPromptResult) :
    (do
      let g ← rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from g) =
      ok (.GetPromptResult r) := by
  simp only [rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from, bind_ok,
    rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from]

/-- **V07 after V06**: `ServerResult::from(GetPromptResponse::from(r))` for an
`InputRequiredResult` is `ok (ServerResult::InputRequiredResult r)` (lines 161, 169); the same
value as through V02/V03 and V09/V10 (R6). No premise. Placement: top-level, `Specs`. -/
theorem from_getPromptResponse_from_inputRequiredResult (r : model.mrtr.InputRequiredResult) :
    (do
      let g ← rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from g) =
      ok (.InputRequiredResult r) := by
  simp only [rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from,
    bind_ok, rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from]

/-- **V10 after V08**: `ServerResult::from(ReadResourceResponse::from(r))` for a
`ReadResourceResult` is `ok (ServerResult::ReadResourceResult r)` (lines 186, 199). No premise.
Placement: top-level, `Specs`. -/
theorem from_readResourceResponse_from_readResourceResult (r : model.ReadResourceResult) :
    (do
      let x ← rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromReadResourceResponse.from x) =
      ok (.ReadResourceResult r) := by
  simp only [rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from,
    bind_ok, rmcp.model.ServerResult.Insts.CoreConvertFromReadResourceResponse.from]

/-- **V10 after V09**: `ServerResult::from(ReadResourceResponse::from(r))` for an
`InputRequiredResult` is `ok (ServerResult::InputRequiredResult r)` (lines 192, 200–202); the
same value as through V02/V03 and V06/V07 (R6). No premise. Placement: top-level, `Specs`. -/
theorem from_readResourceResponse_from_inputRequiredResult (r : model.mrtr.InputRequiredResult) :
    (do
      let x ← rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromReadResourceResponse.from x) =
      ok (.InputRequiredResult r) := by
  simp only [rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from,
    bind_ok, rmcp.model.ServerResult.Insts.CoreConvertFromReadResourceResponse.from]

end rmcp.model.ServerResult
