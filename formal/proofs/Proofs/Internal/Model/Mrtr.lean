/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Model.Mrtr

@[expose] public section

/-!
# Internal spec file for `mrtr.rs` (the intermediate V01, V02, V05, V06 and V11)

The public API of `mrtr.rs` that `formal/specs/` states is its **top-level** public functions
only: those that no other verified function calls (`formal/specs/Specs/Model/Mrtr.lean`). V11
`InputRequiredResult::new` (upstream lines 294–301, `pub`) is called by V12
`from_input_requests` (line 305) and V13 `from_request_state` (line 310), so it is an
**intermediate public function**; this file holds its spec theorem and the two compositions that
mention it. Since the human decision of 2026-12-08 (placement of the `handler/server` cycle: move
all; precedents MHD8, MHD9, MHD9a), the `From` impls V01 (`CallToolResult` into
`CallToolResponse`, called by HS06, HS10 and HS15), V02 (`InputRequiredResult` into
`CallToolResponse`, called by HS07), V05 (`GetPromptResult` into `GetPromptResponse`, called by
HS11 and HS13) and V06 (`InputRequiredResult` into `GetPromptResponse`, called by HS12) are
intermediate as well: their four restatements and the four compositions that mention them
(`ServerResult.from_callToolResponse_from_callToolResult`,
`…from_callToolResponse_from_inputRequiredResult`, `…from_getPromptResponse_from_getPromptResult`,
`…from_getPromptResponse_from_inputRequiredResult`) moved here from
`formal/specs/Specs/Model/Mrtr.lean` unchanged, so their docstrings still read "Placement:
top-level, `Specs`" as signed off.

| ID | Function | Statement | Guarantee | Premises | Class |
|---|---|---|---|---|---|
| V01 | `From<CallToolResult> for CallToolResponse` | `CallToolResponse.Insts.CoreConvertFromCallToolResult.from_spec` | `Complete r` | none | intermediate |
| V02 | `From<InputRequiredResult> for CallToolResponse` | `CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from_spec` | `InputRequired r` | none | intermediate |
| V05 | `From<GetPromptResult> for GetPromptResponse` | `GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from_spec` | `Complete r` | none | intermediate |
| V06 | `From<InputRequiredResult> for GetPromptResponse` | `GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from_spec` | `InputRequired r` | none | intermediate |
| V11 | `InputRequiredResult::new` | `InputRequiredResult.new_spec` | exactly the struct: `result_type` `INPUT_REQUIRED`, both options unchanged, `meta` `None` (R1, bug H40; R2, bug H41; R5) | none | intermediate |
| V12 = V11 | `from_input_requests(m)` vs `new(Some(m), None)` | `InputRequiredResult.from_input_requests_eq_new` | the same `Result` (definitional) | none | internal composition |
| V13 = V11 ∘ `into` | `from_request_state(s)` vs `new(None, Some(s.into()))` | `InputRequiredResult.from_request_state_eq_new` | the same `Result`, for every instance and argument, a diverging conversion included (definitional) | none | internal composition |
| V03 ∘ V01 | `ServerResult::from(CallToolResponse::from(r))` | `ServerResult.from_callToolResponse_from_callToolResult` | `ok (CallToolResult r)` | none | internal composition |
| V03 ∘ V02 | idem, `InputRequiredResult` | `ServerResult.from_callToolResponse_from_inputRequiredResult` | `ok (InputRequiredResult r)` (R6) | none | internal composition |
| V07 ∘ V05 | `ServerResult::from(GetPromptResponse::from(r))` | `ServerResult.from_getPromptResponse_from_getPromptResult` | `ok (GetPromptResult r)` | none | internal composition |
| V07 ∘ V06 | idem, `InputRequiredResult` | `ServerResult.from_getPromptResponse_from_inputRequiredResult` | `ok (InputRequiredResult r)` (R6) | none | internal composition |

Their text, IDs, proofs and sign-off (spec owner, 2026-12-01, decision VS1) are those of the
signed-off statements; only their place differs. The premise keys, the external models, the
exceptions not covered, the bugs and recorded behaviours, the Rust tests, the translated
configuration, line citations and linkage are as stated in `formal/specs/Specs/Model/Mrtr.lean`
("Premises", "External models used", "Not covered", "Bugs and recorded behaviours (decision
VS2)", "Rust tests", "Provenance"). V01, V02, V05, V06 and V11–V13 are translated from the
unmodified source (`ORIGINAL`). The moved restatements keep their names
(`Theorems.mrtr.CallToolResponse.…`, `Theorems.mrtr.GetPromptResponse.…`,
`Theorems.mrtr.ServerResult.…`) and are proved in `formal/proofs/Proofs/Model/Mrtr.lean`.

## Provenance

*Proofs.* Each statement is restated as the theorem `Theorems.mrtr.InputRequiredResult.<name>`
(`new` for `new_spec`), proved by `rmcp.model.mrtr.InputRequiredResult.<statement>` in
`formal/proofs/Proofs/Model/Mrtr.lean`, and followed by the assumptions its proof depends on,
checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace of the
draft (`theorem _root_.Theorems.…`), so that the statement text is unchanged.

*External models used:* none beyond the caller's `Into` instance, which `from_request_state_eq_new`
quantifies over. No statement reaches a native-code assumption.
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statement; theorem named in full

namespace rmcp.model.mrtr

/-! ## V01, V02: `CallToolResponse` (upstream lines 102–141) -/

/-- **Spec theorem for `<rmcp::model::mrtr::CallToolResponse as From<CallToolResult>>::from`**
(V01)

Exactly `CallToolResponse::Complete(result)` (line 117), the payload unchanged (its `result_type`
not checked, R7). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from
    (result : model.CallToolResult) :
    rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from result ⦃
      (response : model.mrtr.CallToolResponse) =>
      response = .Complete result ⦄ :=
  rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from_spec result

/--
info: 'Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from

/-- **Spec theorem for
`<rmcp::model::mrtr::CallToolResponse as From<InputRequiredResult>>::from`** (V02)

Exactly `CallToolResponse::InputRequired(result)` (line 123), the payload unchanged (R7). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from
    (result : model.mrtr.InputRequiredResult) :
    rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from result ⦃
      (response : model.mrtr.CallToolResponse) =>
      response = .InputRequired result ⦄ :=
  rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from_spec result

/--
info: 'Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from

/-! ## V05, V06: `GetPromptResponse` (upstream lines 143–163) -/

/-- **Spec theorem for `<rmcp::model::mrtr::GetPromptResponse as From<GetPromptResult>>::from`**
(V05)

Exactly `GetPromptResponse::Complete(result)` (line 155), the payload unchanged (R7). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from
    (result : model.GetPromptResult) :
    rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from result ⦃
      (response : model.mrtr.GetPromptResponse) =>
      response = .Complete result ⦄ :=
  rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from_spec result

/--
info: 'Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from

/-- **Spec theorem for
`<rmcp::model::mrtr::GetPromptResponse as From<InputRequiredResult>>::from`** (V06)

Exactly `GetPromptResponse::InputRequired(result)` (line 161), the payload unchanged (R7). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from
    (result : model.mrtr.InputRequiredResult) :
    rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from result ⦃
      (response : model.mrtr.GetPromptResponse) =>
      response = .InputRequired result ⦄ :=
  rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from_spec result

/--
info: 'Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from

/-! ## V11–V14: `InputRequiredResult` (upstream lines 292–318) -/

/-- **Spec theorem for `rmcp::model::mrtr::InputRequiredResult::new`** (V11)

Exactly the struct of lines 295–300: `result_type` is `ResultType::INPUT_REQUIRED` (line 296,
`model.rs` line 1034, R5); `input_requests` and `request_state` are the arguments unchanged (lines
297, 298), with no check that one of them is `Some` (R1, bug H40: `new(None, None)` violates
the invariant of lines 210–211 that `Deserialize` enforces, lines 277–281; R2, bug H41: the doc,
line 293, says "both"); `meta` is `None` (line 299). No premise. Placement: called by V12
(line 305) and V13 (line 310), intermediate, `Internal`. -/
theorem _root_.Theorems.mrtr.InputRequiredResult.new
    (input_requests : Option (alloc.collections.btree.map.BTreeMap String
      model.mrtr.InputRequest alloc.alloc.Global))
    (request_state : Option String) :
    rmcp.model.mrtr.InputRequiredResult.new input_requests request_state ⦃
      (result : model.mrtr.InputRequiredResult) =>
      result =
        { result_type := model.ResultType.INPUT_REQUIRED, input_requests, request_state,
          «meta» := none } ⦄ :=
  rmcp.model.mrtr.InputRequiredResult.new_spec input_requests request_state

/--
info: 'Theorems.mrtr.InputRequiredResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.InputRequiredResult.new

/-- **V12 = V11**: `InputRequiredResult::from_input_requests(m)` and
`InputRequiredResult::new(Some(m), None)` are the same `Result` (line 305). Definitional: the
right-hand side is the translated body of `from_input_requests`, so it holds by `rfl`; it is kept
as the call-graph link from V12 to V11 (the role of `Prompt.from_raw_eq_new` for `prompt.rs`). No
premise. Placement: mentions the intermediate V11, `Internal`. -/
theorem _root_.Theorems.mrtr.InputRequiredResult.from_input_requests_eq_new
    (input_requests : alloc.collections.btree.map.BTreeMap String model.mrtr.InputRequest
      alloc.alloc.Global) :
    rmcp.model.mrtr.InputRequiredResult.from_input_requests input_requests =
      rmcp.model.mrtr.InputRequiredResult.new (some input_requests) none :=
  rmcp.model.mrtr.InputRequiredResult.from_input_requests_eq_new input_requests

/--
info: 'Theorems.mrtr.InputRequiredResult.from_input_requests_eq_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.InputRequiredResult.from_input_requests_eq_new

/-- **V13 = V11 after `into`**: `InputRequiredResult::from_request_state(s)` and
`InputRequiredResult::new(None, Some(s.into()))` are the same `Result`, for every `Into` instance
and argument, failures included (line 310). Definitional: the right-hand side is the translated
body of `from_request_state`, so it holds by `rfl`; it is kept as the call-graph link from V13 to
V11 (the role of `Prompt.from_raw_eq_new` for `prompt.rs`). It is the only statement that covers a
diverging conversion (`into` returning `div`): `from_request_state_spec` assumes `ok` and
`from_request_state_fail` assumes `fail`. No premise. Placement: mentions the intermediate V11,
`Internal`. -/
theorem _root_.Theorems.mrtr.InputRequiredResult.from_request_state_eq_new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (request_state : T0) :
    rmcp.model.mrtr.InputRequiredResult.from_request_state coreconvertIntoT0StringInst
      request_state =
      (do
        let s ← coreconvertIntoT0StringInst.into request_state
        rmcp.model.mrtr.InputRequiredResult.new none (some s)) :=
  rmcp.model.mrtr.InputRequiredResult.from_request_state_eq_new coreconvertIntoT0StringInst
    request_state

/--
info: 'Theorems.mrtr.InputRequiredResult.from_request_state_eq_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.InputRequiredResult.from_request_state_eq_new

end rmcp.model.mrtr

namespace rmcp.model.ServerResult

/-! ### Compositions: wrapping, then converting to `ServerResult` -/

/-- **V03 after V01**: `ServerResult::from(CallToolResponse::from(r))` for a `CallToolResult` is
`ok (ServerResult::CallToolResult r)` (lines 117, 130). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_callToolResponse_from_callToolResult
    (r : model.CallToolResult) :
    (do
      let c ← rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from c) =
      ok (.CallToolResult r) :=
  rmcp.model.ServerResult.from_callToolResponse_from_callToolResult r

/--
info: 'Theorems.mrtr.ServerResult.from_callToolResponse_from_callToolResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_callToolResponse_from_callToolResult

/-- **V03 after V02**: `ServerResult::from(CallToolResponse::from(r))` for an
`InputRequiredResult` is `ok (ServerResult::InputRequiredResult r)` (lines 123, 131); the same
value as through V06/V07 and V09/V10 (R6). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_callToolResponse_from_inputRequiredResult
    (r : model.mrtr.InputRequiredResult) :
    (do
      let c ← rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from c) =
      ok (.InputRequiredResult r) :=
  rmcp.model.ServerResult.from_callToolResponse_from_inputRequiredResult r

/--
info: 'Theorems.mrtr.ServerResult.from_callToolResponse_from_inputRequiredResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_callToolResponse_from_inputRequiredResult

/-- **V07 after V05**: `ServerResult::from(GetPromptResponse::from(r))` for a `GetPromptResult`
is `ok (ServerResult::GetPromptResult r)` (lines 155, 168). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_getPromptResponse_from_getPromptResult
    (r : model.GetPromptResult) :
    (do
      let g ← rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from g) =
      ok (.GetPromptResult r) :=
  rmcp.model.ServerResult.from_getPromptResponse_from_getPromptResult r

/--
info: 'Theorems.mrtr.ServerResult.from_getPromptResponse_from_getPromptResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_getPromptResponse_from_getPromptResult

/-- **V07 after V06**: `ServerResult::from(GetPromptResponse::from(r))` for an
`InputRequiredResult` is `ok (ServerResult::InputRequiredResult r)` (lines 161, 169); the same
value as through V02/V03 and V09/V10 (R6). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_getPromptResponse_from_inputRequiredResult
    (r : model.mrtr.InputRequiredResult) :
    (do
      let g ← rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from g) =
      ok (.InputRequiredResult r) :=
  rmcp.model.ServerResult.from_getPromptResponse_from_inputRequiredResult r

/--
info: 'Theorems.mrtr.ServerResult.from_getPromptResponse_from_inputRequiredResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_getPromptResponse_from_inputRequiredResult

end rmcp.model.ServerResult
