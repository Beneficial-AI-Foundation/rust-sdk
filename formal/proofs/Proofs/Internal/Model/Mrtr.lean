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
# Internal spec file for `mrtr.rs` (the intermediate `InputRequiredResult::new`)

The public API of `mrtr.rs` that `formal/specs/` states is its **top-level** public functions
only: those that no other verified function calls (`formal/specs/Specs/Model/Mrtr.lean`). V11
`InputRequiredResult::new` (upstream lines 294–301, `pub`) is called by V12
`from_input_requests` (line 305) and V13 `from_request_state` (line 310), so it is an
**intermediate public function**; this file holds its spec theorem and the two compositions that
mention it.

| ID | Function | Statement | Guarantee | Premises | Class |
|---|---|---|---|---|---|
| V11 | `InputRequiredResult::new` | `InputRequiredResult.new_spec` | exactly the struct: `result_type` `INPUT_REQUIRED`, both options unchanged, `meta` `None` (R1, bug H40; R2, bug H41; R5) | none | intermediate |
| V12 = V11 | `from_input_requests(m)` vs `new(Some(m), None)` | `InputRequiredResult.from_input_requests_eq_new` | the same `Result` (definitional) | none | internal composition |
| V13 = V11 ∘ `into` | `from_request_state(s)` vs `new(None, Some(s.into()))` | `InputRequiredResult.from_request_state_eq_new` | the same `Result`, for every instance and argument, a diverging conversion included (definitional) | none | internal composition |

Their text, IDs, proofs and sign-off (spec owner, 2026-12-01, decision VS1) are those of the
signed-off statements; only their place differs. The premise keys, the external models, the
exceptions not covered, the bugs and recorded behaviours, the Rust tests, the translated
configuration, line citations and linkage are as stated in `formal/specs/Specs/Model/Mrtr.lean`
("Premises", "External models used", "Not covered", "Bugs and recorded behaviours (decision
VS2)", "Rust tests", "Provenance"). V11–V13 are translated from the unmodified source
(`ORIGINAL`).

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

