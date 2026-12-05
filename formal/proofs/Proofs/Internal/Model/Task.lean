/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Defs.Task
public import Proofs.Model.Task.DetailedTask
public import Proofs.Model.Task.Results

@[expose] public section

/-!
# Internal spec file for `task.rs` (intermediate functions and the private wire)

The public API of `task.rs` that `formal/specs/` states is its **top-level** public functions only:
those that no other verified function calls (`formal/specs/Specs/Model/Task.lean`). This file holds
the rest of the verified Tasks API statements (Q01–Q16): the **intermediate public functions**,
`pub` in upstream rmcp but called by a top-level one, the trait impls of the **private**
`DetailedTaskWire` (upstream line 189, `struct DetailedTaskWire` without `pub`; outside the module
`model::task` neither impl is callable; lead decision 2026-11-29, private-function rule), and the
compositions and corollaries that mention them. Since the second half of `model.rs` (decision MHD8,
2026-12-05) Q14 `TaskAckResult::new` (called by MH35 `ServerResult::task_ack`) and Q15
`ResultType::is_complete` (called by MH36 `ServerResult::strip_result_type_for_legacy_peer` and MH37
`ServerResult::fill_missing_cache_hints` through their closures) are intermediate as well: their
statements and the compositions Q12+Q15 and Q14+Q15 moved here unchanged from
`formal/specs/Specs/Model/Task.lean`, with no new sign-off. The moved Q14 and Q15 docstrings still
read "top-level", as signed off (see the comment at each statement), and the labels S4 and S5 of the
compositions Q12+Q15 and Q14+Q15 come only from the table below, not from their docstrings.

| ID | Function | Class | Called by | File |
|---|---|---|---|---|
| Q05 | `TaskPayload::status` | intermediate | Q06 | Internal |
| Q08 | `From<DetailedTask> for DetailedTaskWire` | private type | the `Serialize` impl of `DetailedTask` (not a target) | Internal |
| Q09 | `TryFrom<DetailedTaskWire> for DetailedTask` | private type | the `Deserialize` impl of `DetailedTask` (not a target) | Internal |
| Q13 | `Default for TaskAckResult` | intermediate | Q14 | Internal |
| Q14 | `TaskAckResult::new` | intermediate | MH35 (decision MHD8) | Internal |
| Q15 | `ResultType::is_complete` | intermediate | MH36, MH37 (decision MHD8) | Internal |

One row per theorem below; the theorem is `Theorems.task.<Statement>` without `_spec`
(`Theorems.model.ResultType.is_complete` for Q15, a function of `model.rs`).

| ID | Function | Statement | Guarantee | Premises | Class |
|---|---|---|---|---|---|
| Q05 | `TaskPayload::status` | `TaskPayload.status_spec` | `payloadStatus self` (the variant's status) | none | intermediate (Q06) |
| Q08 | `From<DetailedTask> for DetailedTaskWire` | `DetailedTaskWire…from_spec` | task copied; the payload in its own field, the other fields `None` (all three for `Working`/`Cancelled`) (S1) | none | internal (private type) |
| Q09 | `TryFrom<DetailedTaskWire> for DetailedTask` | `DetailedTask…try_from_spec` | by status: `Ok` with the payload of the status's field, else `Err` of the exact message; `Ok` iff `HasStatusField` (S2) | none | internal (private type) |
| Q13 | `Default for TaskAckResult` | `TaskAckResult…default_spec` | `{COMPLETE, None}`, text `"complete"` (S5) | none | intermediate (Q14) |
| Q08+Q09 | `from`, then `try_from` | `DetailedTask.try_from_from` | `Ok value` if status and payload agree; otherwise by `value.task.status`: `Ok` with the empty payload (`Working`/`Cancelled`, task unchanged) or `Err` of the missing-field message (S1) | none | internal composition |
| Q08+Q09 | `from`, then `try_from` | `DetailedTask.try_from_from_eq_ok_iff` | `Ok value` iff `value.task.status = payloadStatus value.payload` | none | internal corollary (of `try_from_from`) |
| Q06+Q08+Q09 | `new`, `from`, `try_from` | `DetailedTask.try_from_from_new` | `Ok (new task payload)` | none | internal composition |
| Q09 | `try_from` | `DetailedTask.try_from_task_status_eq_payloadStatus` | every `Ok value` has `value.task.status = payloadStatus value.payload` | none | internal corollary (of Q09) |
| Q09+Q08 | `try_from`, then `from` | `DetailedTask.from_try_from` | on `Ok`: `keepStatusField wire`; equal to `wire` iff `OtherFieldsNone wire` (S2) | none | internal composition |
| Q14 | `TaskAckResult::new` | `TaskAckResult.new_spec` | as Q13 (S5) | none | intermediate (MH35) |
| Q15 | `ResultType::is_complete` | `ResultType.is_complete_spec` | `true` iff the `Cow`'s bytes are `"complete"` (borrowed or owned) | none | intermediate (MH36, MH37) |
| Q12+Q15 | `GetTaskResult::new`, then `is_complete` | `GetTaskResult.is_complete_result_type_new` | `true` (S4) | none | internal composition (mentions Q15) |
| Q14+Q15 | `TaskAckResult::new`, then `is_complete` | `TaskAckResult.is_complete_result_type_new` | `true` (S5) | none | internal composition (mentions Q14, Q15) |

So 6 targets, 5 compositions and 2 corollaries: 13 statements (9 until decision MHD8, which added
Q14, Q15, Q12+Q15 and Q14+Q15). Their text, IDs, proofs and sign-off (spec owner, 2026-11-29,
decision QS1) are those of the signed-off statements; only their place differs. The premise keys,
the opaque payloads, the exceptions not covered, the Rust tests, the translated configuration, line
citations and linkage are as stated in `formal/specs/Specs/Model/Task.lean` ("Premises", "Not
covered", "Rust tests", "Provenance"). No statement here has a premise. The definitions
`InputRequests`, `payloadInputRequests`, `payloadResult`, `payloadError`, the three
`missing…Message`, `HasStatusField`, `OtherFieldsNone` and `keepStatusField`, used only here, are in
`formal/proofs/Proofs/Defs/Task.lean` (decision XS3).

**What the statements promise.** Only Q09 returns a Rust `Result`; its statement covers `Ok` and
each of the three `Err` cases in the order of the Rust `match` (upstream lines 221–239: `Working`,
`Cancelled`, `InputRequired`, `Completed`, `Failed`; `Working` and `Cancelled` read no field, each
of the last three arms checks one field). Every postcondition of a `_spec` theorem and of the
compositions determines the result, with three qualifications: `from_try_from` speaks only of an
`Ok` result of `try_from` (its `Err` case is `try_from_spec`), and the corollaries
`try_from_from_eq_ok_iff` and `try_from_task_status_eq_payloadStatus` state a consequence of
`try_from_from` and `try_from_spec`, not the whole result. Q09's messages need no size or UTF-8
premise (the `task::prim` models are exact `ok` of a literal, `trusted/Rmcp/FunsExternal.lean`), and
Q15 none (the model of `PartialEq<&str> for Cow<str>` is total).

## Bugs and recorded behaviours S1, S2, S4, S5 (decision QS2; internal statements)

As stated in `formal/specs/Specs/Model/Task.lean` ("Bugs and recorded behaviours (decision QS2)"):
S1 is bug **H24** and S5 is bug **H25**, both of low severity; S2 is a recorded behaviour, not a
bug; S4 concerns serde and is not covered. The theorem docstrings keep the labels. Here: **S1** (bug
H24) in `DetailedTaskWire…from_spec`, `DetailedTask.try_from_from` and its corollary
`try_from_from_eq_ok_iff`, and in the other direction `try_from_task_status_eq_payloadStatus`;
**S2** (recorded behaviour) in `DetailedTask…try_from_spec` and `DetailedTask.from_try_from`; **S4**
(serde, not covered) in the composition `GetTaskResult.is_complete_result_type_new`; **S5** (bug
H25) in `TaskAckResult…default_spec`, `TaskAckResult.new_spec` and the composition
`TaskAckResult.is_complete_result_type_new`.

## Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.task.<Type>.<function>`
(`Theorems.model.ResultType.is_complete` for Q15; compositions and corollaries keep the name of
their statement), proved by its spec theorem in
`formal/proofs/Proofs/Model/Task/{DetailedTask,Results}.lean`, and followed by the assumptions its
proof depends on, checked by `#print axioms` under `#guard_msgs`. The restatements of functions stay
in the namespace of the function (`theorem _root_.Theorems.…`), so that the statement text is
unchanged.

*External models used* (`trusted/Rmcp/FunsExternal.lean`, section "`task.rs` Tasks API", all exact):
`Option::ok_or_else` and the three `task::prim` messages (Q09 and its compositions), and
`PartialEq<&str>` of `Cow<str>` (Q15 and its two compositions). No statement reaches a native-code
assumption.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Task
open rmcp

/-! ## Q05: `TaskPayload::status` (upstream lines 143–154) -/

namespace rmcp.model.task.TaskPayload

/-- **Spec theorem for `rmcp::model::task::TaskPayload::status`** (Q05, intermediate: called by
Q06)

The status of the variant, `Defs.Task.payloadStatus self` (upstream lines 145–153). No
premise. -/
theorem _root_.Theorems.task.TaskPayload.status (self : model.task.TaskPayload) :
    status self ⦃ (result : model.task.TaskStatus) =>
      result = payloadStatus self ⦄ :=
  rmcp.model.task.TaskPayload.status_spec self

/--
info: 'Theorems.task.TaskPayload.status' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.TaskPayload.status

end rmcp.model.task.TaskPayload

/-! ## Q08: `From<DetailedTask> for DetailedTaskWire` (upstream lines 200–216) -/

namespace rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask

/-- **Spec theorem for `<DetailedTaskWire as From<DetailedTask>>::from`** (Q08, internal:
`DetailedTaskWire` is private)

The task copied unchanged (its status included, whether or not it agrees with the payload, S1),
and the payload in its own wire field: `inputRequests` for `InputRequired`, `result` for
`Completed`, `error` for `Failed`, every other field `None` (`Working` and `Cancelled` set none;
upstream lines 202–214). No premise. -/
theorem _root_.Theorems.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from
    (value : model.task.DetailedTask) :
    rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from value ⦃
      (result : model.task.DetailedTaskWire) =>
      result =
        { task := value.task,
          input_requests := payloadInputRequests value.payload,
          result := payloadResult value.payload,
          error := payloadError value.payload } ⦄ :=
  rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from_spec value

/--
info: 'Theorems.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from

end rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask

/-! ## Q09: `TryFrom<DetailedTaskWire> for DetailedTask` (upstream lines 218–245; in the patched
copy `try_from` is lines 223–243, with the `prim::missing_*` calls of hunk T1 at lines 230, 233,
236) -/

namespace rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString

/-- **Spec theorem for `<DetailedTask as TryFrom<DetailedTaskWire>>::try_from`** (Q09, internal:
`DetailedTaskWire` is private)

By the wire's status, in the order of the Rust `match` (upstream lines 221–239; patched copy
lines 224–238, the `match`; generated `Source:` 223–243):
* `working` (line 222) and `cancelled` (line 223): `Ok` with that payload and no field read;
* `input_required` (lines 224–228): `Ok` with `InputRequired { input_requests }` if
  `inputRequests` is present, else `Err` of `missingInputRequestsMessage` (line 226);
* `completed` (lines 229–233): `Ok` with `Completed { result }` if `result` is present, else
  `Err` of `missingResultMessage` (line 231);
* `failed` (lines 234–238): `Ok` with `Failed { error }` if `error` is present, else `Err` of
  `missingErrorMessage` (line 237).

The task of an `Ok` result is `wire.task` unchanged (lines 240–243), so its status agrees with its
payload. The fields the status does not read are dropped without an error (S2). Summary clause: `Ok`
exactly when `HasStatusField wire`; it follows from the first conjunct. The messages are byte-exact
(`Defs.Task`, from the Rust literals). No premise. -/
theorem _root_.Theorems.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from
    (wire : model.task.DetailedTaskWire) :
    rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from wire ⦃
      (result : core.result.Result model.task.DetailedTask String) =>
      (match wire.task.status with
        | .Working => result = .Ok { task := wire.task, payload := .Working }
        | .Cancelled => result = .Ok { task := wire.task, payload := .Cancelled }
        | .InputRequired =>
          match wire.input_requests with
          | some input_requests =>
            result = .Ok { task := wire.task, payload := .InputRequired input_requests }
          | none => result = .Err missingInputRequestsMessage
        | .Completed =>
          match wire.result with
          | some r => result = .Ok { task := wire.task, payload := .Completed r }
          | none => result = .Err missingResultMessage
        | .Failed =>
          match wire.error with
          | some error => result = .Ok { task := wire.task, payload := .Failed error }
          | none => result = .Err missingErrorMessage) ∧
      ((∃ value, result = .Ok value) ↔ HasStatusField wire) ⦄ :=
  rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from_spec wire

/--
info: 'Theorems.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from

end rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString

/-! ## Q13: `Default for TaskAckResult` (upstream lines 417–424) -/

namespace rmcp.model.task.TaskAckResult.Insts.CoreDefaultDefault

/-- **Spec theorem for `<TaskAckResult as Default>::default`** (Q13, intermediate: called by Q14)

`{ result_type: ResultType::COMPLETE, meta: None }` (upstream lines 418–423), the text of the
result type `"complete"` (`model.rs` line 1033). No premise. -/
theorem _root_.Theorems.task.TaskAckResult.Insts.CoreDefaultDefault.default :
    default ⦃ (result : model.task.TaskAckResult) =>
      result = { result_type := model.ResultType.COMPLETE, «meta» := none } ∧
      resultTypeBytes result.result_type = utf8Bytes resultTypeComplete ⦄ :=
  rmcp.model.task.TaskAckResult.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.task.TaskAckResult.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.TaskAckResult.Insts.CoreDefaultDefault.default

end rmcp.model.task.TaskAckResult.Insts.CoreDefaultDefault

/-! ## Q14: `TaskAckResult::new` (upstream lines 426–430) -/

namespace rmcp.model.task.TaskAckResult

-- Moved here unchanged from `formal/specs/Specs/Model/Task.lean` (decision MHD8); the signed-off
-- docstring's "top-level" predates the move.
/-- **Spec theorem for `rmcp::model::task::TaskAckResult::new`** (Q14, top-level)

`Self::default()` (upstream lines 427–429): `{ result_type: ResultType::COMPLETE, meta: None }`,
the text of the result type `"complete"`. No premise. -/
theorem _root_.Theorems.task.TaskAckResult.new :
    new ⦃ (result : model.task.TaskAckResult) =>
      result = { result_type := model.ResultType.COMPLETE, «meta» := none } ∧
      resultTypeBytes result.result_type = utf8Bytes resultTypeComplete ⦄ :=
  rmcp.model.task.TaskAckResult.new_spec

/--
info: 'Theorems.task.TaskAckResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.TaskAckResult.new

end rmcp.model.task.TaskAckResult

/-! ## Q15: `ResultType::is_complete` (`model.rs` lines 1047–1050) -/

namespace rmcp.model.ResultType

-- Moved here unchanged from `formal/specs/Specs/Model/Task.lean` (decision MHD8); the signed-off
-- docstring's "top-level" predates the move.
/-- **Spec theorem for `rmcp::model::ResultType::is_complete`** (Q15, top-level)

`true` exactly when the bytes of the `str` the `Cow` dereferences to (borrowed, or the owned
`String`'s UTF-8) are those of `"complete"` (`model.rs` lines 1048–1050: `self.0 == "complete"`).
No premise. -/
theorem _root_.Theorems.model.ResultType.is_complete (self : model.ResultType) :
    is_complete self ⦃ (result : Bool) =>
      (result = true ↔ resultTypeBytes self = utf8Bytes resultTypeComplete) ⦄ :=
  rmcp.model.ResultType.is_complete_spec self

/--
info: 'Theorems.model.ResultType.is_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ResultType.is_complete

end rmcp.model.ResultType

/-! ## Compositions with the private wire conversions (internal) -/

/-- **Q08 + Q09 (round trip)**: converting a `DetailedTask` to the wire and back (upstream lines
200–245). If `value.task.status` agrees with the payload, the result is `Ok value`. Otherwise
(possible since the fields are public, S1) the wire Q08 produced carries no field of the status
(the payload's field is not the status's), so by `value.task.status`: `working` and `cancelled`
give `Ok` with that empty payload and `value.task` unchanged (the payload is lost), and
`input_required`, `completed`, `failed` give `Err` of the missing-field message (lines 226, 231,
237). The result is determined in every case. No premise. -/
theorem Theorems.task.DetailedTask.try_from_from (value : model.task.DetailedTask) :
    (do
      let wire ← rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from value
      rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from
        wire) ⦃ (result : core.result.Result model.task.DetailedTask String) =>
      (value.task.status = payloadStatus value.payload → result = .Ok value) ∧
      (value.task.status ≠ payloadStatus value.payload →
        result =
          match value.task.status with
          | .Working => .Ok { task := value.task, payload := .Working }
          | .Cancelled => .Ok { task := value.task, payload := .Cancelled }
          | .InputRequired => .Err missingInputRequestsMessage
          | .Completed => .Err missingResultMessage
          | .Failed => .Err missingErrorMessage) ⦄ :=
  rmcp.model.task.DetailedTask.try_from_from value

/--
info: 'Theorems.task.DetailedTask.try_from_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.DetailedTask.try_from_from

/-- **Q08 + Q09 (round trip, corollary of `try_from_from`)**: converting a `DetailedTask` to the
wire and back returns `Ok value` exactly when `value.task.status` agrees with the payload (S1).
No premise. -/
theorem Theorems.task.DetailedTask.try_from_from_eq_ok_iff (value : model.task.DetailedTask) :
    (do
      let wire ← rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from value
      rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from
        wire) ⦃ (result : core.result.Result model.task.DetailedTask String) =>
      (result = .Ok value ↔ value.task.status = payloadStatus value.payload) ⦄ :=
  rmcp.model.task.DetailedTask.try_from_from_eq_ok_iff value

/--
info: 'Theorems.task.DetailedTask.try_from_from_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.DetailedTask.try_from_from_eq_ok_iff

/-- **Q09 corollary**: every `Ok` result of `try_from` agrees with its payload: its task is
`wire.task` and its payload is built from `wire.task.status` (upstream lines 221–243). So the
`DetailedTask` values `TryFrom` produces satisfy the doc invariant of line 166. The serde
`Deserialize` (lines 255–256) returns only `try_from`'s `Ok` values; not verified. No
premise. -/
theorem Theorems.task.DetailedTask.try_from_task_status_eq_payloadStatus
    (wire : model.task.DetailedTaskWire) :
    rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from wire ⦃
      (r : core.result.Result model.task.DetailedTask String) =>
      ∀ value, r = .Ok value → value.task.status = payloadStatus value.payload ⦄ :=
  rmcp.model.task.DetailedTask.try_from_task_status_eq_payloadStatus wire

/--
info: 'Theorems.task.DetailedTask.try_from_task_status_eq_payloadStatus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.DetailedTask.try_from_task_status_eq_payloadStatus

/-- **Q06 + Q08 + Q09**: a `DetailedTask` built by `new` survives the wire conversion:
`try_from(from(new(task, payload))) = Ok(new(task, payload))` (upstream lines 174–177, 200–245;
the JSON round trip of the unit tests `detailed_task_completed_roundtrip` and
`detailed_task_failed_roundtrip` goes through these two conversions). No premise. -/
theorem Theorems.task.DetailedTask.try_from_from_new (task : model.task.Task)
    (payload : model.task.TaskPayload) :
    rmcp.model.task.DetailedTask.new task payload ⦃ (value : model.task.DetailedTask) =>
      (do
        let wire ← rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from value
        rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from
          wire) ⦃ (result : core.result.Result model.task.DetailedTask String) =>
        result = .Ok value ⦄ ⦄ :=
  rmcp.model.task.DetailedTask.try_from_from_new task payload

/--
info: 'Theorems.task.DetailedTask.try_from_from_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.DetailedTask.try_from_from_new

/-- **Q09 + Q08 (lossy direction)**: if `try_from(wire)` is `Ok(value)`, then `from(value)` is
`keepStatusField wire`: the task and the status's own field kept, the other payload fields `None`
(S2). So `from(try_from(wire)) = wire` exactly when `OtherFieldsNone wire`. Summary clause:
follows from the first conjunct (`result = keepStatusField wire`) and `keepStatusField w = w ↔
OtherFieldsNone w`. Says nothing when
`try_from` returns `Err` (that case is `try_from_spec`). No premise. -/
theorem Theorems.task.DetailedTask.from_try_from (wire : model.task.DetailedTaskWire) :
    rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from wire ⦃
      (r : core.result.Result model.task.DetailedTask String) =>
      ∀ value, r = .Ok value →
        rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from value ⦃
          (result : model.task.DetailedTaskWire) =>
          result = keepStatusField wire ∧ (result = wire ↔ OtherFieldsNone wire) ⦄ ⦄ :=
  rmcp.model.task.DetailedTask.from_try_from wire

/--
info: 'Theorems.task.DetailedTask.from_try_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.DetailedTask.from_try_from

/-! ## Compositions with Q14 and Q15 (decision MHD8) -/

-- Moved here unchanged from `formal/specs/Specs/Model/Task.lean` (decision MHD8).
/-- **Q12 + Q15**: the result type of `GetTaskResult::new(task)` passes `is_complete` (upstream
lines 363–369, `model.rs` lines 1033, 1048–1050). No premise. -/
theorem Theorems.task.GetTaskResult.is_complete_result_type_new (task : model.task.DetailedTask) :
    (do
      let r ← rmcp.model.task.GetTaskResult.new task
      rmcp.model.ResultType.is_complete r.result_type) ⦃ (result : Bool) =>
      result = true ⦄ :=
  rmcp.model.task.GetTaskResult.is_complete_result_type_new task

/--
info: 'Theorems.task.GetTaskResult.is_complete_result_type_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.GetTaskResult.is_complete_result_type_new

-- Moved here unchanged from `formal/specs/Specs/Model/Task.lean` (decision MHD8).
/-- **Q14 + Q15**: the result type of `TaskAckResult::new()` passes `is_complete` (upstream lines
418–429, `model.rs` lines 1033, 1048–1050), the check of the custom `Deserialize` (line 405, not
covered). No premise. -/
theorem Theorems.task.TaskAckResult.is_complete_result_type_new :
    (do
      let r ← rmcp.model.task.TaskAckResult.new
      rmcp.model.ResultType.is_complete r.result_type) ⦃ (result : Bool) =>
      result = true ⦄ :=
  rmcp.model.task.TaskAckResult.is_complete_result_type_new

/--
info: 'Theorems.task.TaskAckResult.is_complete_result_type_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.TaskAckResult.is_complete_result_type_new
