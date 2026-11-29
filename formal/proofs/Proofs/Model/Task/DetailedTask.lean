/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Task
public import Proofs.Defs.Task
public import Proofs.Model.Task.Common

@[expose] public section

/-!
# Spec theorems for `TaskPayload`, `DetailedTask` and the private wire (Q05–Q09)

`TaskPayload::status` (Q05) is the status of the variant; `DetailedTask::new` (Q06) forces the
task's status to the payload's; `DetailedTask::status` (Q07) reads the task's status. The private
`DetailedTaskWire` conversions: `From<DetailedTask>` (Q08) puts the payload in its own field,
`TryFrom<DetailedTaskWire>` (Q09) reads the field of the wire's status. Then the compositions
`status_new`, `try_from_from`, `try_from_from_new`, `from_try_from` and the corollaries
`try_from_from_eq_ok_iff`, `try_from_task_status_eq_payloadStatus`. Statements as signed off on
2026-11-29 (decision QS1); restated in `formal/specs/Specs/Model/Task.lean` (Q06, Q07,
`status_new`) and `formal/proofs/Proofs/Internal/Model/Task.lean` (the others). Proved by cases on
the status and the payload, with the pure forms `from_eq` and `try_from_eq` of
`Proofs.Model.Task.Common`.

Source: "crates/rmcp/src/model/task.rs", lines 143–245 at upstream `7caec76`; Q09 through
translation patch 10 (`try_from` is lines 223–243 of the patched copy), the others unmodified.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Task
open Proofs.Model.Task

/-! ## Q05: `TaskPayload::status` (upstream lines 143–154) -/

namespace rmcp.model.task.TaskPayload

/-- **Spec theorem for `rmcp::model::task::TaskPayload::status`** (Q05, intermediate: called by
Q06)

The status of the variant, `Defs.Task.payloadStatus self` (upstream lines 145–153). No
premise. -/
@[step]
theorem status_spec (self : model.task.TaskPayload) :
    status self ⦃ (result : model.task.TaskStatus) =>
      result = payloadStatus self ⦄ := by
  cases self <;> simp only [status, payloadStatus, WP.spec_ok]

end rmcp.model.task.TaskPayload

/-! ## Q06, Q07: `DetailedTask` (upstream lines 172–183) -/

namespace rmcp.model.task.DetailedTask

/-- **Spec theorem for `rmcp::model::task::DetailedTask::new`** (Q06, top-level)

`task` with its status replaced by the payload's status, and `payload` unchanged (upstream lines
174–177: `task.status = payload.status(); Self { task, payload }`). So the result's status agrees
with its payload; the input `task.status` is ignored (S3). No premise. -/
@[step]
theorem new_spec (task : model.task.Task) (payload : model.task.TaskPayload) :
    new task payload ⦃ (result : model.task.DetailedTask) =>
      result =
        { task := { task with status := payloadStatus payload }, payload := payload } ⦄ := by
  cases payload <;>
    simp only [new, model.task.TaskPayload.status, payloadStatus, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::task::DetailedTask::status`** (Q07, top-level)

`self.task.status` (upstream lines 180–182), which need not be `payloadStatus self.payload`
(S1: the fields are public). No premise. -/
@[step]
theorem status_spec (self : model.task.DetailedTask) :
    status self ⦃ (result : model.task.TaskStatus) =>
      result = self.task.status ⦄ := by
  simp only [status, WP.spec_ok]

end rmcp.model.task.DetailedTask

/-! ## Q08: `From<DetailedTask> for DetailedTaskWire` (upstream lines 200–216) -/

namespace rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask

/-- **Spec theorem for `<DetailedTaskWire as From<DetailedTask>>::from`** (Q08, internal:
`DetailedTaskWire` is private)

The task copied unchanged (its status included, whether or not it agrees with the payload, S1),
and the payload in its own wire field: `inputRequests` for `InputRequired`, `result` for
`Completed`, `error` for `Failed`, every other field `None` (`Working` and `Cancelled` set none;
upstream lines 202–214). No premise. -/
@[step]
theorem from_spec (value : model.task.DetailedTask) :
    rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from value ⦃
      (result : model.task.DetailedTaskWire) =>
      result =
        { task := value.task,
          input_requests := payloadInputRequests value.payload,
          result := payloadResult value.payload,
          error := payloadError value.payload } ⦄ := by
  rw [from_eq, WP.spec_ok]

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
@[step]
theorem try_from_spec (wire : model.task.DetailedTaskWire) :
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
      ((∃ value, result = .Ok value) ↔ HasStatusField wire) ⦄ := by
  rw [try_from_eq, WP.spec_ok]
  rcases wire with ⟨⟨task_id, status, status_message, created_at, last_updated_at, ttl_ms,
    poll_interval_ms⟩, input_requests, result, error⟩
  cases status <;> cases input_requests <;> cases result <;> cases error <;>
    simp only [tryFromWire, HasStatusField, core.result.Result.Ok.injEq, exists_eq', exists_false,
      reduceCtorEq, ne_eq, not_true_eq_false, not_false_eq_true, and_self]

end rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString

/-! ## Compositions of top-level functions -/

/-- **Q06 + Q07**: the status of `DetailedTask::new(task, payload)` is the payload's status,
whatever `task.status` was (upstream lines 174–182; S3; the unit test
`detailed_task_completed_roundtrip`, line 492). No premise. -/
theorem rmcp.model.task.DetailedTask.status_new (task : model.task.Task)
    (payload : model.task.TaskPayload) :
    (do
      let value ← rmcp.model.task.DetailedTask.new task payload
      rmcp.model.task.DetailedTask.status value) ⦃ (result : model.task.TaskStatus) =>
      result = payloadStatus payload ⦄ := by
  cases payload <;>
    simp only [rmcp.model.task.DetailedTask.new, rmcp.model.task.DetailedTask.status,
      model.task.TaskPayload.status, payloadStatus, bind_ok, WP.spec_ok]

/-! ## Compositions with the private wire conversions (internal) -/

/-- **Q08 + Q09 (round trip)**: converting a `DetailedTask` to the wire and back (upstream lines
200–245). If `value.task.status` agrees with the payload, the result is `Ok value`. Otherwise
(possible since the fields are public, S1) the wire Q08 produced carries no field of the status
(the payload's field is not the status's), so by `value.task.status`: `working` and `cancelled`
give `Ok` with that empty payload and `value.task` unchanged (the payload is lost), and
`input_required`, `completed`, `failed` give `Err` of the missing-field message (lines 226, 231,
237). The result is determined in every case. No premise. -/
theorem rmcp.model.task.DetailedTask.try_from_from (value : model.task.DetailedTask) :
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
          | .Failed => .Err missingErrorMessage) ⦄ := by
  rw [from_eq, bind_ok, try_from_eq, WP.spec_ok]
  rcases value with ⟨⟨task_id, status, status_message, created_at, last_updated_at, ttl_ms,
    poll_interval_ms⟩, payload⟩
  cases status <;> cases payload <;>
    simp only [tryFromWire, payloadStatus, payloadInputRequests, payloadResult, payloadError,
      core.result.Result.Ok.injEq, rmcp.model.task.DetailedTask.mk.injEq, reduceCtorEq, ne_eq,
      not_true_eq_false, not_false_eq_true, imp_self, implies_true, and_self, and_false]

/-- **Q08 + Q09 (round trip, corollary of `try_from_from`)**: converting a `DetailedTask` to the
wire and back returns `Ok value` exactly when `value.task.status` agrees with the payload (S1).
No premise. -/
theorem rmcp.model.task.DetailedTask.try_from_from_eq_ok_iff (value : model.task.DetailedTask) :
    (do
      let wire ← rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from value
      rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from
        wire) ⦃ (result : core.result.Result model.task.DetailedTask String) =>
      (result = .Ok value ↔ value.task.status = payloadStatus value.payload) ⦄ := by
  rw [from_eq, bind_ok, try_from_eq, WP.spec_ok]
  rcases value with ⟨⟨task_id, status, status_message, created_at, last_updated_at, ttl_ms,
    poll_interval_ms⟩, payload⟩
  cases status <;> cases payload <;>
    simp only [tryFromWire, payloadStatus, payloadInputRequests, payloadResult, payloadError,
      core.result.Result.Ok.injEq, rmcp.model.task.DetailedTask.mk.injEq, reduceCtorEq, and_false]

/-- **Q09 corollary**: every `Ok` result of `try_from` agrees with its payload: its task is
`wire.task` and its payload is built from `wire.task.status` (upstream lines 221–243). So the
`DetailedTask` values `TryFrom` produces satisfy the doc invariant of line 166. The serde
`Deserialize` (lines 255–256) returns only `try_from`'s `Ok` values; not verified. No
premise. -/
theorem rmcp.model.task.DetailedTask.try_from_task_status_eq_payloadStatus
    (wire : model.task.DetailedTaskWire) :
    rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from wire ⦃
      (r : core.result.Result model.task.DetailedTask String) =>
      ∀ value, r = .Ok value → value.task.status = payloadStatus value.payload ⦄ := by
  rw [try_from_eq, WP.spec_ok]
  rcases wire with ⟨⟨task_id, status, status_message, created_at, last_updated_at, ttl_ms,
    poll_interval_ms⟩, input_requests, result, error⟩
  cases status <;> cases input_requests <;> cases result <;> cases error <;>
    simp only [tryFromWire, payloadStatus, core.result.Result.Ok.injEq, forall_eq', reduceCtorEq,
      IsEmpty.forall_iff, implies_true]

/-- **Q06 + Q08 + Q09**: a `DetailedTask` built by `new` survives the wire conversion:
`try_from(from(new(task, payload))) = Ok(new(task, payload))` (upstream lines 174–177, 200–245;
the JSON round trip of the unit tests `detailed_task_completed_roundtrip` and
`detailed_task_failed_roundtrip` goes through these two conversions). No premise. -/
theorem rmcp.model.task.DetailedTask.try_from_from_new (task : model.task.Task)
    (payload : model.task.TaskPayload) :
    rmcp.model.task.DetailedTask.new task payload ⦃ (value : model.task.DetailedTask) =>
      (do
        let wire ← rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from value
        rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from
          wire) ⦃ (result : core.result.Result model.task.DetailedTask String) =>
        result = .Ok value ⦄ ⦄ := by
  cases payload <;>
    simp only [rmcp.model.task.DetailedTask.new, model.task.TaskPayload.status, bind_ok,
      WP.spec_ok, from_eq, try_from_eq, tryFromWire, payloadInputRequests, payloadResult,
      payloadError]

/-- **Q09 + Q08 (lossy direction)**: if `try_from(wire)` is `Ok(value)`, then `from(value)` is
`keepStatusField wire`: the task and the status's own field kept, the other payload fields `None`
(S2). So `from(try_from(wire)) = wire` exactly when `OtherFieldsNone wire`. Summary clause:
follows from the first conjunct (`result = keepStatusField wire`) and `keepStatusField w = w ↔
OtherFieldsNone w`. Says nothing when
`try_from` returns `Err` (that case is `try_from_spec`). No premise. -/
theorem rmcp.model.task.DetailedTask.from_try_from (wire : model.task.DetailedTaskWire) :
    rmcp.model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from wire ⦃
      (r : core.result.Result model.task.DetailedTask String) =>
      ∀ value, r = .Ok value →
        rmcp.model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from value ⦃
          (result : model.task.DetailedTaskWire) =>
          result = keepStatusField wire ∧ (result = wire ↔ OtherFieldsNone wire) ⦄ ⦄ := by
  rw [try_from_eq, WP.spec_ok]
  rintro value h_value
  rw [from_eq, WP.spec_ok]
  rcases wire with ⟨⟨task_id, status, status_message, created_at, last_updated_at, ttl_ms,
    poll_interval_ms⟩, input_requests, result, error⟩
  cases status <;> cases input_requests <;> cases result <;> cases error <;>
    simp only [tryFromWire, core.result.Result.Ok.injEq, reduceCtorEq] at h_value <;>
    subst h_value <;>
    simp only [keepStatusField, OtherFieldsNone, payloadInputRequests, payloadResult, payloadError,
      rmcp.model.task.DetailedTaskWire.mk.injEq, reduceCtorEq, ne_eq, not_true_eq_false,
      not_false_eq_true, imp_self, imp_false, and_self, and_true, and_false]
