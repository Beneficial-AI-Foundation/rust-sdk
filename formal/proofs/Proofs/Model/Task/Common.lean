/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Task
public import Proofs.Defs.Task
public import Proofs.External.Task
public import Proofs.External.String

@[expose] public section

/-!
# Lemmas for the `task.rs` proofs (Q01–Q16)

Shared lemmas of `Proofs.Model.Task.{Builders, DetailedTask, Results}`: the text of the constants
`ResultType::TASK` and `ResultType::COMPLETE`, `ResultType::{is_complete, is_task}` as pure
functions of the text, and the two wire conversions of `DetailedTask` as pure functions
(`From<DetailedTask> for DetailedTaskWire` through the field functions of `Proofs.Defs.Task`,
`TryFrom<DetailedTaskWire> for DetailedTask` through `tryFromWire`). None is about an opaque
constant.

Source: "crates/rmcp/src/model/task.rs", lines 200–245 at upstream `7caec76` (in the patched copy,
translation patch 10, `try_from` is lines 223–243), and "crates/rmcp/src/model.rs", lines
1033–1055 at upstream `7caec76`.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Task

namespace Proofs.Model.Task

open rmcp Proofs.External.Task Proofs.External.Utf8
open rmcp.model.task.TryFromDetailedTaskDetailedTaskWireString.try_from

/-! ## `ResultType` -/

/-- The text of `ResultType::TASK` is `"task"`. -/
theorem resultTypeBytes_TASK :
    resultTypeBytes model.ResultType.TASK = utf8Bytes resultTypeTask := by
  unfold model.ResultType.TASK
  exact toStr_val _ _

/-- The text of `ResultType::COMPLETE` is `"complete"`. -/
theorem resultTypeBytes_COMPLETE :
    resultTypeBytes model.ResultType.COMPLETE = utf8Bytes resultTypeComplete := by
  unfold model.ResultType.COMPLETE
  exact toStr_val _ _

/-- `ResultType::is_complete` compares the text with `"complete"`. -/
theorem is_complete_eq (self : model.ResultType) :
    model.ResultType.is_complete self =
      ok (decide (resultTypeBytes self = utf8Bytes resultTypeComplete)) := by
  cases self <;>
    simp only [model.ResultType.is_complete, resultTypeBytes,
      alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq_borrowed,
      alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq_owned, toStr_val,
      utf8Bytes_eq_utf8, resultTypeComplete] <;>
    congr

/-- `ResultType::is_task` compares the text with `"task"`. -/
theorem is_task_eq (self : model.ResultType) :
    model.ResultType.is_task self =
      ok (decide (resultTypeBytes self = utf8Bytes resultTypeTask)) := by
  cases self <;>
    simp only [model.ResultType.is_task, resultTypeBytes,
      alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq_borrowed,
      alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq_owned, toStr_val,
      utf8Bytes_eq_utf8, resultTypeTask] <;>
    congr

/-! ## The wire conversions of `DetailedTask` -/

/-- `From<DetailedTask> for DetailedTaskWire` copies the task and puts the payload in its own
field. -/
theorem from_eq (value : model.task.DetailedTask) :
    model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from value =
      ok { task := value.task, input_requests := payloadInputRequests value.payload,
           result := payloadResult value.payload, error := payloadError value.payload } := by
  rcases value with ⟨task, payload⟩
  cases payload <;> rfl

/-- The result of `TryFrom<DetailedTaskWire> for DetailedTask`, by the wire's status: the
payload of the status's field, or the missing-field message. -/
def tryFromWire (wire : model.task.DetailedTaskWire) :
    core.result.Result model.task.DetailedTask String :=
  match wire.task.status with
  | .Working => .Ok { task := wire.task, payload := .Working }
  | .Cancelled => .Ok { task := wire.task, payload := .Cancelled }
  | .InputRequired =>
    match wire.input_requests with
    | some input_requests => .Ok { task := wire.task, payload := .InputRequired input_requests }
    | none => .Err missingInputRequestsMessage
  | .Completed =>
    match wire.result with
    | some r => .Ok { task := wire.task, payload := .Completed r }
    | none => .Err missingResultMessage
  | .Failed =>
    match wire.error with
    | some error => .Ok { task := wire.task, payload := .Failed error }
    | none => .Err missingErrorMessage

/-- `TryFrom<DetailedTaskWire> for DetailedTask` never fails and returns `tryFromWire`. -/
theorem try_from_eq (wire : model.task.DetailedTaskWire) :
    model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from wire =
      ok (tryFromWire wire) := by
  rcases wire with ⟨⟨task_id, status, status_message, created_at, last_updated_at, ttl_ms,
    poll_interval_ms⟩, input_requests, result, error⟩
  cases status <;> cases input_requests <;> cases result <;> cases error <;>
    simp only [model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from,
      tryFromWire, core.option.Option.ok_or_else_none, core.option.Option.ok_or_else_some,
      model.task.prim.missing_input_requests_eq, model.task.prim.missing_result_eq,
      model.task.prim.missing_error_eq, missingInputRequestsMessage, missingResultMessage,
      missingErrorMessage,
      closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
      closure_1.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
      closure_2.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
      bind_tc_ok, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Proofs.Model.Task
