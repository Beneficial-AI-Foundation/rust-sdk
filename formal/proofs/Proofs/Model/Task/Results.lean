/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Task
public import Proofs.Model.Task.Common

@[expose] public section

/-!
# Spec theorems for the task result types and `ResultType` checks (Q10–Q16)

`CreateTaskResult::new` (Q10) sets `ResultType::TASK`, `CreateTaskResult::with_meta` (Q11) sets
`meta`, `GetTaskResult::new` (Q12), `<TaskAckResult as Default>::default` (Q13) and
`TaskAckResult::new` (Q14) set `ResultType::COMPLETE`; `ResultType::{is_complete, is_task}` (Q15,
Q16) compare the text of the `Cow` with `"complete"` and `"task"`. Then the three compositions
that check the constructors' result types. Statements as signed off on 2026-11-29 (decision QS1);
restated in `formal/specs/Specs/Model/Task.lean` (all but Q13) and
`formal/proofs/Proofs/Internal/Model/Task.lean` (Q13). Proved by unfolding, with the lemmas
`resultTypeBytes_TASK`, `resultTypeBytes_COMPLETE`, `is_complete_eq` and `is_task_eq` of
`Proofs.Model.Task.Common`.

Source: "crates/rmcp/src/model/task.rs", lines 325–430 at upstream `7caec76` (unmodified; the
generated `Source:` lines are one lower, translation patch 10), and "crates/rmcp/src/model.rs",
lines 1033–1055 at upstream `7caec76`.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Task
open Proofs.Model.Task

/-! ## Q10, Q11: `CreateTaskResult` (upstream lines 325–340) -/

namespace rmcp.model.task.CreateTaskResult

/-- **Spec theorem for `rmcp::model::task::CreateTaskResult::new`** (Q10, top-level)

`{ result_type: ResultType::TASK, task, meta: None }` (upstream lines 327–333), and the text of
the result type is `"task"` (`model.rs` line 1036: `Cow::Borrowed("task")`). No premise. -/
@[step]
theorem new_spec (task : model.task.Task) :
    new task ⦃ (result : model.task.CreateTaskResult) =>
      result = { result_type := model.ResultType.TASK, task := task, «meta» := none } ∧
      resultTypeBytes result.result_type = utf8Bytes resultTypeTask ⦄ := by
  simp only [new, WP.spec_ok, true_and]
  exact resultTypeBytes_TASK

/-- **Spec theorem for `rmcp::model::task::CreateTaskResult::with_meta`** (Q11, top-level)

`self` with `meta := Some(meta)`, `result_type` and `task` unchanged (upstream lines 336–339).
No premise. -/
@[step]
theorem with_meta_spec (self : model.task.CreateTaskResult) («meta» : model.meta.MetaObject) :
    with_meta self «meta» ⦃ (result : model.task.CreateTaskResult) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

end rmcp.model.task.CreateTaskResult

/-! ## Q12: `GetTaskResult::new` (upstream lines 362–370) -/

namespace rmcp.model.task.GetTaskResult

/-- **Spec theorem for `rmcp::model::task::GetTaskResult::new`** (Q12, top-level)

`{ result_type: ResultType::COMPLETE, meta: None, task }` (upstream lines 363–369), the text of
the result type `"complete"` (`model.rs` line 1033). `task` is stored as given, whether or not its
status agrees with its payload (S1). Deserialized values are not covered (S4). No premise. -/
@[step]
theorem new_spec (task : model.task.DetailedTask) :
    new task ⦃ (result : model.task.GetTaskResult) =>
      result = { result_type := model.ResultType.COMPLETE, «meta» := none, task := task } ∧
      resultTypeBytes result.result_type = utf8Bytes resultTypeComplete ⦄ := by
  simp only [new, WP.spec_ok, true_and]
  exact resultTypeBytes_COMPLETE

end rmcp.model.task.GetTaskResult

/-! ## Q13, Q14: `TaskAckResult` (upstream lines 417–430) -/

namespace rmcp.model.task.TaskAckResult.Insts.CoreDefaultDefault

/-- **Spec theorem for `<TaskAckResult as Default>::default`** (Q13, intermediate: called by Q14)

`{ result_type: ResultType::COMPLETE, meta: None }` (upstream lines 418–423), the text of the
result type `"complete"` (`model.rs` line 1033). No premise. -/
@[step]
theorem default_spec :
    default ⦃ (result : model.task.TaskAckResult) =>
      result = { result_type := model.ResultType.COMPLETE, «meta» := none } ∧
      resultTypeBytes result.result_type = utf8Bytes resultTypeComplete ⦄ := by
  simp only [default, WP.spec_ok, true_and]
  exact resultTypeBytes_COMPLETE

end rmcp.model.task.TaskAckResult.Insts.CoreDefaultDefault

namespace rmcp.model.task.TaskAckResult

/-- **Spec theorem for `rmcp::model::task::TaskAckResult::new`** (Q14, top-level)

`Self::default()` (upstream lines 427–429): `{ result_type: ResultType::COMPLETE, meta: None }`,
the text of the result type `"complete"`. No premise. -/
@[step]
theorem new_spec :
    new ⦃ (result : model.task.TaskAckResult) =>
      result = { result_type := model.ResultType.COMPLETE, «meta» := none } ∧
      resultTypeBytes result.result_type = utf8Bytes resultTypeComplete ⦄ := by
  simp only [new, model.task.TaskAckResult.Insts.CoreDefaultDefault.default, WP.spec_ok, true_and]
  exact resultTypeBytes_COMPLETE

end rmcp.model.task.TaskAckResult

/-! ## Q15, Q16: `ResultType::{is_complete, is_task}` (`model.rs` lines 1047–1055) -/

namespace rmcp.model.ResultType

/-- **Spec theorem for `rmcp::model::ResultType::is_complete`** (Q15, top-level)

`true` exactly when the bytes of the `str` the `Cow` dereferences to (borrowed, or the owned
`String`'s UTF-8) are those of `"complete"` (`model.rs` lines 1048–1050: `self.0 == "complete"`).
No premise. -/
@[step]
theorem is_complete_spec (self : model.ResultType) :
    is_complete self ⦃ (result : Bool) =>
      (result = true ↔ resultTypeBytes self = utf8Bytes resultTypeComplete) ⦄ := by
  rw [is_complete_eq, WP.spec_ok, decide_eq_true_iff]

/-- **Spec theorem for `rmcp::model::ResultType::is_task`** (Q16, top-level)

`true` exactly when the bytes of the `str` the `Cow` dereferences to are those of `"task"`
(`model.rs` lines 1053–1055: `self.0 == "task"`). No premise. -/
@[step]
theorem is_task_spec (self : model.ResultType) :
    is_task self ⦃ (result : Bool) =>
      (result = true ↔ resultTypeBytes self = utf8Bytes resultTypeTask) ⦄ := by
  rw [is_task_eq, WP.spec_ok, decide_eq_true_iff]

end rmcp.model.ResultType

/-! ## Compositions of top-level functions -/

/-- **Q10 + Q16**: the result type of `CreateTaskResult::new(task)` passes `is_task` (upstream
lines 327–333, `model.rs` lines 1036, 1053–1055), the check of the custom `Deserialize`
(line 312, not covered). No premise. -/
theorem rmcp.model.task.CreateTaskResult.is_task_result_type_new (task : model.task.Task) :
    (do
      let r ← rmcp.model.task.CreateTaskResult.new task
      rmcp.model.ResultType.is_task r.result_type) ⦃ (result : Bool) =>
      result = true ⦄ := by
  simp only [rmcp.model.task.CreateTaskResult.new, bind_ok, is_task_eq, resultTypeBytes_TASK,
    decide_true, WP.spec_ok]

/-- **Q12 + Q15**: the result type of `GetTaskResult::new(task)` passes `is_complete` (upstream
lines 363–369, `model.rs` lines 1033, 1048–1050). No premise. -/
theorem rmcp.model.task.GetTaskResult.is_complete_result_type_new (task : model.task.DetailedTask) :
    (do
      let r ← rmcp.model.task.GetTaskResult.new task
      rmcp.model.ResultType.is_complete r.result_type) ⦃ (result : Bool) =>
      result = true ⦄ := by
  simp only [rmcp.model.task.GetTaskResult.new, bind_ok, is_complete_eq, resultTypeBytes_COMPLETE,
    decide_true, WP.spec_ok]

/-- **Q14 + Q15**: the result type of `TaskAckResult::new()` passes `is_complete` (upstream lines
418–429, `model.rs` lines 1033, 1048–1050), the check of the custom `Deserialize` (line 405, not
covered). No premise. -/
theorem rmcp.model.task.TaskAckResult.is_complete_result_type_new :
    (do
      let r ← rmcp.model.task.TaskAckResult.new
      rmcp.model.ResultType.is_complete r.result_type) ⦃ (result : Bool) =>
      result = true ⦄ := by
  simp only [rmcp.model.task.TaskAckResult.new,
    rmcp.model.task.TaskAckResult.Insts.CoreDefaultDefault.default, bind_ok, is_complete_eq,
    resultTypeBytes_COMPLETE, decide_true, WP.spec_ok]
