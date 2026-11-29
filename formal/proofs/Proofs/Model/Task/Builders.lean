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
# Spec theorems for the `Task` builders (Q01–Q04)

`Task::new` (Q01) builds the struct from the caller's three `Into<String>` conversions, in the
order `task_id`, `created_at`, `last_updated_at`, with every optional field `None`; its three
failure companions state that the first failing conversion is the outcome. The builders
`with_status_message`, `with_ttl_ms`, `with_poll_interval_ms` (Q02–Q04) set one field to `Some`.
Statements as signed off on 2026-11-29 (decision QS1); restated in
`formal/specs/Specs/Model/Task.lean`. Proved by unfolding.

Source: "crates/rmcp/src/model/task.rs", lines 72–108 at upstream `7caec76` (unmodified).
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Task
open Proofs.Model.Task

/-! ## Q01–Q04: `Task` builders (upstream lines 72–108) -/

namespace rmcp.model.task.Task

/-- **Spec theorem for `rmcp::model::task::Task::new`** (Q01, top-level)

Exactly the struct of upstream lines 80–88: `task_id`, `created_at`, `last_updated_at` are the
results of the caller's three `into` conversions (evaluated in this order, lines 81, 84, 85),
`status` is the argument, and `status_message`, `ttl_ms`, `poll_interval_ms` are `None`.
Premise: caller code (each conversion returns the named string). -/
@[step]
theorem new_spec {T0 T1 T2 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String)
    (coreconvertIntoT2StringInst : core.convert.Into T2 String)
    (task_id : T0) (status : model.task.TaskStatus) (created_at : T1) (last_updated_at : T2)
    (task_id_string created_at_string last_updated_at_string : String)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string)
    (h_created_at_into : coreconvertIntoT1StringInst.into created_at = ok created_at_string)
    (h_last_updated_at_into :
      coreconvertIntoT2StringInst.into last_updated_at = ok last_updated_at_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst coreconvertIntoT2StringInst
        task_id status created_at last_updated_at ⦃ (result : model.task.Task) =>
      result =
        { task_id := task_id_string, status := status, status_message := none,
          created_at := created_at_string, last_updated_at := last_updated_at_string,
          ttl_ms := none, poll_interval_ms := none } ⦄ := by
  simp only [new, h_task_id_into, h_created_at_into, h_last_updated_at_into, bind_ok, WP.spec_ok]

/-- **Q01 failure companion (`task_id`)**: if the caller's conversion of `task_id` fails, `new`
fails with the same error (line 81 is evaluated first; the other conversions are not run). -/
theorem new_fail_task_id {T0 T1 T2 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String)
    (coreconvertIntoT2StringInst : core.convert.Into T2 String)
    (task_id : T0) (status : model.task.TaskStatus) (created_at : T1) (last_updated_at : T2)
    (e : Error) (h_task_id_into : coreconvertIntoT0StringInst.into task_id = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst coreconvertIntoT2StringInst
        task_id status created_at last_updated_at = fail e := by
  simp only [new, h_task_id_into, bind_fail]

/-- **Q01 failure companion (`created_at`)**: if `task_id` converts and the conversion of
`created_at` fails, `new` fails with that error (line 84 after line 81; `last_updated_at` is not
converted). -/
theorem new_fail_created_at {T0 T1 T2 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String)
    (coreconvertIntoT2StringInst : core.convert.Into T2 String)
    (task_id : T0) (status : model.task.TaskStatus) (created_at : T1) (last_updated_at : T2)
    (task_id_string : String) (e : Error)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string)
    (h_created_at_into : coreconvertIntoT1StringInst.into created_at = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst coreconvertIntoT2StringInst
        task_id status created_at last_updated_at = fail e := by
  simp only [new, h_task_id_into, h_created_at_into, bind_ok, bind_fail]

/-- **Q01 failure companion (`last_updated_at`)**: if `task_id` and `created_at` convert and the
conversion of `last_updated_at` fails, `new` fails with that error (line 85, last). -/
theorem new_fail_last_updated_at {T0 T1 T2 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String)
    (coreconvertIntoT2StringInst : core.convert.Into T2 String)
    (task_id : T0) (status : model.task.TaskStatus) (created_at : T1) (last_updated_at : T2)
    (task_id_string created_at_string : String) (e : Error)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string)
    (h_created_at_into : coreconvertIntoT1StringInst.into created_at = ok created_at_string)
    (h_last_updated_at_into : coreconvertIntoT2StringInst.into last_updated_at = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst coreconvertIntoT2StringInst
        task_id status created_at last_updated_at = fail e := by
  simp only [new, h_task_id_into, h_created_at_into, h_last_updated_at_into, bind_ok, bind_fail]

/-- **Spec theorem for `rmcp::model::task::Task::with_status_message`** (Q02, top-level)

`self` with `status_message := Some(status_message.into())`, every other field unchanged
(upstream lines 92–95). Premise: caller code. -/
@[step]
theorem with_status_message_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.task.Task) (status_message : T0) (status_message_string : String)
    (h_status_message_into :
      coreconvertIntoT0StringInst.into status_message = ok status_message_string) :
    with_status_message coreconvertIntoT0StringInst self status_message ⦃
      (result : model.task.Task) =>
      result = { self with status_message := some status_message_string } ⦄ := by
  simp only [with_status_message, h_status_message_into, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::task::Task::with_ttl_ms`** (Q03, top-level)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (upstream lines 98–101). No
call yields `ttl_ms = None` (S6: the doc comment, line 97, mentions `None`). No premise. -/
@[step]
theorem with_ttl_ms_spec (self : model.task.Task) (ttl_ms : U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.task.Task) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ := by
  simp only [with_ttl_ms, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::task::Task::with_poll_interval_ms`** (Q04, top-level)

`self` with `poll_interval_ms := Some(poll_interval_ms)`, every other field unchanged (upstream
lines 104–107). No premise. -/
@[step]
theorem with_poll_interval_ms_spec (self : model.task.Task) (poll_interval_ms : U64) :
    with_poll_interval_ms self poll_interval_ms ⦃ (result : model.task.Task) =>
      result = { self with poll_interval_ms := some poll_interval_ms } ⦄ := by
  simp only [with_poll_interval_ms, WP.spec_ok]

end rmcp.model.task.Task
