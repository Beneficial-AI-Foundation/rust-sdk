/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Model.Task
import Proofs.Model.Task.Builders
import Proofs.Model.Task.DetailedTask
import Proofs.Model.Task.Results

@[expose] public section

/-!
# Spec file for crates/rmcp/src/model/task.rs (Phase 2, public API: M08; Tasks API: Q01–Q16)

Summary (index of all guarantees: `formal/specs/README.md`). The row says that the call does not
panic and that its result satisfies the guarantee.

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| M08 | `TaskStatus::is_terminal` | `true` exactly for `Completed`, `Failed`, `Cancelled` | none |
| Q01–Q16 | the Tasks API (`Task`, `DetailedTask`, the task result types, `ResultType::{is_complete, is_task}`) | one row per statement in the table of "Tasks API (Q01–Q16)" below | caller code (Q01, Q02), else none |

This file holds only the public API of `task.rs` (functions `pub` in upstream rmcp; human
decision 2026-11-24); `is_terminal` is `pub`, with the Rust path
`rmcp::model::TaskStatus::is_terminal` (`model.rs` line 38 re-exports `task` by `pub use task::*`).

The statement of `TaskStatus::is_terminal` (M08, plan Section 16.1), restated as
`Theorems.task.TaskStatus.is_terminal`, proved by the spec theorem in `Proofs/Model/Task.lean`
and followed by the assumptions its proof depends on, checked by `#print axioms` under
`#guard_msgs`. Signed off by the spec owner on 2026-11-24 (S24/S25 spec cycle,
`STATUS.md` at 9047c72); the signed-off statements are the ones in this project file.

Translated configuration (the proof holds only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (widened for
Phase 2, plan Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan
Section 1). Aeneas `nightly-2026.11.28-b434e6e` (until 2026-11-29 `nightly-2026.11.24-fb44cb4`,
until 2026-11-24 `nightly-2026.08.20-5d08da4`; the `#print axioms` list below changed in the upgrade
of 2026-11-24, re-signed by the spec owner in the batch of 2026-11-24). Line numbers refer to
upstream `7caec76`.

For M08: definitions used: none beyond plain Lean; external models used: none; native-code
assumptions reached: none. For Q01–Q16 see "Provenance" below.

Statements here: M08 (line 38), then the top-level Tasks API statements below (Q01–Q16).

## Tasks API (Q01–Q16): top-level functions

The Tasks API of `task.rs` and `ResultType::{is_complete, is_task}` of `model.rs` (translation
patch 10, human decisions QD1–QD3). This part states only the **top-level** public functions:
those that no other verified function calls (human decision 2026-11-28). The intermediate Q05
`TaskPayload::status` (called by Q06) and Q13 `<TaskAckResult as Default>::default` (called by
Q14), the conversions Q08/Q09 of the private `DetailedTaskWire`, and the compositions and
corollaries that mention them are in `formal/proofs/Proofs/Internal/Model/Task.lean`. The theorem
docstrings below are unchanged signed-off text.

One row per theorem below; the theorem is `Theorems.task.<Statement>` without `_spec`
(`Theorems.model.ResultType.<function>` for Q15, Q16, functions of `model.rs`).

| ID | Function | Statement | Guarantee | Premises | Class |
|---|---|---|---|---|---|
| Q01 | `Task::new` | `Task.new_spec` | exactly the struct: the three `into` results, the given status, every optional field `None` | caller code | top-level |
| Q01 | `Task::new` | `Task.new_fail_task_id`, `Task.new_fail_created_at`, `Task.new_fail_last_updated_at` | the first failing conversion, in Rust's order `task_id`, `created_at`, `last_updated_at`, is the outcome | caller code | top-level (companions) |
| Q02 | `Task::with_status_message` | `Task.with_status_message_spec` | `status_message := Some(into)`, every other field unchanged | caller code | top-level |
| Q03 | `Task::with_ttl_ms` | `Task.with_ttl_ms_spec` | `ttl_ms := Some(ttl_ms)`, every other field unchanged (S6) | none | top-level |
| Q04 | `Task::with_poll_interval_ms` | `Task.with_poll_interval_ms_spec` | `poll_interval_ms := Some(..)`, every other field unchanged | none | top-level |
| Q06 | `DetailedTask::new` | `DetailedTask.new_spec` | `task` with `status := payloadStatus payload`, payload unchanged (S3) | none | top-level |
| Q07 | `DetailedTask::status` | `DetailedTask.status_spec` | `self.task.status` (S1) | none | top-level |
| Q10 | `CreateTaskResult::new` | `CreateTaskResult.new_spec` | `{TASK, task, None}`, text `"task"` | none | top-level |
| Q11 | `CreateTaskResult::with_meta` | `CreateTaskResult.with_meta_spec` | `meta := Some(meta)`, other fields unchanged (S5) | none | top-level |
| Q12 | `GetTaskResult::new` | `GetTaskResult.new_spec` | `{COMPLETE, None, task}`, text `"complete"` (S4) | none | top-level |
| Q14 | `TaskAckResult::new` | `TaskAckResult.new_spec` | as Q13 (S5) | none | top-level |
| Q15 | `ResultType::is_complete` | `ResultType.is_complete_spec` | `true` iff the `Cow`'s bytes are `"complete"` (borrowed or owned) | none | top-level |
| Q16 | `ResultType::is_task` | `ResultType.is_task_spec` | `true` iff the `Cow`'s bytes are `"task"` | none | top-level |
| Q06+Q07 | `new`, then `status` | `DetailedTask.status_new` | `payloadStatus payload` | none | top-level composition |
| Q10+Q16 | `CreateTaskResult::new`, then `is_task` | `CreateTaskResult.is_task_result_type_new` | `true` | none | top-level composition |
| Q12+Q15 | `GetTaskResult::new`, then `is_complete` | `GetTaskResult.is_complete_result_type_new` | `true` | none | top-level composition |
| Q14+Q15 | `TaskAckResult::new`, then `is_complete` | `TaskAckResult.is_complete_result_type_new` | `true` | none | top-level composition |

So 12 top-level targets, the 3 failure companions of Q01 and the 4 compositions of top-level
functions: 19 statements. The other 9 (Q05, Q08, Q09, Q13, 3 compositions, 2 corollaries) are in
the internal file.

### Placement (top-level rule, `formal/specs/README.md`)

A target is **top-level** if no other target calls it (computed from the bodies in
`Rmcp/Funs.lean`), otherwise **intermediate**. Calls among the targets: Q06 calls Q05
(`Funs.lean`, `DetailedTask.new`: `let ts ← model.task.TaskPayload.status payload`); Q14 calls Q13
(`TaskAckResult.new` is `TaskAckResult.Insts.CoreDefaultDefault.default`). No target calls
Q01–Q04, Q06–Q12, Q14, Q15, Q16. `is_complete`/`is_task` are called by no target (callers at
`7caec76`: `task.rs` lines 312 and 405, the custom `Deserialize` impls; `model.rs` lines 4200,
5082, 5135; `service/client.rs` line 678; and the test `mrtr.rs` line 364; none is a target,
decision QD3); Q08/Q09 only by the `Serialize`/`Deserialize` impls of `DetailedTask`, lines
247–258, not targets. Q08 and Q09 are trait impls whose `DetailedTaskWire` is a private struct
(upstream line 189); outside the module `model::task` neither impl is callable, so by the rule for
private and crate-internal functions they are in the internal file with the three compositions and
two corollaries that mention them (lead decision 2026-11-29, private-function rule).

### What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean
model and that `result` satisfies `P` (plan Section 3). Every postcondition here determines the
result. The only failure of the models is a failing (`fail e`) caller `Into` conversion in
Q01/Q02, excluded by the caller-code premise; the companions of Q01 state the `fail e` case (a
diverging conversion is not stated).

### Premises (caller must ensure)

* **caller code** (`h_…_into`, Q01, Q02): the caller's `Into<String>` conversion returns the
  string the hypothesis names (lead decision QR4, `formal/docs/DECISIONS.md`, row QD1–QD3;
  precedent: elicitation and meta `h_value_into`).
  The `Into` instance is quantified over; no model of `From<&str> for String` is used. Side
  effects of the conversion are not described. (Q02's single-conversion failure is not stated;
  precedent meta `h_value_into`.)
* No other premise. Q15/Q16 need none (the model of `PartialEq<&str> for Cow<str>` is total).

**Opaque payloads.** For an `InputRequest` (an abstract type, decision QD1) and for the
`JsonObject` payloads, the statements say only that the value is moved unchanged (Lean
equality), nothing about request contents or validity (the float rule, decisions XD3/XS2: values
that may hold floats are only moved unchanged).

### Not covered

Allocation failure; the `Serialize`/`Deserialize` impls of `DetailedTask` (upstream lines
247–258), the derived serde impls of `Task`, `GetTaskResult` and the private `DetailedTaskWire`,
and the custom `Deserialize` impls of `CreateTaskResult` and `TaskAckResult` with their
`resultType` checks (lines 297–323, 392–415; decision QD3); the `schemars` impl (lines
260–270, feature off); `ResultType::{as_str, is_input_required, INPUT_REQUIRED}`, its
`Default`, `Serialize`, `Deserialize` (`model.rs` lines 1034, 1038–1045, 1058–1085; decision
QD3) and `Display` (lines 1087–1091); the derived `Default for Task` (upstream line 44; asserted
by `q10_task_builders`, not translated); the serde part of
`q10_try_from_missing_payload_messages` (the `err.to_string()` of `serde_json::from_value`);
`TaskStatus` other than M08; the derived `Debug`, `Clone`, `PartialEq` impls of `Task`,
`TaskPayload`, `DetailedTask`, `CreateTaskResult`, `GetTaskResult`, `TaskAckResult` (upstream
lines 44, 116, 163, 278, 346, 377; `Task` also `Default`), of `TaskStatus` (also `Copy`, `Eq`,
`Default`, line 17) and of `ResultType` (also `Eq`, `model.rs` line 1028); the derived
`Serialize` of `CreateTaskResult` and `TaskAckResult` (lines 278, 377; S5 relies on it);
`TASKS_EXTENSION_ID` (line 14); the contents of an `InputRequest` (opaque, decision QD1); drop
glue of `InputRequest` values and deeply nested
`serde_json::Value`s that Q09 and Q11 drop (stated exceptions, `formal/docs/TRUSTED_BASE.md`);
caller `Into` side effects.

### Bugs and recorded behaviours (decision QS2)

Classified on 2026-11-29 (decision QS2): S1 is bug **H24** and S5 is bug **H25**, both of low
severity; S2, S3 and S6 are recorded behaviours, not bugs; S4 and S7 concern serde and are not
covered. Each is stated exactly; the theorem docstrings keep the labels S1–S7. The statements named
in S1, S2 and S5 that are not in this file are in `formal/proofs/Proofs/Internal/Model/Task.lean`.

* **S1** (bug H24, low severity; public fields of `DetailedTask` let `task.status` and `payload`
  disagree; the doc comment, upstream line 166, says "Its `status` always agrees with the payload";
  only `new` and decoding through `TryFrom` produce agreeing values, and `From<DetailedTask> for
  DetailedTaskWire` carries the disagreeing status to the wire (used by the uncovered `Serialize`,
  line 249)): `DetailedTask.status_spec` (Q07 reads `task.status`, not the payload),
  `DetailedTaskWire…from_spec` (Q08 copies `task`, status included, and puts the payload in its own
  field whatever the status), and the composition `DetailedTask.try_from_from` (the round trip
  returns `Ok value` when the two agree; otherwise `Ok` with the empty payload of `task.status` for
  `working`/`cancelled`, the payload lost, or `Err` of the missing-field message), with its
  corollary `try_from_from_eq_ok_iff`. In the other direction,
  `try_from_task_status_eq_payloadStatus`: every value `TryFrom` returns agrees.
* **S2** (recorded behaviour; `TryFrom` drops the payload fields that do not match the status,
  without an error): `DetailedTask…try_from_spec` (each arm reads only the status's field) and the
  composition `DetailedTask.from_try_from` (`from (try_from wire)` is `keepStatusField wire`, equal
  to `wire` iff `OtherFieldsNone wire`).
* **S3** (recorded behaviour; `DetailedTask::new` replaces `task.status`, as its doc comment says,
  upstream line 173: "forcing `task.status` to match the payload"): `DetailedTask.new_spec` (the
  result's task is `{ task with status := payloadStatus payload }` for every input `task`) and
  `DetailedTask.status_new`.
* **S4** (serde, not covered; `GetTaskResult.result_type` is not checked on input; the derived
  `Deserialize` with `#[serde(default)]`, upstream lines 346–354, accepts any `resultType`): not
  covered (serde). Only `new` is in scope: `GetTaskResult.new_spec` sets `ResultType::COMPLETE`, and
  `GetTaskResult.is_complete_result_type_new`.
* **S5** (bug H25, low severity; the result types (`CreateTaskResult`, `TaskAckResult`) serialize
  values their own `Deserialize` rejects, `formal/docs/FINDINGS.md` "Bugs found", H25: the
  `result_type` fields of `TaskAckResult` and `CreateTaskResult` are `pub`, upstream lines 383 and
  284, documented "Always `"complete"`" / "Always `"task"`", so a caller may store any `ResultType`,
  which the derived `Serialize` writes and the custom `Deserialize`, lines 405 and 312, rejects):
  not covered (serde) beyond the constructors, which set the documented value
  (`TaskAckResult…default_spec`, `TaskAckResult.new_spec`, `CreateTaskResult.new_spec`, and the
  compositions `…is_complete_result_type_new`, `CreateTaskResult.is_task_result_type_new`);
  `CreateTaskResult.with_meta_spec` leaves it unchanged.
* **S6** (recorded behaviour; `with_ttl_ms` doc, upstream line 97: "`None` means unlimited
  retention", while the function takes a `u64` and always stores `Some`): `Task.with_ttl_ms_spec`
  (`ttl_ms := some ttl_ms` for every `ttl_ms`; no call of `with_ttl_ms` yields `None`).
* **S7** (serde, not covered; `ttl_ms: None` serializes as `null`, lines 61–64, while
  `poll_interval_ms: None` and `status_message: None` are skipped, lines 55, 68): not covered
  (serde).

### Rust tests

The upstream unit tests of `mod tests` (lines 432–544) all go through serde: they cover the
statements only in their non-serde parts. Most of them build their tasks with the helper
`base_task` (lines 438–447, not a test; Q01, Q03, Q04);
`detailed_task_input_required_requires_input_requests` uses raw JSON.
* `create_task_result_wire_shape` (449–467): Q10; its `task` field only through serde. Its
  `from_value` runs the custom `Deserialize` (line 312), which calls `is_task()` on the owned
  `"task"` that `ResultType`'s `Deserialize` returns: the only upstream test in the translated
  configuration that reaches Q16's owned branch.
* `ttl_ms_null_means_unlimited` (469–477): serde only (S7).
* `detailed_task_completed_roundtrip` (479–498): Q06, Q07 through `status_new`; the JSON round
  trip uses Q08/Q09 (covered by `try_from_from_new` without serde).
* `detailed_task_input_required_requires_input_requests` (500–511): the `Err` arm of Q09 for
  `input_required`, through serde.
* `detailed_task_failed_roundtrip` (513–530): Q06 and the JSON round trip (not Q07 or
  `status_new`).
* `get_task_result_flattens_detailed_task` (532–543): Q12, Q06; serde otherwise.

Elsewhere: `preserves_unknown_extension_values` (`mrtr.rs` line 364, in `mod tests`) checks
`!custom.is_complete()` on an owned `"streaming"` (Q15). `crates/rmcp/tests/test_task.rs` calls
`CreateTaskResult::new` and `GetTaskResult::new`, and its `task_lifecycle_create_poll_complete`
(lines 128–150 and the polling loop after them) also reaches Q16's owned branch (the client
decodes the `CreateTaskResult`) and Q09 (through the `DetailedTask` `Deserialize` of
`GetTaskResult`); but the test needs the feature `macros` (`crates/rmcp/Cargo.toml` at `7caec76`
line 313, `required-features`), outside the translated configuration.

The QD tests of translation patch 02 (decision QD2; expected values from the upstream source,
not from the Lean models):
* `q10_task_builders`: Q01–Q04, every other field unchanged;
* `q10_payload_status_and_new`: Q05–Q07 and `status_new`;
* `q10_from_puts_the_payload_in_its_field`: Q08, also with a disagreeing status (S1);
* `q10_try_from_missing_payload_messages`: the three `Err` arms of Q09 with the exact messages
  and their byte lengths 60, 48, 44;
* `q10_try_from_reads_only_the_status_field`: the `Ok` arms of Q09 with all three fields present
  (S2); `try_from_task_status_eq_payloadStatus` only indirectly (the payload's status for
  `Working`/`Cancelled`, the expected payload for the others);
* `q10_wire_round_trip`: `try_from_from_new`; `try_from_from` with a disagreeing status, both the
  `Working` and the `Err` outcome;
* `q10_result_type_checks`: Q10, Q12–Q16 (borrowed and owned `Cow`s, near-miss texts), Q11 only
  through its `meta` field, and Q10+Q16
  `is_task_result_type_new` directly; the compositions `GetTaskResult.is_complete_result_type_new`
  and `TaskAckResult.is_complete_result_type_new` only through `result_type == COMPLETE` and
  `COMPLETE.is_complete()`.

No Rust test: the Q01 failure companions (a panicking `Into` is caller code) and `from_try_from`.

### Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.task.<Type>.<function>`
(`Theorems.model.ResultType.<function>` for Q15, Q16; compositions and companions keep the name of
their statement), proved by its spec theorem in
`formal/proofs/Proofs/Model/Task/{Builders,DetailedTask,Results}.lean` (with the lemmas of
`Proofs.Model.Task.Common` and the external-model laws of `Proofs.External.Task`), and followed by
the assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`. The restated
text is that of the signed-off statements; the restatements of functions stay in the namespace of
the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged.

*Sign-off.* The 28 statements (19 here, 9 in `formal/proofs/Proofs/Internal/Model/Task.lean`) and
the definitions `Defs.Task` (`formal/specs/Defs/Task.lean` and the internal-only part in
`formal/proofs/Proofs/Defs/Task.lean`): signed off by the spec owner (Hoang Le Truong) on
2026-11-29 (decision QS1); drafted by AI (Claude Code, `claude-opus-5-5`), specification stage
revision 5 (after review rounds 1–4).

*Definitions:* `Defs.Task` (`payloadStatus`, `resultTypeBytes`, `resultTypeComplete`,
`resultTypeTask`) and `Defs.utf8Bytes`. *External models used* (`trusted/Rmcp/FunsExternal.lean`,
section "`task.rs` Tasks API", all exact): `PartialEq<&str>` of `Cow<str>` (Q15, Q16); and,
through the internal Q09, `Option::ok_or_else` and the three `task::prim` messages. No statement
reaches a native-code assumption.

*Linkage and line citations.* "upstream line" is `crates/rmcp/src/model/task.rs` at `7caec76`
(blob `bbdd1c9`); `model.rs` lines are upstream `7caec76` (the generated `Source:` lines of
`model.rs` are two higher, from earlier patches). Q09 is translated from the patch-10 copy: its
lines 223–243 are upstream lines 220–244 with the three closure bodies replaced by
`prim::missing_*` calls (the closures are kept), plus the inserted two-line comment and
`#[allow(clippy::redundant_closure)]` before `fn try_from` (hunk T1 of
`formal/trusted/patches/10-task.patch`). Hunk T1 is net one line shorter, so the generated
`Source:` lines of the `task.rs` targets after `try_from` (Q10–Q14) are one lower than upstream.
The other targets are unmodified (linkage `ORIGINAL`). The translation (`463afbb`) is of upstream
origin/main `7caec76` with translation patches 01–10 applied in order
(`scripts/apply-patches.sh`).

*Not translated, not specified:* the items of `task.rs` listed under "Not covered".
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statement; theorem named in full

/-- M08 `is_terminal`: `true` exactly for `Completed`, `Failed` and `Cancelled`. -/
theorem Theorems.task.TaskStatus.is_terminal (self : model.task.TaskStatus) :
    rmcp.model.task.TaskStatus.is_terminal self ⦃ (result : Bool) =>
      (result = true ↔ self = .Completed ∨ self = .Failed ∨ self = .Cancelled) ⦄ :=
  rmcp.model.task.TaskStatus.is_terminal_spec self

/--
info: 'Theorems.task.TaskStatus.is_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.TaskStatus.is_terminal

open Defs (utf8Bytes)
open Defs.Task

/-! ## Q01–Q04: `Task` builders (upstream lines 72–108) -/

namespace rmcp.model.task.Task

/-- **Spec theorem for `rmcp::model::task::Task::new`** (Q01, top-level)

Exactly the struct of upstream lines 80–88: `task_id`, `created_at`, `last_updated_at` are the
results of the caller's three `into` conversions (evaluated in this order, lines 81, 84, 85),
`status` is the argument, and `status_message`, `ttl_ms`, `poll_interval_ms` are `None`.
Premise: caller code (each conversion returns the named string). -/
theorem _root_.Theorems.task.Task.new {T0 T1 T2 : Type}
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
          ttl_ms := none, poll_interval_ms := none } ⦄ :=
  rmcp.model.task.Task.new_spec coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    coreconvertIntoT2StringInst task_id status created_at last_updated_at task_id_string
    created_at_string last_updated_at_string h_task_id_into h_created_at_into h_last_updated_at_into

/--
info: 'Theorems.task.Task.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.Task.new

/-- **Q01 failure companion (`task_id`)**: if the caller's conversion of `task_id` fails, `new`
fails with the same error (line 81 is evaluated first; the other conversions are not run). -/
theorem _root_.Theorems.task.Task.new_fail_task_id {T0 T1 T2 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String)
    (coreconvertIntoT2StringInst : core.convert.Into T2 String)
    (task_id : T0) (status : model.task.TaskStatus) (created_at : T1) (last_updated_at : T2)
    (e : Error) (h_task_id_into : coreconvertIntoT0StringInst.into task_id = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst coreconvertIntoT2StringInst
        task_id status created_at last_updated_at = fail e :=
  rmcp.model.task.Task.new_fail_task_id coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    coreconvertIntoT2StringInst task_id status created_at last_updated_at e h_task_id_into

/--
info: 'Theorems.task.Task.new_fail_task_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.Task.new_fail_task_id

/-- **Q01 failure companion (`created_at`)**: if `task_id` converts and the conversion of
`created_at` fails, `new` fails with that error (line 84 after line 81; `last_updated_at` is not
converted). -/
theorem _root_.Theorems.task.Task.new_fail_created_at {T0 T1 T2 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String)
    (coreconvertIntoT2StringInst : core.convert.Into T2 String)
    (task_id : T0) (status : model.task.TaskStatus) (created_at : T1) (last_updated_at : T2)
    (task_id_string : String) (e : Error)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string)
    (h_created_at_into : coreconvertIntoT1StringInst.into created_at = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst coreconvertIntoT2StringInst
        task_id status created_at last_updated_at = fail e :=
  rmcp.model.task.Task.new_fail_created_at coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    coreconvertIntoT2StringInst task_id status created_at last_updated_at task_id_string e
    h_task_id_into h_created_at_into

/--
info: 'Theorems.task.Task.new_fail_created_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.Task.new_fail_created_at

/-- **Q01 failure companion (`last_updated_at`)**: if `task_id` and `created_at` convert and the
conversion of `last_updated_at` fails, `new` fails with that error (line 85, last). -/
theorem _root_.Theorems.task.Task.new_fail_last_updated_at {T0 T1 T2 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String)
    (coreconvertIntoT2StringInst : core.convert.Into T2 String)
    (task_id : T0) (status : model.task.TaskStatus) (created_at : T1) (last_updated_at : T2)
    (task_id_string created_at_string : String) (e : Error)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string)
    (h_created_at_into : coreconvertIntoT1StringInst.into created_at = ok created_at_string)
    (h_last_updated_at_into : coreconvertIntoT2StringInst.into last_updated_at = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst coreconvertIntoT2StringInst
        task_id status created_at last_updated_at = fail e :=
  rmcp.model.task.Task.new_fail_last_updated_at coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst coreconvertIntoT2StringInst task_id status created_at
    last_updated_at task_id_string created_at_string e h_task_id_into h_created_at_into
    h_last_updated_at_into

/--
info: 'Theorems.task.Task.new_fail_last_updated_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.Task.new_fail_last_updated_at

/-- **Spec theorem for `rmcp::model::task::Task::with_status_message`** (Q02, top-level)

`self` with `status_message := Some(status_message.into())`, every other field unchanged
(upstream lines 92–95). Premise: caller code. -/
theorem _root_.Theorems.task.Task.with_status_message {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.task.Task) (status_message : T0) (status_message_string : String)
    (h_status_message_into :
      coreconvertIntoT0StringInst.into status_message = ok status_message_string) :
    with_status_message coreconvertIntoT0StringInst self status_message ⦃
      (result : model.task.Task) =>
      result = { self with status_message := some status_message_string } ⦄ :=
  rmcp.model.task.Task.with_status_message_spec coreconvertIntoT0StringInst self status_message
    status_message_string h_status_message_into

/--
info: 'Theorems.task.Task.with_status_message' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.Task.with_status_message

/-- **Spec theorem for `rmcp::model::task::Task::with_ttl_ms`** (Q03, top-level)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (upstream lines 98–101). No
call yields `ttl_ms = None` (S6: the doc comment, line 97, mentions `None`). No premise. -/
theorem _root_.Theorems.task.Task.with_ttl_ms (self : model.task.Task) (ttl_ms : U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.task.Task) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ :=
  rmcp.model.task.Task.with_ttl_ms_spec self ttl_ms

/--
info: 'Theorems.task.Task.with_ttl_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.Task.with_ttl_ms

/-- **Spec theorem for `rmcp::model::task::Task::with_poll_interval_ms`** (Q04, top-level)

`self` with `poll_interval_ms := Some(poll_interval_ms)`, every other field unchanged (upstream
lines 104–107). No premise. -/
theorem _root_.Theorems.task.Task.with_poll_interval_ms
    (self : model.task.Task) (poll_interval_ms : U64) :
    with_poll_interval_ms self poll_interval_ms ⦃ (result : model.task.Task) =>
      result = { self with poll_interval_ms := some poll_interval_ms } ⦄ :=
  rmcp.model.task.Task.with_poll_interval_ms_spec self poll_interval_ms

/--
info: 'Theorems.task.Task.with_poll_interval_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.Task.with_poll_interval_ms

end rmcp.model.task.Task

/-! ## Q06, Q07: `DetailedTask` (upstream lines 172–183) -/

namespace rmcp.model.task.DetailedTask

/-- **Spec theorem for `rmcp::model::task::DetailedTask::new`** (Q06, top-level)

`task` with its status replaced by the payload's status, and `payload` unchanged (upstream lines
174–177: `task.status = payload.status(); Self { task, payload }`). So the result's status agrees
with its payload; the input `task.status` is ignored (S3). No premise. -/
theorem _root_.Theorems.task.DetailedTask.new
    (task : model.task.Task) (payload : model.task.TaskPayload) :
    new task payload ⦃ (result : model.task.DetailedTask) =>
      result =
        { task := { task with status := payloadStatus payload }, payload := payload } ⦄ :=
  rmcp.model.task.DetailedTask.new_spec task payload

/--
info: 'Theorems.task.DetailedTask.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.DetailedTask.new

/-- **Spec theorem for `rmcp::model::task::DetailedTask::status`** (Q07, top-level)

`self.task.status` (upstream lines 180–182), which need not be `payloadStatus self.payload`
(S1: the fields are public). No premise. -/
theorem _root_.Theorems.task.DetailedTask.status (self : model.task.DetailedTask) :
    status self ⦃ (result : model.task.TaskStatus) =>
      result = self.task.status ⦄ :=
  rmcp.model.task.DetailedTask.status_spec self

/--
info: 'Theorems.task.DetailedTask.status' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.DetailedTask.status

end rmcp.model.task.DetailedTask

/-! ## Q10, Q11: `CreateTaskResult` (upstream lines 325–340) -/

namespace rmcp.model.task.CreateTaskResult

/-- **Spec theorem for `rmcp::model::task::CreateTaskResult::new`** (Q10, top-level)

`{ result_type: ResultType::TASK, task, meta: None }` (upstream lines 327–333), and the text of
the result type is `"task"` (`model.rs` line 1036: `Cow::Borrowed("task")`). No premise. -/
theorem _root_.Theorems.task.CreateTaskResult.new (task : model.task.Task) :
    new task ⦃ (result : model.task.CreateTaskResult) =>
      result = { result_type := model.ResultType.TASK, task := task, «meta» := none } ∧
      resultTypeBytes result.result_type = utf8Bytes resultTypeTask ⦄ :=
  rmcp.model.task.CreateTaskResult.new_spec task

/--
info: 'Theorems.task.CreateTaskResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.CreateTaskResult.new

/-- **Spec theorem for `rmcp::model::task::CreateTaskResult::with_meta`** (Q11, top-level)

`self` with `meta := Some(meta)`, `result_type` and `task` unchanged (upstream lines 336–339).
No premise. -/
theorem _root_.Theorems.task.CreateTaskResult.with_meta
    (self : model.task.CreateTaskResult) («meta» : model.meta.MetaObject) :
    with_meta self «meta» ⦃ (result : model.task.CreateTaskResult) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.task.CreateTaskResult.with_meta_spec self «meta»

/--
info: 'Theorems.task.CreateTaskResult.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.CreateTaskResult.with_meta

end rmcp.model.task.CreateTaskResult

/-! ## Q12: `GetTaskResult::new` (upstream lines 362–370) -/

namespace rmcp.model.task.GetTaskResult

/-- **Spec theorem for `rmcp::model::task::GetTaskResult::new`** (Q12, top-level)

`{ result_type: ResultType::COMPLETE, meta: None, task }` (upstream lines 363–369), the text of
the result type `"complete"` (`model.rs` line 1033). `task` is stored as given, whether or not its
status agrees with its payload (S1). Deserialized values are not covered (S4). No premise. -/
theorem _root_.Theorems.task.GetTaskResult.new (task : model.task.DetailedTask) :
    new task ⦃ (result : model.task.GetTaskResult) =>
      result = { result_type := model.ResultType.COMPLETE, «meta» := none, task := task } ∧
      resultTypeBytes result.result_type = utf8Bytes resultTypeComplete ⦄ :=
  rmcp.model.task.GetTaskResult.new_spec task

/--
info: 'Theorems.task.GetTaskResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.GetTaskResult.new

end rmcp.model.task.GetTaskResult

/-! ## Q14: `TaskAckResult::new` (upstream lines 426–430) -/

namespace rmcp.model.task.TaskAckResult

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

/-! ## Q15, Q16: `ResultType::{is_complete, is_task}` (`model.rs` lines 1047–1055) -/

namespace rmcp.model.ResultType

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

/-- **Spec theorem for `rmcp::model::ResultType::is_task`** (Q16, top-level)

`true` exactly when the bytes of the `str` the `Cow` dereferences to are those of `"task"`
(`model.rs` lines 1053–1055: `self.0 == "task"`). No premise. -/
theorem _root_.Theorems.model.ResultType.is_task (self : model.ResultType) :
    is_task self ⦃ (result : Bool) =>
      (result = true ↔ resultTypeBytes self = utf8Bytes resultTypeTask) ⦄ :=
  rmcp.model.ResultType.is_task_spec self

/--
info: 'Theorems.model.ResultType.is_task' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ResultType.is_task

end rmcp.model.ResultType

/-! ## Compositions of top-level functions -/

/-- **Q06 + Q07**: the status of `DetailedTask::new(task, payload)` is the payload's status,
whatever `task.status` was (upstream lines 174–182; S3; the unit test
`detailed_task_completed_roundtrip`, line 492). No premise. -/
theorem Theorems.task.DetailedTask.status_new (task : model.task.Task)
    (payload : model.task.TaskPayload) :
    (do
      let value ← rmcp.model.task.DetailedTask.new task payload
      rmcp.model.task.DetailedTask.status value) ⦃ (result : model.task.TaskStatus) =>
      result = payloadStatus payload ⦄ :=
  rmcp.model.task.DetailedTask.status_new task payload

/--
info: 'Theorems.task.DetailedTask.status_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.DetailedTask.status_new

/-- **Q10 + Q16**: the result type of `CreateTaskResult::new(task)` passes `is_task` (upstream
lines 327–333, `model.rs` lines 1036, 1053–1055), the check of the custom `Deserialize`
(line 312, not covered). No premise. -/
theorem Theorems.task.CreateTaskResult.is_task_result_type_new (task : model.task.Task) :
    (do
      let r ← rmcp.model.task.CreateTaskResult.new task
      rmcp.model.ResultType.is_task r.result_type) ⦃ (result : Bool) =>
      result = true ⦄ :=
  rmcp.model.task.CreateTaskResult.is_task_result_type_new task

/--
info: 'Theorems.task.CreateTaskResult.is_task_result_type_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.task.CreateTaskResult.is_task_result_type_new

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
