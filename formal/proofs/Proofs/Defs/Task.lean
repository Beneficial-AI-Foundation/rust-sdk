/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal
public import Defs.Meta

@[expose] public section

/-!
# Definitions used only by the internal `task.rs` statements

Signed off by the spec owner (Hoang Le Truong) on 2026-11-29 (decision QS1) together with the
statements; drafted by AI (Claude Code, `claude-opus-5-5`) for the specification stage of the
Tasks API (Q01–Q16).

The definitions of `Defs.Task` that only internal statements use (decision XS3, 2026-11-28; human
decision 2026-11-24 on `proofs/Proofs/Defs/`): the wire fields of a payload, the three error
messages of `TryFrom<DetailedTaskWire> for DetailedTask`, and which wire fields a status reads,
used only by the statements about the private `DetailedTaskWire` (Q08, Q09 and their compositions
and corollaries, in `formal/proofs/Proofs/Internal/Model/Task.lean`). The definitions of the
public statements are in `formal/specs/Defs/Task.lean`, in the same Lean namespace.

**Strings.** A Rust `String` is a Lean `String`; a `&str` or `Str` is compared through its UTF-8
bytes (`Defs.utf8Bytes`, the `val` of a `Str`). The messages below are written from the Rust
literals at `7caec76`, independently of the trusted models of `task::prim`
(`trusted/Rmcp/FunsExternal.lean`, patch 10).

**Maps.** `InputRequests` is `BTreeMap<String, InputRequest>` (`mrtr.rs` line 91) with the abstract
type `model.mrtr.InputRequest` (root namespace, `trusted/Rmcp/TypesExternal.lean`; decision QD1);
`JsonObject` is `Defs.Meta.JsonObject`, `serde_json::Map<String, Value>` (`model.rs` line 45),
reused rather than redefined. Nothing here inspects their entries: the definitions only move them.

**Line citations.** "upstream line" is `crates/rmcp/src/model/task.rs` at origin/main `7caec76`
(blob `bbdd1c9`); `mrtr.rs` and `model.rs` lines are upstream `7caec76` as well.
-/

namespace Defs.Task

open Aeneas.Std
open rmcp.model.task (TaskStatus TaskPayload DetailedTaskWire)
open Defs.Meta (JsonObject)

/-! ## Internal-only definitions (used only by the statements about the private wire)

Every definition of this section is used only by the internal statements Q08, Q09 and their
compositions and corollaries (`DetailedTaskWire` is private; decision XS3). -/

/-- `InputRequests = BTreeMap<String, InputRequest>` (`mrtr.rs` line 91), the payload of
`TaskPayload::InputRequired` (upstream line 126) and the field `input_requests` of the private
`DetailedTaskWire` (line 193).
**Internal-only** (used only by `payloadInputRequests`, through the internal Q08; decision XS3). -/
abbrev InputRequests : Type :=
  alloc.collections.btree.map.BTreeMap String model.mrtr.InputRequest alloc.alloc.Global

/-- **The `inputRequests` wire field of a payload** (`From<DetailedTask> for DetailedTaskWire`,
upstream lines 203–208): `Some(input_requests)` for `InputRequired`, otherwise `None`.
**Internal-only** (used only by the internal Q08 `from_spec`; decision XS3). -/
def payloadInputRequests : TaskPayload → Option InputRequests
  | .InputRequired input_requests => some input_requests
  | _ => none

/-- **The `result` wire field of a payload** (upstream lines 203–208): `Some(result)` for
`Completed`, otherwise `None`.
**Internal-only** (used only by the internal Q08 `from_spec`; decision XS3). -/
def payloadResult : TaskPayload → Option JsonObject
  | .Completed result => some result
  | _ => none

/-- **The `error` wire field of a payload** (upstream lines 203–208): `Some(error)` for `Failed`,
otherwise `None`.
**Internal-only** (used only by the internal Q08 `from_spec`; decision XS3). -/
def payloadError : TaskPayload → Option JsonObject
  | .Failed error => some error
  | _ => none

/-- The message for an `input_required` wire without `inputRequests` (upstream line 226:
`` "task with status \"input_required\" is missing `inputRequests`" ``, 60 bytes).
**Internal-only** (used only by the internal Q09 `try_from_spec` and the composition
`try_from_from`; decision XS3). -/
def missingInputRequestsMessage : String :=
  "task with status \"input_required\" is missing `inputRequests`"

/-- The message for a `completed` wire without `result` (upstream line 231:
`` "task with status \"completed\" is missing `result`" ``, 48 bytes).
**Internal-only** (used only by the internal Q09 `try_from_spec` and the composition
`try_from_from`; decision XS3). -/
def missingResultMessage : String :=
  "task with status \"completed\" is missing `result`"

/-- The message for a `failed` wire without `error` (upstream line 237:
`` "task with status \"failed\" is missing `error`" ``, 44 bytes).
**Internal-only** (used only by the internal Q09 `try_from_spec` and the composition
`try_from_from`; decision XS3). -/
def missingErrorMessage : String :=
  "task with status \"failed\" is missing `error`"

/-- **The wire carries the field its status needs** (upstream lines 221–239): `inputRequests` for
`input_required`, `result` for `completed`, `error` for `failed`; `working` and `cancelled` need
none. This is when `TryFrom<DetailedTaskWire>` returns `Ok`.
**Internal-only** (used only by the internal Q09 `try_from_spec`; decision XS3). -/
def HasStatusField (w : DetailedTaskWire) : Prop :=
  match w.task.status with
  | .Working => True
  | .InputRequired => w.input_requests ≠ none
  | .Completed => w.result ≠ none
  | .Failed => w.error ≠ none
  | .Cancelled => True

/-- **Every payload field other than the status's own is absent**: `inputRequests` is `None`
unless the status is `input_required`, `result` unless `completed`, `error` unless `failed`. These
are the fields that `TryFrom<DetailedTaskWire>` (upstream lines 221–239) does not read.
**Internal-only** (used only by the internal composition `from_try_from`; decision XS3). -/
def OtherFieldsNone (w : DetailedTaskWire) : Prop :=
  (w.task.status ≠ .InputRequired → w.input_requests = none) ∧
  (w.task.status ≠ .Completed → w.result = none) ∧
  (w.task.status ≠ .Failed → w.error = none)

/-- **The wire with only its status's own field kept**: the task unchanged, `inputRequests` kept
only for `input_required`, `result` only for `completed`, `error` only for `failed`, every other
payload field `None`. The wire `From<DetailedTask>` (lines 200–216) produces from an `Ok`
result of `TryFrom` (lines 218–245).
**Internal-only** (used only by the internal composition `from_try_from`; decision XS3). -/
def keepStatusField (w : DetailedTaskWire) : DetailedTaskWire where
  task := w.task
  input_requests := match w.task.status with
    | .InputRequired => w.input_requests
    | _ => none
  result := match w.task.status with
    | .Completed => w.result
    | _ => none
  error := match w.task.status with
    | .Failed => w.error
    | _ => none

end Defs.Task
