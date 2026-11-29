/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal
public import Defs.Bytes

@[expose] public section

/-!
# Definitions for the `task.rs` statements (Q01–Q16)

Signed off 2026-11-29 (decision QS1) by the spec owner (Hoang Le Truong), together with the
statements; drafted by AI (Claude Code, `claude-opus-5-5`), specification stage revision 5, after
review rounds 1–4. The statements are in `formal/specs/Specs/Model/Task.lean` (top-level) and
`formal/proofs/Proofs/Internal/Model/Task.lean` (internal).

The vocabulary of the top-level statements Q01–Q16 about the Tasks API of
`crates/rmcp/src/model/task.rs` and `ResultType::{is_complete, is_task}` of
`crates/rmcp/src/model.rs`: the status a payload corresponds to (`payloadStatus`) and the text of a
`ResultType` (`resultTypeBytes`, `resultTypeComplete`, `resultTypeTask`). The definitions used only
by the internal statements about the private `DetailedTaskWire` (Q08, Q09 and their compositions
and corollaries: the wire fields of a payload, the three error messages, which wire fields a
status reads) are in `formal/proofs/Proofs/Defs/Task.lean`, in the same Lean namespace (decision
XS3; precedent: `Defs.Meta`'s `knownVersions`/`ProtocolVersionDecodes`).

**Strings.** A Rust `String` is a Lean `String`; a `&str` or `Str` is compared through its UTF-8
bytes (`Defs.utf8Bytes`, the `val` of a `Str`): the text of a `ResultType` is the borrowed bytes or
the UTF-8 bytes of the owned `String`.

**Line citations.** "upstream line" is `crates/rmcp/src/model/task.rs` at origin/main `7caec76`
(blob `bbdd1c9`); `model.rs` lines are upstream `7caec76` as well.
-/

namespace Defs.Task

open Aeneas.Std
open rmcp.model.task (TaskStatus TaskPayload)

/-- **The status a payload corresponds to** (`TaskPayload::status`, upstream lines 145–153):
`Working ↦ Working`, `InputRequired {..} ↦ InputRequired`, `Completed {..} ↦ Completed`,
`Failed {..} ↦ Failed`, `Cancelled ↦ Cancelled`. -/
def payloadStatus : TaskPayload → TaskStatus
  | .Working => .Working
  | .InputRequired _ => .InputRequired
  | .Completed _ => .Completed
  | .Failed _ => .Failed
  | .Cancelled => .Cancelled

/-- **The text of a `ResultType`**, as bytes: the `str` its `Cow<'static, str>` dereferences to
(`ResultType(Cow<'static, str>)`, `model.rs` line 1030): the borrowed bytes, or the UTF-8 bytes of
the owned `String`. -/
def resultTypeBytes : rmcp.model.ResultType → List U8
  | .Borrowed s => s.val
  | .Owned s => utf8Bytes s

/-- The text of `ResultType::COMPLETE` (`model.rs` line 1033) and the literal `is_complete`
compares with (line 1049). -/
def resultTypeComplete : String := "complete"

/-- The text of `ResultType::TASK` (`model.rs` line 1036) and the literal `is_task` compares with
(line 1054). -/
def resultTypeTask : String := "task"

end Defs.Task
