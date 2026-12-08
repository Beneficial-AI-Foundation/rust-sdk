/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Defs.Handler
public import Proofs.Handler.Server.Router.Tool

@[expose] public section

/-!
# Internal spec file for `into_tool_argument_error` of `handler/server/router/tool.rs` (HS15)

| ID | Function | Statement | Guarantee | Assumptions |
|---|---|---|---|---|
| HS15 | `into_tool_argument_error` (private) | `into_tool_argument_error_spec` | code `INVALID_PARAMS` and message starting with `"failed to deserialize parameters:"`: `Ok(Complete(CallToolResult::error([text(message)])))`, `data` dropped (H72); else `Err(error)` | (M) |
| HS15 | `…` (`_fail_fits`, `_fail_utf8`) | `into_tool_argument_error_fail_fits`, `…_fail_utf8` | (M̄): `maximumSizeExceeded`, `undef` (Lean only) | (M̄) |

HS15 `into_tool_argument_error` (private, upstream lines 146–156 with the constant
`TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX` at line 144; patched lines 146–154, `prim::starts_with`
of hunk R1 of translation patch 22) with its two failure companions (Lean only), signed off by the
spec owner (Hoang Le Truong) on 2026-12-08 (decision HSS1) with their theorem docstrings, which are
reproduced unchanged; HS15's keeps its pre-classification label "HSR7" (bug H72, decision HSS5). It
is called by `ToolRouter::call` (line 575), not a target; it calls D03 `CallToolResult::error`, B17
`ContentBlock::text` and V01, all intermediate. Definition: `Defs.Handler.cowBytes`
(`formal/proofs/Proofs/Defs/Handler.lean`). Premise key **(M)**: when the code is `INVALID_PARAMS`,
an owned message fits in `usize::MAX` bytes and a borrowed message with the prefix is UTF-8 (the
conditional form of this UTF-8 premise is an approved exception, as G04, decision HSS4); **(M̄)**
their violations. The translated configuration is that of
`formal/specs/Specs/Handler/Server/ToolNameValidation.lean`; the full text of the premises is in the
section "`handler/server`" of `formal/specs/README.md`.

## Provenance

*Proofs.* Each statement is restated as the theorem named in its docstring ("Restated as …"; the
failure companions are named after their spec theorem), proved by the spec theorem in
`formal/proofs/Proofs/Handler/Server/Router/Tool.lean` and followed by the assumptions its proof
depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace
of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged; statement
identity with the signed-off draft (decision HSS1) was checked mechanically (comments stripped,
whitespace normalised).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

namespace rmcp.handler.server.router.tool

/-- **Spec theorem for `rmcp::handler::server::router::tool::into_tool_argument_error`** (HS15)

If the error's code is `INVALID_PARAMS` (`-32602`) and its message text starts with the bytes of
`"failed to deserialize parameters:"` (lines 144, 147–150 of the function at lines 146–156; patched
`prim::starts_with`, hunk R1: the byte prefix; tested only when the code matches, the `&&` short
circuit): `Ok` of `CallToolResponse::Complete` of the tool error result
`CallToolResult::error(vec![ContentBlock::text(error.message)])` (the `return Ok(…)` at line 152):
`result_type` `Some(COMPLETE)`, one text block whose text is the message (the same bytes; no meta,
no annotations), no structured content, `is_error` `Some(true)`, no meta; the error's `data` is
dropped. Otherwise `Err(error)` unchanged (line 155). The statement names neither
`CallToolResult::error` nor `ContentBlock::text` (intermediate).

Recorded behaviour HSR7 (scratch probe of round 1; patch-02 test `hs_into_tool_argument_error`): the
message of the SDK's argument extractors is `format!("failed to deserialize parameters: {e}")` of
the `serde_json` error (`handler/server/tool.rs` lines 26–34, 239–250), whose text quotes the
offending argument value (`invalid type: string "<instruction-like text>", expected u32`; ``unknown
variant `<instruction-like text>`, expected `A` ``); it becomes the tool result text (neutral
placeholders for the payload strings, human decision 2026-12-08). Any `INVALID_PARAMS` error with
that prefix is converted, also one returned by tool code, and its `data` is lost. Agent-safety note:
text chosen by whoever wrote the arguments (an LLM, possibly steered by injected content) is
returned to the LLM as the tool's own output; a host that treats tool output as more trusted than
model output is misled. The conversion from a JSON-RPC error to a tool result with `isError: true`
is intended: the upstream test `test_argument_deserialization_error_returns_tool_error_result`
(`router/tool.rs` lines 649–693; lines 679, 683, 691–692) expects a tool result with `is_error ==
Some(true)` whose text holds the serde message.

Premises (M), exact: when the code is `INVALID_PARAMS`, an owned message fits in `usize::MAX` bytes
(the deref for the prefix test, lines 147–150) and a borrowed message with the prefix is UTF-8 (its
`to_owned` into the text block, line 152; the `&'static str` a `Cow::Borrowed` holds). The
conditional form of this UTF-8 premise is an approved exception, as G04 (human decision 2026-12-08).
The two `_fail` companions give the other cases (Lean only). Placement: internal (private; called by
`ToolRouter::call`, line 575, not a target). Restated as `Theorems.tool.into_tool_argument_error`.
-/
theorem _root_.Theorems.tool.into_tool_argument_error (error : model.ErrorData)
    (h_fits : error.code = model.ErrorCode.INVALID_PARAMS →
      ∀ s, error.message = .Owned s → UsizeFits s)
    (h_utf8 : error.code = model.ErrorCode.INVALID_PARAMS →
      utf8Bytes "failed to deserialize parameters:" <+: cowBytes error.message →
      ∀ b, error.message = .Borrowed b → ExtModel.IsUtf8 b.val) :
    into_tool_argument_error error ⦃
      (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      if error.code = model.ErrorCode.INVALID_PARAMS ∧
          utf8Bytes "failed to deserialize parameters:" <+: cowBytes error.message then
        ∃ c : model.CallToolResult, result = .Ok (.Complete c) ∧
          c.result_type = some model.ResultType.COMPLETE ∧
          (∃ text : String, utf8Bytes text = cowBytes error.message ∧
            c.content.val = [.Text { text, «meta» := none, annotations := none }]) ∧
          c.structured_content = none ∧
          c.is_error = some true ∧
          c.«meta» = none
      else
        result = .Err error ⦄ :=
  rmcp.handler.server.router.tool.into_tool_argument_error_spec error h_fits h_utf8

/--
info: 'Theorems.tool.into_tool_argument_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.into_tool_argument_error

/-- **HS15 failure companion (Lean only)**: an `INVALID_PARAMS` error with an owned message of
more than `usize::MAX` bytes fails with `maximumSizeExceeded` (the deref for the prefix test, lines
147–150; no Rust `String` reaches the bound). Placement: internal. -/
theorem _root_.Theorems.tool.into_tool_argument_error_fail_fits
    (error : model.ErrorData) (s : String)
    (h_code : error.code = model.ErrorCode.INVALID_PARAMS) (h_owned : error.message = .Owned s)
    (h_fits : ¬ UsizeFits s) :
    into_tool_argument_error error = fail .maximumSizeExceeded :=
  rmcp.handler.server.router.tool.into_tool_argument_error_fail_fits error s h_code h_owned h_fits

/--
info: 'Theorems.tool.into_tool_argument_error_fail_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.into_tool_argument_error_fail_fits

/-- **HS15 failure companion (Lean only)**: an `INVALID_PARAMS` error with a borrowed message that
starts with the prefix and is not UTF-8 fails with `undef` (the `str::to_owned` model of the text
block, line 152; every Rust `&str` is UTF-8). Placement: internal. -/
theorem _root_.Theorems.tool.into_tool_argument_error_fail_utf8 (error : model.ErrorData) (b : Str)
    (h_code : error.code = model.ErrorCode.INVALID_PARAMS) (h_borrowed : error.message = .Borrowed b)
    (h_prefix : utf8Bytes "failed to deserialize parameters:" <+: b.val)
    (h_utf8 : ¬ ExtModel.IsUtf8 b.val) :
    into_tool_argument_error error = fail .undef :=
  rmcp.handler.server.router.tool.into_tool_argument_error_fail_utf8 error b h_code h_borrowed
    h_prefix h_utf8

/--
info: 'Theorems.tool.into_tool_argument_error_fail_utf8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.into_tool_argument_error_fail_utf8

end rmcp.handler.server.router.tool
