/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Defs.Handler
public import Proofs.External.WP
public import Proofs.External.String
public import Proofs.External.Meta
public import Proofs.Model.Meta.Common
public import Proofs.Model.Mrtr
public import Proofs.Model.ToolCall
public import Proofs.Model.Content

@[expose] public section

/-!
# Spec theorems for `into_tool_argument_error` of `handler/server/router/tool.rs` (HS15)

HS15 `into_tool_argument_error` (private, upstream lines 144–156; patched `prim::starts_with`, hunk
R1 of patch 22), with its two failure companions `into_tool_argument_error_fail_fits` and
`into_tool_argument_error_fail_utf8` (Lean only). All 3 statements are internal and restated in
`formal/proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`. Definition: `Defs.Handler.cowBytes`
(`formal/proofs/Proofs/Defs/Handler.lean`).

Statements as signed off by the spec owner (Hoang Le Truong) on 2026-12-08, with their signed-off
theorem docstrings, copied from the draft byte for byte (checked mechanically, comments stripped and
whitespace normalised). Line citations: upstream `7caec76` unless marked "patched" (the copy with
translation patches 01–22).

Proved by unfolding the translated body with the `Deref` of `Cow<str>`
(`Proofs.Model.Meta.exists_as_str_eq_ok`), the byte prefix test, `ContentBlock::text` (B17),
`CallToolResult::error` (D03) and `From<CallToolResult> for CallToolResponse` (V01).
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

/-! ## HS15: `into_tool_argument_error` (`handler/server/router/tool.rs` lines 144–156) -/

namespace rmcp.handler.server.router.tool

/-- The bytes of the constant `TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX` (`router/tool.rs` line
144): the UTF-8 bytes of `"failed to deserialize parameters:"`. -/
theorem TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX_val :
    TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX.val =
      utf8Bytes "failed to deserialize parameters:" := by
  unfold TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX
  exact Proofs.External.Utf8.toStr_val _ _

/-- `Deref` of a `Cow<str>` message that fits: its bytes. -/
theorem exists_deref_eq_ok (m : alloc.borrow.Cow Str String)
    (h : ∀ s, m = .Owned s → UsizeFits s) :
    ∃ s, alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString m =
      ok s ∧ s.val = cowBytes m :=
  Proofs.Model.Meta.exists_as_str_eq_ok m h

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
@[step]
theorem into_tool_argument_error_spec (error : model.ErrorData)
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
        result = .Err error ⦄ := by
  obtain ⟨code, message, data⟩ := error
  simp only at h_fits h_utf8 ⊢
  by_cases hc : code = model.ErrorCode.INVALID_PARAMS
  · obtain ⟨s, hs, hsv⟩ := exists_deref_eq_ok message (h_fits hc)
    simp only [into_tool_argument_error, model.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq, hc,
      decide_true, ite_true, hs, bind_ok, handler.server.router.tool.prim.starts_with,
      TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX_val, hsv, true_and]
    by_cases hp : utf8Bytes "failed to deserialize parameters:" <+: cowBytes message
    · have hto : ∃ t, alloc.string.String.Insts.CoreConvertFromCowAStrString.from message = ok t ∧
          utf8Bytes t = cowBytes message := by
        cases message with
        | Borrowed b =>
          obtain ⟨t, ht⟩ := h_utf8 hc hp b rfl
          exact ⟨t, by simp only [alloc.string.String.Insts.CoreConvertFromCowAStrString.from,
            Str.Insts.AllocBorrowToOwnedString.to_owned, ht,
            Proofs.External.Utf8.strOfBytes?_utf8], ht.symm⟩
        | Owned o => exact ⟨o, rfl, rfl⟩
      obtain ⟨t, ht, htv⟩ := hto
      simp only [hp, decide_true, ite_true, model.content.ContentBlock.text,
        model.content.TextContent.new, core.convert.IntoFrom.into, ht, bind_ok, lift,
        Std.Array.to_slice, alloc.slice.Slice.into_vec, model.CallToolResult.error,
        model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from, WP.spec_ok]
      exact ⟨_, rfl, rfl, ⟨t, htv, rfl⟩, rfl, rfl, rfl⟩
    · simp only [hp, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
  · simp only [into_tool_argument_error, model.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq, hc,
      decide_false, Bool.false_eq_true, ite_false, bind_ok, false_and, WP.spec_ok]

/-- **HS15 failure companion (Lean only)**: an `INVALID_PARAMS` error with an owned message of
more than `usize::MAX` bytes fails with `maximumSizeExceeded` (the deref for the prefix test, lines
147–150; no Rust `String` reaches the bound). Placement: internal. -/
theorem into_tool_argument_error_fail_fits (error : model.ErrorData) (s : String)
    (h_code : error.code = model.ErrorCode.INVALID_PARAMS) (h_owned : error.message = .Owned s)
    (h_fits : ¬ UsizeFits s) :
    into_tool_argument_error error = fail .maximumSizeExceeded := by
  obtain ⟨code, message, data⟩ := error
  simp only at h_code h_owned
  subst h_code h_owned
  have ho : Usize.max < s.utf8ByteSize := Nat.lt_of_not_le h_fits
  simp only [into_tool_argument_error, model.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq,
    decide_true, ite_true, bind_ok, alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref]
  have hb : alloc.string.String.Insts.CoreBorrowBorrowStr.borrow s = fail .maximumSizeExceeded :=
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_fail s ho
  rw [hb, bind_fail]

/-- **HS15 failure companion (Lean only)**: an `INVALID_PARAMS` error with a borrowed message that
starts with the prefix and is not UTF-8 fails with `undef` (the `str::to_owned` model of the text
block, line 152; every Rust `&str` is UTF-8). Placement: internal. -/
theorem into_tool_argument_error_fail_utf8 (error : model.ErrorData) (b : Str)
    (h_code : error.code = model.ErrorCode.INVALID_PARAMS) (h_borrowed : error.message = .Borrowed b)
    (h_prefix : utf8Bytes "failed to deserialize parameters:" <+: b.val)
    (h_utf8 : ¬ ExtModel.IsUtf8 b.val) :
    into_tool_argument_error error = fail .undef := by
  obtain ⟨code, message, data⟩ := error
  simp only at h_code h_borrowed
  subst h_code h_borrowed
  simp only [into_tool_argument_error, model.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq,
    decide_true, ite_true, bind_ok, alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
    handler.server.router.tool.prim.starts_with, TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX_val,
    h_prefix, decide_true, ite_true, model.content.ContentBlock.text,
    model.content.TextContent.new, core.convert.IntoFrom.into,
    alloc.string.String.Insts.CoreConvertFromCowAStrString.from,
    Proofs.External.Meta.to_owned_eq_fail b h_utf8, bind_fail]

end rmcp.handler.server.router.tool
