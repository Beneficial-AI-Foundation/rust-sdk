/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.External.WP
public import Proofs.Model.Mrtr
public import Proofs.Model.ModelRest

@[expose] public section

/-!
# Spec theorems for the `IntoCallToolResult` impls of `handler/server/tool.rs` (HS06–HS10)

HS06–HS09, the impls for `CallToolResult`, `InputRequiredResult`, `CallToolResponse` and
`ErrorData`, and HS10, the impl for `Result<T, E>` with its `Ok`-branch equation
`into_call_tool_result_ok` and its `Err`-branch companion `into_call_tool_result_fail` (upstream
lines 101–146, all `ORIGINAL`). All 7 statements are top-level and restated in
`formal/specs/Specs/Handler/Server/Tool.lean`.

Statements as signed off by the spec owner (Hoang Le Truong) on 2026-12-08, with their signed-off
theorem docstrings, copied from the draft byte for byte (checked mechanically, comments stripped and
whitespace normalised). Line citations: upstream `7caec76` unless marked "patched" (the copy with
translation patches 01–22).

Proved by unfolding the translated bodies with the `From` impls of `mrtr.rs` (V01, V02) and
`ErrorData::internal_error`; HS10 by cases on the argument and on the component's outcome.
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

/-! ## HS06–HS10: the synchronous `IntoCallToolResult` impls (`handler/server/tool.rs` lines
91–146) -/

/-- **Spec theorem for `<CallToolResult as IntoCallToolResult>::into_call_tool_result`** (HS06)

Exactly `Ok(CallToolResponse::Complete(self))` (lines 101–105: `Ok(self.into())`, the `From` of
`mrtr.rs` lines 115–119), the result unchanged, its `is_error` included (an `Ok` of a
`CallToolResult::error` stays an error result). No premise. Placement: top-level, `Specs`.
Restated as
`Theorems.tool.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`. -/
@[step]
theorem
    rmcp.model.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_spec
    (self : model.CallToolResult) :
    model.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result self ⦃
      (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      result = .Ok (.Complete self) ⦄ := by
  simp only [model.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result,
    core.convert.IntoFrom.into, model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from,
    bind_ok, WP.spec_ok]

/-- **Spec theorem for `<InputRequiredResult as IntoCallToolResult>::into_call_tool_result`**
(HS07)

Exactly `Ok(CallToolResponse::InputRequired(self))` (lines 107–111; `mrtr.rs` lines 121–125). No
premise. Placement: top-level, `Specs`. Restated as
`Theorems.tool.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`. -/
@[step]
theorem
    rmcp.model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_spec
    (self : model.mrtr.InputRequiredResult) :
    model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result
      self ⦃ (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      result = .Ok (.InputRequired self) ⦄ := by
  simp only [model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result,
    core.convert.IntoFrom.into,
    model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from, bind_ok, WP.spec_ok]

/-- **Spec theorem for `<CallToolResponse as IntoCallToolResult>::into_call_tool_result`** (HS08)

Exactly `Ok(self)` (lines 113–117), every variant unchanged (`Complete`, `InputRequired`, `Task`).
No premise. Placement: top-level, `Specs`. Restated as
`Theorems.tool.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`. -/
@[step]
theorem
    rmcp.model.mrtr.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_spec
    (self : model.mrtr.CallToolResponse) :
    model.mrtr.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result
      self ⦃ (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      result = .Ok self ⦄ := by
  simp only [model.mrtr.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result,
    WP.spec_ok]

/-- **Spec theorem for `<ErrorData as IntoCallToolResult>::into_call_tool_result`** (HS09)

Exactly `Err(self)` (lines 119–123): a protocol error, unchanged (code, message and data). No
premise. Placement: top-level, `Specs`. Restated as
`Theorems.tool.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`. -/
@[step]
theorem rmcp.model.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_spec
    (self : model.ErrorData) :
    model.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result self ⦃
      (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      result = .Err self ⦄ := by
  simp only [model.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result,
    WP.spec_ok]

namespace rmcp.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult

/-- **Spec theorem for `<Result<T, E> as IntoCallToolResult>::into_call_tool_result`** (HS10)

Generic in `T` and `E` with their `IntoCallToolResult` instances (caller code). Premise
`h_component`: the component's conversion (`T`'s of the `Ok` value, `E`'s of the `Err` value)
returns `r` (lines 126–145). Then:

* `Ok(value)`: `r` itself (line 128), unchanged: an `Ok` branch is never marked as an error nor
  cleared (an `Ok(CallToolResult::error(..))` keeps `is_error = Some(true)`);
* `Err(error)`, by the variant of `r` (lines 129–143): `Ok(Complete(c))` becomes
  `Ok(Complete(c'))` with `c'` = `c` with `is_error := Some(true)` (every other field kept, the old
  `is_error` overwritten, also `Some(false)`); `Ok(InputRequired(_))` becomes `Err` of
  `ErrorData::internal_error("InputRequiredResult cannot be returned from a tool error branch",
  None)` (code `-32603`, borrowed message, no data) and `Ok(Task(_))` the same with
  `"CreateTaskResult cannot be returned from a tool error branch"`: the payload is dropped; `Err(e)`
  stays `Err(e)`.

Recorded behaviour HSR8 (patch-02 test `hs_into_call_tool_result_result`). Agent-safety note: a
tool author's `Err(..)` that converts to a complete result is shown to the client and its LLM as a
failed tool call (`isError: true`) even if the author set `is_error = Some(false)`, and an
input-required or task response returned in the error branch is replaced by an internal JSON-RPC
error, so the LLM never sees the request for input or the task handle. Every other outcome of a
component conversion (a failure or divergence in the model) is covered by the equation
`into_call_tool_result_ok` (the `Ok` branch, no premise) and the companion
`into_call_tool_result_fail` (the `Err` branch). Placement: top-level, `Specs`. Restated as
`Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`
(full generated path for an impl on a foreign type, precedent B29). -/
@[step]
theorem into_call_tool_result_spec {T E : Type}
    (IntoCallToolResultInst : handler.server.tool.IntoCallToolResult T)
    (IntoCallToolResultInst1 : handler.server.tool.IntoCallToolResult E)
    (self : core.result.Result T E)
    (r : core.result.Result model.mrtr.CallToolResponse model.ErrorData)
    (h_component : match self with
      | .Ok value => IntoCallToolResultInst.into_call_tool_result value = ok r
      | .Err error => IntoCallToolResultInst1.into_call_tool_result error = ok r) :
    into_call_tool_result IntoCallToolResultInst IntoCallToolResultInst1 self ⦃
      (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      match self with
      | .Ok _ => result = r
      | .Err _ =>
        match r with
        | .Ok (.Complete c) => result = .Ok (.Complete { c with is_error := some true })
        | .Ok (.InputRequired _) =>
          result =
            .Err
              { code := model.ErrorCode.INTERNAL_ERROR,
                message :=
                  .Borrowed (toStr "InputRequiredResult cannot be returned from a tool error branch"),
                data := none }
        | .Ok (.Task _) =>
          result =
            .Err
              { code := model.ErrorCode.INTERNAL_ERROR,
                message :=
                  .Borrowed (toStr "CreateTaskResult cannot be returned from a tool error branch"),
                data := none }
        | .Err e => result = .Err e ⦄ := by
  cases self with
  | Ok value =>
    simp only at h_component
    simp only [into_call_tool_result, h_component, WP.spec_ok]
  | Err error =>
    simp only at h_component
    simp only [into_call_tool_result, h_component, bind_ok]
    rcases r with (c | c | c) | e
    · simp only [core.convert.IntoFrom.into,
        model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from, bind_ok, WP.spec_ok]
    · simp only [model.ErrorData.internal_error, model.ErrorData.new, core.convert.IntoFrom.into,
        alloc.borrow.CowAStrString.Insts.CoreConvertFromSharedAStr.from, bind_ok, WP.spec_ok]
    · simp only [model.ErrorData.internal_error, model.ErrorData.new, core.convert.IntoFrom.into,
        alloc.borrow.CowAStrString.Insts.CoreConvertFromSharedAStr.from, bind_ok, WP.spec_ok]
    · simp only [WP.spec_ok]

/-- **HS10, the `Ok` branch (caller code)**: for `Ok(value)` the call is exactly the conversion of
`value` (line 128, `Ok(value) => value.into_call_tool_result()`), whatever its outcome (a value, a
failure or divergence in the model), unchanged. No premise. Placement: top-level, `Specs`. Restated
as
`Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_ok`
(full generated path, precedent B29). -/
theorem into_call_tool_result_ok {T E : Type}
    (IntoCallToolResultInst : handler.server.tool.IntoCallToolResult T)
    (IntoCallToolResultInst1 : handler.server.tool.IntoCallToolResult E) (value : T) :
    into_call_tool_result IntoCallToolResultInst IntoCallToolResultInst1 (.Ok value) =
      IntoCallToolResultInst.into_call_tool_result value := by
  simp only [into_call_tool_result]

/-- **HS10 failure companion, the `Err` branch (caller code)**: for `Err(error)`, if the conversion
of `error` does not return (it fails or diverges in the model), the call is exactly that outcome
(line 129, `error.into_call_tool_result()`, before the `match` of lines 129–143). Placement:
top-level, `Specs`. Restated as
`Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_fail`
(full generated path, precedent B29). -/
theorem into_call_tool_result_fail {T E : Type}
    (IntoCallToolResultInst : handler.server.tool.IntoCallToolResult T)
    (IntoCallToolResultInst1 : handler.server.tool.IntoCallToolResult E) (error : E)
    (h_component : ∀ r, IntoCallToolResultInst1.into_call_tool_result error ≠ ok r) :
    into_call_tool_result IntoCallToolResultInst IntoCallToolResultInst1 (.Err error) =
      IntoCallToolResultInst1.into_call_tool_result error := by
  simp only [into_call_tool_result]
  cases h : IntoCallToolResultInst1.into_call_tool_result error using Result.cases with
  | ret r => exact absurd h (h_component r)
  | vis i k => rw [bind_vis]; congr 1; funext x; cases i; exact x.elim
  | div => rw [bind_div]

end rmcp.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult
