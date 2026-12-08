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
# Spec theorems for the `IntoGetPromptResult` impls of `handler/server/prompt.rs` (HS11–HS14)

HS11–HS13, the impls for `GetPromptResult`, `InputRequiredResult` and `Vec<PromptMessage>`, and
HS14, the impl for `Result<T, ErrorData>` with its `Ok`-branch equation `into_get_prompt_result_ok`
(upstream lines 97–119, all `ORIGINAL`). All 5 statements are top-level and restated in
`formal/specs/Specs/Handler/Server/Prompt.lean`.

Statements as signed off by the spec owner (Hoang Le Truong) on 2026-12-08, with their signed-off
theorem docstrings, copied from the draft byte for byte (checked mechanically, comments stripped and
whitespace normalised). Line citations: upstream `7caec76` unless marked "patched" (the copy with
translation patches 01–22).

Proved by unfolding the translated bodies with the `From` impls of `mrtr.rs` (V05, V06) and
`GetPromptResult::new` (MH15); HS14 by cases on the argument.
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

/-! ## HS11–HS14: the `IntoGetPromptResult` impls (`handler/server/prompt.rs` lines 92–119) -/

/-- **Spec theorem for `<GetPromptResult as IntoGetPromptResult>::into_get_prompt_result`**
(HS11)

Exactly `Ok(GetPromptResponse::Complete(self))` (lines 97–101; `mrtr.rs` lines 153–157), the
result unchanged. No premise. Placement: top-level, `Specs`. Restated as
`Theorems.prompt.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`. -/
@[step]
theorem
    rmcp.model.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_spec
    (self : model.GetPromptResult) :
    model.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result
      self ⦃ (result : core.result.Result model.mrtr.GetPromptResponse model.ErrorData) =>
      result = .Ok (.Complete self) ⦄ := by
  simp only [model.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result,
    core.convert.IntoFrom.into, model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from,
    bind_ok, WP.spec_ok]

/-- **Spec theorem for `<InputRequiredResult as IntoGetPromptResult>::into_get_prompt_result`**
(HS12)

Exactly `Ok(GetPromptResponse::InputRequired(self))` (lines 103–107; `mrtr.rs` lines 159–163). No
premise. Placement: top-level, `Specs`. Restated as
`Theorems.prompt.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`. -/
@[step]
theorem
    rmcp.model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_spec
    (self : model.mrtr.InputRequiredResult) :
    model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result
      self ⦃ (result : core.result.Result model.mrtr.GetPromptResponse model.ErrorData) =>
      result = .Ok (.InputRequired self) ⦄ := by
  simp only [model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result,
    core.convert.IntoFrom.into,
    model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from, bind_ok, WP.spec_ok]

/-- **Spec theorem for `<Vec<PromptMessage> as IntoGetPromptResult>::into_get_prompt_result`**
(HS13)

Exactly `Ok(GetPromptResponse::Complete(g))` with `g` the result of `GetPromptResult::new(self)`
(lines 109–113; `model.rs` lines 4567–4574): `result_type` `Some(ResultType::COMPLETE)`, no
description, the messages unchanged (any vector, also empty), no meta. Written as the struct, so
that the statement names no intermediate function. No premise. Placement: top-level, `Specs`.
Restated as
`Theorems.prompt.alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`
(full generated path, precedent B29). -/
@[step]
theorem
    rmcp.alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_spec
    (self : alloc.vec.Vec model.prompt.PromptMessage) :
    alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result
      self ⦃ (result : core.result.Result model.mrtr.GetPromptResponse model.ErrorData) =>
      result =
        .Ok (.Complete
          { result_type := some model.ResultType.COMPLETE, description := none, messages := self,
            «meta» := none }) ⦄ := by
  simp only [alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result,
    model.GetPromptResult.new, core.convert.IntoFrom.into,
    model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from, bind_ok, WP.spec_ok]

namespace rmcp.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult

/-- **Spec theorem for `<Result<T, ErrorData> as IntoGetPromptResult>::into_get_prompt_result`**
(HS14)

Generic in `T` with its `IntoGetPromptResult` instance (caller code): `self.and_then(|v|
v.into_get_prompt_result())` (lines 115–119; the exact model of `Result::and_then`). `Err(e)`:
`Err(e)` unchanged; `Ok(v)`: the conversion of `v`, which premise `h_value` names `r`. Unlike HS10,
there is no error-branch marking (a prompt result has no `is_error`). The equation
`into_get_prompt_result_ok` covers every outcome of the conversion of `v`, failure and divergence
included. Placement: top-level, `Specs`. Restated as
`Theorems.prompt.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`
(full generated path, precedent B29). -/
@[step]
theorem into_get_prompt_result_spec {T : Type}
    (IntoGetPromptResultInst : handler.server.prompt.IntoGetPromptResult T)
    (self : core.result.Result T model.ErrorData)
    (r : core.result.Result model.mrtr.GetPromptResponse model.ErrorData)
    (h_value : ∀ v, self = .Ok v → IntoGetPromptResultInst.into_get_prompt_result v = ok r) :
    into_get_prompt_result IntoGetPromptResultInst self ⦃
      (result : core.result.Result model.mrtr.GetPromptResponse model.ErrorData) =>
      match self with
      | .Ok _ => result = r
      | .Err e => result = .Err e ⦄ := by
  cases self with
  | Ok v =>
    simp only [into_get_prompt_result, core.result.Result.and_then,
      handler.server.prompt.IntoGetPromptResultResultTErrorData.into_get_prompt_result.closure.Insts.CoreOpsFunctionFnOnceTupleTResultGetPromptResponseErrorData.call_once,
      h_value v rfl, WP.spec_ok]
  | Err e =>
    simp only [into_get_prompt_result, core.result.Result.and_then, WP.spec_ok]

/-- **HS14, the `Ok` branch (caller code)**: for `Ok(v)` the call is exactly the conversion of `v`
(line 117, `Result::and_then`), whatever its outcome (a value, a failure or divergence in the
model). No premise. Placement: top-level, `Specs`. Restated as
`Theorems.prompt.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_ok`. -/
theorem into_get_prompt_result_ok {T : Type}
    (IntoGetPromptResultInst : handler.server.prompt.IntoGetPromptResult T) (v : T) :
    into_get_prompt_result IntoGetPromptResultInst (.Ok v) =
      IntoGetPromptResultInst.into_get_prompt_result v := by
  simp only [into_get_prompt_result, core.result.Result.and_then,
    handler.server.prompt.IntoGetPromptResultResultTErrorData.into_get_prompt_result.closure.Insts.CoreOpsFunctionFnOnceTupleTResultGetPromptResponseErrorData.call_once]

end rmcp.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult
