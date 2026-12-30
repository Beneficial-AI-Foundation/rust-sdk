/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Handler.Server.Prompt

@[expose] public section

/-!
# Public API of `crates/rmcp/src/handler/server/prompt.rs` (HS11–HS14)

The 5 top-level statements of the four `IntoGetPromptResult` impls, signed off by the spec owner
(Hoang Le Truong) on 2026-12-08 (decision HSS1) with their theorem docstrings, which are reproduced
unchanged, and proved in `formal/proofs/Proofs/Handler/Server/Prompt.lean`. No bug of the cycle
(H67–H76, decision HSS5) concerns these impls.

| ID | Function | Statement | Guarantee | Assumptions |
|---|---|---|---|---|
| HS11 | `IntoGetPromptResult for GetPromptResult` | `…GetPromptResult.…into_get_prompt_result_spec` | `Ok(Complete(self))` | none |
| HS12 | `IntoGetPromptResult for InputRequiredResult` | `…InputRequiredResult.…into_get_prompt_result_spec` | `Ok(InputRequired(self))` | none |
| HS13 | `IntoGetPromptResult for Vec<PromptMessage>` | `…VecPromptMessage.…into_get_prompt_result_spec` | `Ok(Complete({COMPLETE, no description, self, no meta}))` | none |
| HS14 | `IntoGetPromptResult for Result<T, ErrorData>` | `…ResultTErrorData.…into_get_prompt_result_spec` | `Ok(v)`: `v`'s conversion; `Err(e)`: `Err(e)` | caller code |
| HS14 | the `Ok` branch | `…into_get_prompt_result_ok` | the call equals the conversion of `v`, whatever its outcome | none |

Premise key **caller code**: the conversion of `T` (its trait instance) returns the value named; the
`Err` branch calls no caller code. Each statement of the form `f x ⦃ result => P ⦄` says that the
call does not panic and that its result satisfies the guarantee; the `_ok` equation gives the
outcome of the `Ok` branch, whatever the conversion of `v` does.

## Targets

The four impls of the `pub` trait `IntoGetPromptResult` (upstream lines 93–95) for `GetPromptResult`
(HS11, lines 97–101), `InputRequiredResult` (HS12, 103–107), `Vec<PromptMessage>` (HS13, 109–113)
and `Result<T, ErrorData>` (HS14, 115–119), all translated from the unmodified source (`ORIGINAL`).
HS14 reaches its component conversion only through the trait instance parameter, so all four are
top-level. They call V05 and V06 `From<…> for GetPromptResponse` (`mrtr.rs`), which are therefore
intermediate (decision HSS2), and HS13 calls MH15 `GetPromptResult::new` (`model.rs`), already
intermediate as the callee of MH14 `Default` (`model.rs` line 4561); HS13's statement writes the
result as the struct, so it names no intermediate function. An impl on a foreign type keeps the full
generated path in its name (precedent B29): `Theorems.prompt.alloc.vec.VecPromptMessage.…`,
`Theorems.prompt.core.result.ResultTErrorData.…`.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (the feature list
of plan Section 15, human decision H1), with `overflow-checks=true` and `debug-assertions=true`;
Charon 0.1.343, Aeneas `nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas
`nightly-2026.12.08-0a8562f`; until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).
Line numbers are upstream `7caec76` unless marked "patched" (the copy with translation patches
01–22).

Definitions used: none beyond the translated types and the translated constant
`model.ResultType.COMPLETE`.

## Not covered

Not translated, so no statement: the module doc (lines 1–5); `PromptContext` with its `new` and
`AsRequestContext` impl (from line 24); the `GetPromptHandler` trait and `DynGetPromptHandler` (from
line 58); the adapter types (lines 80–90); the future wrapper `IntoGetPromptResultFut` and its
`Future` impl (from line 122); the extractors `PromptName` and `Parameters<P>` with their
`FromContextPart` impls (from line 160); the `impl_prompt_handler_for!` handler impls (lines
193–337); `cached_arguments_from_schema` (from line 342); and the re-exports of line 14
(`Extension`, `RequestId`). The router that calls these conversions (`PromptRouter::get_prompt`,
`handler/server/router/prompt.rs`) is not a target (its registration API is: PRR01–PRR12,
`Specs.Handler.Server.Router.Prompt`). Not covered either: allocation failure and the side effects
of the caller's conversion.

## Provenance

*Proofs.* Each statement is restated as the theorem named in its docstring ("Restated as …"; the
`_ok` equation is named after its spec theorem), proved by the spec theorem in
`formal/proofs/Proofs/Handler/Server/Prompt.lean` and followed by the assumptions its proof depends
on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace of the
function (`theorem _root_.Theorems.…`), so that the statement text is unchanged; statement identity
with the signed-off draft (decision HSS1) was checked mechanically (comments stripped, whitespace
normalised).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

namespace rmcp.model.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult

/-- **Spec theorem for `<GetPromptResult as IntoGetPromptResult>::into_get_prompt_result`**
(HS11)

Exactly `Ok(GetPromptResponse::Complete(self))` (lines 97–101; `mrtr.rs` lines 153–157), the
result unchanged. No premise. Placement: top-level, `Specs`. Restated as
`Theorems.prompt.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`. -/
theorem
    _root_.Theorems.prompt.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result
    (self : model.GetPromptResult) :
    model.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result
      self ⦃ (result : core.result.Result model.mrtr.GetPromptResponse model.ErrorData) =>
      result = .Ok (.Complete self) ⦄ :=
  rmcp.model.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_spec
    self

/--
info: 'Theorems.prompt.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result

end rmcp.model.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult

namespace rmcp.model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult

/-- **Spec theorem for `<InputRequiredResult as IntoGetPromptResult>::into_get_prompt_result`**
(HS12)

Exactly `Ok(GetPromptResponse::InputRequired(self))` (lines 103–107; `mrtr.rs` lines 159–163). No
premise. Placement: top-level, `Specs`. Restated as
`Theorems.prompt.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`. -/
theorem
    _root_.Theorems.prompt.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result
    (self : model.mrtr.InputRequiredResult) :
    model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result
      self ⦃ (result : core.result.Result model.mrtr.GetPromptResponse model.ErrorData) =>
      result = .Ok (.InputRequired self) ⦄ :=
  rmcp.model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_spec
    self

/--
info: 'Theorems.prompt.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result

end rmcp.model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult

namespace rmcp.alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult

/-- **Spec theorem for `<Vec<PromptMessage> as IntoGetPromptResult>::into_get_prompt_result`**
(HS13)

Exactly `Ok(GetPromptResponse::Complete(g))` with `g` the result of `GetPromptResult::new(self)`
(lines 109–113; `model.rs` lines 4567–4574): `result_type` `Some(ResultType::COMPLETE)`, no
description, the messages unchanged (any vector, also empty), no meta. Written as the struct, so
that the statement names no intermediate function. No premise. Placement: top-level, `Specs`.
Restated as
`Theorems.prompt.alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result`
(full generated path, precedent B29). -/
theorem
    _root_.Theorems.prompt.alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result
    (self : alloc.vec.Vec model.prompt.PromptMessage) :
    alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result
      self ⦃ (result : core.result.Result model.mrtr.GetPromptResponse model.ErrorData) =>
      result =
        .Ok (.Complete
          { result_type := some model.ResultType.COMPLETE, description := none, messages := self,
            «meta» := none }) ⦄ :=
  rmcp.alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_spec
    self

/--
info: 'Theorems.prompt.alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result

end rmcp.alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult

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
theorem _root_.Theorems.prompt.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result
    {T : Type} (IntoGetPromptResultInst : handler.server.prompt.IntoGetPromptResult T)
    (self : core.result.Result T model.ErrorData)
    (r : core.result.Result model.mrtr.GetPromptResponse model.ErrorData)
    (h_value : ∀ v, self = .Ok v → IntoGetPromptResultInst.into_get_prompt_result v = ok r) :
    into_get_prompt_result IntoGetPromptResultInst self ⦃
      (result : core.result.Result model.mrtr.GetPromptResponse model.ErrorData) =>
      match self with
      | .Ok _ => result = r
      | .Err e => result = .Err e ⦄ :=
  rmcp.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_spec
    IntoGetPromptResultInst self r h_value

/--
info: 'Theorems.prompt.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result

/-- **HS14, the `Ok` branch (caller code)**: for `Ok(v)` the call is exactly the conversion of `v`
(line 117, `Result::and_then`), whatever its outcome (a value, a failure or divergence in the
model). No premise. Placement: top-level, `Specs`. Restated as
`Theorems.prompt.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_ok`. -/
theorem _root_.Theorems.prompt.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_ok
    {T : Type} (IntoGetPromptResultInst : handler.server.prompt.IntoGetPromptResult T) (v : T) :
    into_get_prompt_result IntoGetPromptResultInst (.Ok v) =
      IntoGetPromptResultInst.into_get_prompt_result v :=
  rmcp.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_ok
    IntoGetPromptResultInst v

/--
info: 'Theorems.prompt.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_ok' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result_ok

end rmcp.core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult
