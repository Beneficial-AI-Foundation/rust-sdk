/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Handler.Server.Tool

@[expose] public section

/-!
# Public API of `crates/rmcp/src/handler/server/tool.rs` (HS06–HS10)

The 7 top-level statements of the five synchronous `IntoCallToolResult` impls, signed off by the
spec owner (Hoang Le Truong) on 2026-12-08 (decision HSS1) with their theorem docstrings, which are
reproduced unchanged, and proved in `formal/proofs/Proofs/Handler/Server/Tool.lean`. HS10's theorem
docstring keeps its pre-classification label "HSR8", now bug H73 (decision HSS5,
`formal/docs/FINDINGS.md`).

| ID | Function | Statement | Guarantee | Assumptions |
|---|---|---|---|---|
| HS06 | `IntoCallToolResult for CallToolResult` | `…CallToolResult.…into_call_tool_result_spec` | `Ok(Complete(self))`, `is_error` unchanged | none |
| HS07 | `IntoCallToolResult for InputRequiredResult` | `…InputRequiredResult.…into_call_tool_result_spec` | `Ok(InputRequired(self))` | none |
| HS08 | `IntoCallToolResult for CallToolResponse` | `…CallToolResponse.…into_call_tool_result_spec` | `Ok(self)` | none |
| HS09 | `IntoCallToolResult for ErrorData` | `…ErrorData.…into_call_tool_result_spec` | `Err(self)` | none |
| HS10 | `IntoCallToolResult for Result<T, E>` | `…Result.…into_call_tool_result_spec` | `Ok(v)`: `v`'s conversion unchanged; `Err(e)`: `e`'s conversion with `Complete(c)` ↦ `Complete(c with is_error = Some(true))`, `InputRequired`/`Task` ↦ `Err(internal_error(..))` (payload dropped), `Err` unchanged (H73) | caller code |
| HS10 | the `Ok` branch | `…into_call_tool_result_ok` | the call equals the conversion of `v`, whatever its outcome | none |
| HS10 | the `Err` branch (`_fail`) | `…into_call_tool_result_fail` | an `Err(e)` whose conversion does not return (fails or diverges): that outcome | caller code |

Premise key **caller code**: the component conversion (the trait instance of `T`, `E`) returns the
value named. Each statement of the form `f x ⦃ result => P ⦄` says that the call does not panic and
that its result satisfies the guarantee. The `_ok` equation gives the outcome of the `Ok` branch,
whatever the conversion of `v` does, and the `_fail` companion the outcome of an `Err` whose
conversion does not return; with HS10's main statement they cover every outcome of a component
conversion.

## Targets

The five synchronous impls of the `pub` trait `IntoCallToolResult` (upstream lines 91–93) for
`CallToolResult` (HS06, lines 101–105), `InputRequiredResult` (HS07, 107–111), `CallToolResponse`
(HS08, 113–117), `ErrorData` (HS09, 119–123) and `Result<T, E>` (HS10, 125–146), all translated from
the unmodified source (`ORIGINAL`). HS10 reaches its component conversions only through the trait
instance parameters, not by a call of HS06–HS09, so all five are top-level. The impls of HS06 and
HS07 (and HS10's `Complete` arm) call V01 and V02 `From<…> for CallToolResponse` (`mrtr.rs`), which
are therefore intermediate (decision HSS2). An impl on a foreign type keeps the full generated path
in its name (precedent B29):
`Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.…`.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (the feature list
of plan Section 15, human decision H1), with `overflow-checks=true` and `debug-assertions=true`;
Charon 0.1.343, Aeneas `nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas
`nightly-2026.12.08-0a8562f`; until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).
Line numbers are upstream `7caec76` unless marked "patched" (the copy with translation patches
01–22).

Definitions used: none; the statements use the translated types and constants (HS10 writes the error
of `ErrorData::internal_error` as the struct with code `model.ErrorCode.INTERNAL_ERROR`, the
borrowed message and no data).

## Not covered

Not translated, so no statement: `parse_json_object` (lines 27–34); `ToolCallContext` with its
`new`, `name`, `request_context` and `AsRequestContext` impl (lines 36–89); the generic
`impl<T: IntoContents> IntoCallToolResult for T` (lines 95–99); the future wrapper
`IntoCallToolResultFut` and its `Future` impl (from line 148); the `CallToolHandler` trait and
`DynCallToolHandler` (from line 184); the extractors `ToolName`, `RequestState`, `InputResponses`,
`Parameters<P>` and `JsonObject` with their `FromContextPart` impls (lines 206–258);
`ToolCallContext::invoke` (from line 260); the adapters and the `impl_for!` handler impls (lines
272–405); and the re-exports of lines 12–15 (`Extension`, `RequestId`, the `schema_for_*` functions
and `ToolRoute`, `ToolRouter`, defined in `handler/server/common.rs` and `router/tool.rs`). The
router that calls these conversions (`ToolRouter::call`) is not a target; its private helper
`into_tool_argument_error` (HS15) is stated in
`formal/proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`. Not covered either: allocation
failure and the side effects of the caller's conversions.

## Provenance

*Proofs.* Each statement is restated as the theorem named in its docstring ("Restated as …"; the
`_ok` equation and the `_fail` companion are named after their spec theorem), proved by the spec
theorem in `formal/proofs/Proofs/Handler/Server/Tool.lean` and followed by the assumptions its proof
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

namespace rmcp.model.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult

/-- **Spec theorem for `<CallToolResult as IntoCallToolResult>::into_call_tool_result`** (HS06)

Exactly `Ok(CallToolResponse::Complete(self))` (lines 101–105: `Ok(self.into())`, the `From` of
`mrtr.rs` lines 115–119), the result unchanged, its `is_error` included (an `Ok` of a
`CallToolResult::error` stays an error result). No premise. Placement: top-level, `Specs`.
Restated as
`Theorems.tool.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`. -/
theorem
    _root_.Theorems.tool.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result
    (self : model.CallToolResult) :
    model.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result self ⦃
      (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      result = .Ok (.Complete self) ⦄ :=
  rmcp.model.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_spec
    self

/--
info: 'Theorems.tool.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result

end rmcp.model.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult

namespace rmcp.model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult

/-- **Spec theorem for `<InputRequiredResult as IntoCallToolResult>::into_call_tool_result`**
(HS07)

Exactly `Ok(CallToolResponse::InputRequired(self))` (lines 107–111; `mrtr.rs` lines 121–125). No
premise. Placement: top-level, `Specs`. Restated as
`Theorems.tool.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`. -/
theorem
    _root_.Theorems.tool.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result
    (self : model.mrtr.InputRequiredResult) :
    model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result
      self ⦃ (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      result = .Ok (.InputRequired self) ⦄ :=
  rmcp.model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_spec
    self

/--
info: 'Theorems.tool.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result

end rmcp.model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult

namespace rmcp.model.mrtr.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult

/-- **Spec theorem for `<CallToolResponse as IntoCallToolResult>::into_call_tool_result`** (HS08)

Exactly `Ok(self)` (lines 113–117), every variant unchanged (`Complete`, `InputRequired`, `Task`).
No premise. Placement: top-level, `Specs`. Restated as
`Theorems.tool.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`. -/
theorem
    _root_.Theorems.tool.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result
    (self : model.mrtr.CallToolResponse) :
    model.mrtr.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result
      self ⦃ (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      result = .Ok self ⦄ :=
  rmcp.model.mrtr.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_spec
    self

/--
info: 'Theorems.tool.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result

end rmcp.model.mrtr.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult

namespace rmcp.model.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult

/-- **Spec theorem for `<ErrorData as IntoCallToolResult>::into_call_tool_result`** (HS09)

Exactly `Err(self)` (lines 119–123): a protocol error, unchanged (code, message and data). No
premise. Placement: top-level, `Specs`. Restated as
`Theorems.tool.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`. -/
theorem _root_.Theorems.tool.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result
    (self : model.ErrorData) :
    model.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result self ⦃
      (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      result = .Err self ⦄ :=
  rmcp.model.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_spec self

/--
info: 'Theorems.tool.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result

end rmcp.model.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult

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
theorem _root_.Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result
    {T E : Type} (IntoCallToolResultInst : handler.server.tool.IntoCallToolResult T)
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
        | .Err e => result = .Err e ⦄ :=
  rmcp.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_spec
    IntoCallToolResultInst IntoCallToolResultInst1 self r h_component

/--
info: 'Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result

/-- **HS10, the `Ok` branch (caller code)**: for `Ok(value)` the call is exactly the conversion of
`value` (line 128, `Ok(value) => value.into_call_tool_result()`), whatever its outcome (a value, a
failure or divergence in the model), unchanged. No premise. Placement: top-level, `Specs`. Restated
as
`Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_ok`
(full generated path, precedent B29). -/
theorem _root_.Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_ok
    {T E : Type} (IntoCallToolResultInst : handler.server.tool.IntoCallToolResult T)
    (IntoCallToolResultInst1 : handler.server.tool.IntoCallToolResult E) (value : T) :
    into_call_tool_result IntoCallToolResultInst IntoCallToolResultInst1 (.Ok value) =
      IntoCallToolResultInst.into_call_tool_result value :=
  rmcp.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_ok
    IntoCallToolResultInst IntoCallToolResultInst1 value

/--
info: 'Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_ok

/-- **HS10 failure companion, the `Err` branch (caller code)**: for `Err(error)`, if the conversion
of `error` does not return (it fails or diverges in the model), the call is exactly that outcome
(line 129, `error.into_call_tool_result()`, before the `match` of lines 129–143). Placement:
top-level, `Specs`. Restated as
`Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_fail`
(full generated path, precedent B29). -/
theorem _root_.Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_fail
    {T E : Type} (IntoCallToolResultInst : handler.server.tool.IntoCallToolResult T)
    (IntoCallToolResultInst1 : handler.server.tool.IntoCallToolResult E) (error : E)
    (h_component : ∀ r, IntoCallToolResultInst1.into_call_tool_result error ≠ ok r) :
    into_call_tool_result IntoCallToolResultInst IntoCallToolResultInst1 (.Err error) =
      IntoCallToolResultInst1.into_call_tool_result error :=
  rmcp.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_fail
    IntoCallToolResultInst IntoCallToolResultInst1 error h_component

/--
info: 'Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result_fail

end rmcp.core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult
