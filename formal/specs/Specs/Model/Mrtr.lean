/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Model.Mrtr

@[expose] public section

/-!
# Public API of `crates/rmcp/src/model/mrtr.rs`: the MRTR model (V01–V14)

The 21 top-level statements of the MRTR model, signed off by the spec owner on 2026-12-01
(decision VS1) and proved in `formal/proofs/Proofs/Model/Mrtr.lean`; the three statements that
mention the intermediate V11 `InputRequiredResult::new` (`InputRequiredResult.new_spec`,
`from_input_requests_eq_new`, `from_request_state_eq_new`) are restated in
`formal/proofs/Proofs/Internal/Model/Mrtr.lean`. The theorem docstrings below are the signed-off
text, with the bug numbers of decision VS2 added.

## Targets and placement

The 14 targets are the `From` impls of the three MRTR outcome enums (V01–V10, upstream lines
115–205) and the constructors and builder of `InputRequiredResult` (V11–V14, lines 292–318).
All are translated from the unmodified source (`ORIGINAL`). Lines are those of
`crates/rmcp/src/model/mrtr.rs` at upstream `7caec76`; no translation patch touches `mrtr.rs`, so
the generated `Source:` lines of `Rmcp/Funs.lean` equal them. The constant
`ResultType::INPUT_REQUIRED` is `model.rs` line 1034 upstream (generated `Source:` line 1036, two
higher because of patch 01, hunk at `model.rs` line 16); it is the translated global
`model.ResultType.INPUT_REQUIRED := alloc.borrow.Cow.Borrowed (toStr "input_required")`, and
the statements use it by name.

Placement (computed from the bodies in `Rmcp/Funs.lean`): V11 `InputRequiredResult::new` is
called by V12 (line 305) and V13 (line 310), so V11 is **intermediate** (`Internal`); no other
target is called by a translated function, so V01–V10, V12–V14 are **top-level** (`Specs`). The
compositions V12 = V11 and V13 = V11 ∘ `into` mention V11, so they are `Internal`.

| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| V01 | `From<CallToolResult> for CallToolResponse` | `CallToolResponse.Insts.CoreConvertFromCallToolResult.from_spec` | `Complete r` | none | Specs |
| V02 | `From<InputRequiredResult> for CallToolResponse` | `CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from_spec` | `InputRequired r` | none | Specs |
| V03 | `From<CallToolResponse> for ServerResult` | `ServerResult.Insts.CoreConvertFromCallToolResponse.from_spec` | per variant: `CallToolResult`, `InputRequiredResult`, `CreateTaskResult` of the payload (R6, R7) | none | Specs |
| V04 | `From<CreateTaskResult> for CallToolResponse` | `CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from_spec` | `Task r` | none | Specs |
| V05 | `From<GetPromptResult> for GetPromptResponse` | `GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from_spec` | `Complete r` | none | Specs |
| V06 | `From<InputRequiredResult> for GetPromptResponse` | `GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from_spec` | `InputRequired r` | none | Specs |
| V07 | `From<GetPromptResponse> for ServerResult` | `ServerResult.Insts.CoreConvertFromGetPromptResponse.from_spec` | per variant: `GetPromptResult`, `InputRequiredResult` of the payload (R6, R7) | none | Specs |
| V08 | `From<ReadResourceResult> for ReadResourceResponse` | `ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from_spec` | `Complete r` | none | Specs |
| V09 | `From<InputRequiredResult> for ReadResourceResponse` | `ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from_spec` | `InputRequired r` | none | Specs |
| V10 | `From<ReadResourceResponse> for ServerResult` | `ServerResult.Insts.CoreConvertFromReadResourceResponse.from_spec` | per variant: `ReadResourceResult`, `InputRequiredResult` of the payload (R6, R7) | none | Specs |
| V11 | `InputRequiredResult::new` | `InputRequiredResult.new_spec` | exactly the struct: `result_type` `INPUT_REQUIRED`, both options unchanged, `meta` `None` (R1, R2, R5) | none | Internal |
| V12 | `InputRequiredResult::from_input_requests` | `InputRequiredResult.from_input_requests_spec` | exactly the struct with `input_requests := Some(m)`, `request_state`, `meta` `None` (R3, R5, R8) | none | Specs |
| V13 | `InputRequiredResult::from_request_state` | `InputRequiredResult.from_request_state_spec` | exactly the struct with `request_state := Some(into)`, `input_requests`, `meta` `None` (R3, R5) | caller code | Specs |
| V13 | `InputRequiredResult::from_request_state` | `InputRequiredResult.from_request_state_fail` | a failing conversion is the outcome | caller code | Specs |
| V14 | `InputRequiredResult::with_meta` | `InputRequiredResult.with_meta_spec` | `meta := Some(m)`, others unchanged (R4, R5) | none | Specs |
| V03 ∘ V01 | `ServerResult::from(CallToolResponse::from(r))` | `ServerResult.from_callToolResponse_from_callToolResult` | `ok (CallToolResult r)` | none | Specs |
| V03 ∘ V02 | idem, `InputRequiredResult` | `ServerResult.from_callToolResponse_from_inputRequiredResult` | `ok (InputRequiredResult r)` (R6) | none | Specs |
| V03 ∘ V04 | idem, `CreateTaskResult` | `ServerResult.from_callToolResponse_from_createTaskResult` | `ok (CreateTaskResult r)` | none | Specs |
| V07 ∘ V05 | `ServerResult::from(GetPromptResponse::from(r))` | `ServerResult.from_getPromptResponse_from_getPromptResult` | `ok (GetPromptResult r)` | none | Specs |
| V07 ∘ V06 | idem, `InputRequiredResult` | `ServerResult.from_getPromptResponse_from_inputRequiredResult` | `ok (InputRequiredResult r)` (R6) | none | Specs |
| V10 ∘ V08 | `ServerResult::from(ReadResourceResponse::from(r))` | `ServerResult.from_readResourceResponse_from_readResourceResult` | `ok (ReadResourceResult r)` | none | Specs |
| V10 ∘ V09 | idem, `InputRequiredResult` | `ServerResult.from_readResourceResponse_from_inputRequiredResult` | `ok (InputRequiredResult r)` (R6) | none | Specs |
| V12 = V11 | `from_input_requests(m)` vs `new(Some(m), None)` | `InputRequiredResult.from_input_requests_eq_new` | the same `Result` (definitional) | none | Internal |
| V13 = V11 ∘ `into` | `from_request_state(s)` vs `new(None, Some(s.into()))` | `InputRequiredResult.from_request_state_eq_new` | the same `Result`, for every instance and argument, a diverging conversion included (definitional) | none | Internal |

So 14 targets, 1 failure companion (V13) and 9 compositions: 24 statements; 3 `Internal`
(`new_spec`, `from_input_requests_eq_new`, `from_request_state_eq_new`), 21 `Specs`. Names are
relative to `rmcp.model.mrtr` (V01, V02, V04–V06, V08, V09, V11–V14) or `rmcp.model` (V03, V07,
V10 and the `ServerResult` compositions); the restated theorem is
`Theorems.mrtr.<Statement>` without `_spec` (the `ServerResult` ones
`Theorems.mrtr.ServerResult.…`).

## What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). No target returns a Rust `Result`. Every
postcondition determines the result: a whole-value equality, in V03, V07, V10 with a `match` on the
input whose arms are one value each. The `match` form is chosen (as for B23–B25 `as_text` …,
`content.rs`, and U18 `with_mime_type`, `resource.rs`) because a caller holding an arbitrary
response can `step` through one statement without a case split first, and the arms reduce by
`simp` as soon as the variant is known; per-variant equalities would need three (resp. two)
statements whose premises restate the variant. The compositions V03 ∘ V01 … V10 ∘ V09 give the
per-variant reading directly for the values the wrapping `From` impls build.

The only failure of the models is a failing caller `Into` conversion in V13 (line 310), excluded by
the caller-code premise; `from_request_state_fail` states the `fail e` case. A diverging conversion
is covered only by `from_request_state_eq_new`, which equates `from_request_state` with `into`
followed by `new` for every result of the conversion (`ok`, `fail` or `div`). Every other target
is `ok` of a constructor or struct literal.

## Premises (caller must ensure)

* **caller code** (`h_request_state_into`, V13): the caller's `Into<String>` conversion returns
  the value the hypothesis names, following lead decision QR4 for `task.rs` Q01/Q02
  (`formal/docs/DECISIONS.md`, row QD1–QD3; as P03, P11 of `prompt.rs`). The `Into` instance is
  quantified over; no model of a `From` impl is used for it. Side effects of the conversion are
  not described.
* No other premise.

## External models used

None. The targets call only the caller's `Into` instance (V13) and V11 (V12, V13), and read the
translated global `model.ResultType.INPUT_REQUIRED` (V11). The payload types
(`CallToolResult`, `CreateTaskResult`, `GetPromptResult`, `ReadResourceResult`,
`InputRequiredResult`, and the opaque `mrtr::InputRequest` inside the `BTreeMap`, decision QD1) are
only moved, never inspected. No statement reaches a native-code assumption.

## Not covered

Allocation failure; the drop of a deeply nested replaced `_meta` (an `Option<MetaObject>` map of
`Value`s) in V14 `with_meta` (line 315), on the success path, which recurses and may overflow the
stack (a stated exception of the trust base, listed in `formal/docs/TRUSTED_BASE.md`, "Stated
exceptions of the external models", entry "`mrtr.rs` model", decision VD1, as for P05 under
decision PD1; drop glue is not modelled), so no theorem states it; after a panic in the caller's
`into` (V13), the unwinding drop of the argument, where the Lean result is already `fail`; caller
`Into` side effects; the 20 `ts_union!` `From<X> for ServerResult` impls of `model.rs` (translated,
not targets, human decision VD2), in particular `From<InputRequiredResult> for ServerResult`,
which the three `InputRequired` compositions coincide with but do not mention;
`PartialEq for InputRequest` (lines 78–85), the custom `Deserialize for InputRequiredResult`
(lines 251–290), the derived `Debug`, `Clone`, `Serialize`, `Deserialize` (and, with feature
`schemars`, `JsonSchema`) impls (lines 62–64, 103, 144, 175, 225–227) with their `camelCase`,
`_meta` renames and `skip_serializing_if` attributes (lines 226, 234, 240, 244); the constant
`DEFAULT_MRTR_MAX_ROUNDS` (line 53); upstream's serde tests (see "Rust tests").

## Bugs and recorded behaviours (decision VS2)

Stated exactly; signed off and proved 2026-12-01 (decision VS1). Classified on 2026-12-01
(decision VS2): R1 is bug **H40**, R2 is bug **H41** and R8 is bug **H42**, all three of low
severity (`formal/docs/FINDINGS.md`, "Bugs found"); R3–R7 are recorded behaviours, not bugs.

* **R1** (bug H40, low severity; `new(None, None)` builds a value that violates the type's
  documented invariant): the type doc says "At least one of `input_requests` or `request_state` MUST
  be present" (lines 210–211), and the crate's own `Deserialize` rejects a value with both absent
  (lines 277–281; upstream test `rejects_missing_input_requests_and_request_state`, lines 460–471).
  `new` (lines 294–301) stores both `Option`s unchanged with no check, so `new(None, None)` is `ok`
  of `{result_type: INPUT_REQUIRED, input_requests: None, request_state: None, meta: None}`; its
  `Serialize` output omits both fields (`skip_serializing_if`, lines 234, 240), so the crate cannot
  read back what it writes. The struct is `#[non_exhaustive]` (line 228), so outside the crate `new`
  is the only constructor that can build such a value (besides assigning the `pub` fields of an
  existing value, lines 231–245). Wire effect, checked empirically on `7caec76` with `serde_json`:
  `to_value(new(None, None))` is `{"resultType":"input_required"}`; read as `InputRequiredResult` it
  is rejected (lines 277–281), but read as the untagged `ServerResult` (`ts_union!`, `model.rs`
  lines 5008–5034) it is accepted as the last variant, `ServerResult::CustomResult` (`model.rs` line
  5032); likewise with a `_meta` field after `with_meta`. From reading the code: the rmcp client's
  `call_tool_once`, `get_prompt_once` and `read_resource_once` (`service/client.rs` lines 1475–1495,
  1627–1645, 1649–1697) then reach the arm `_ => Err(ServiceError::UnexpectedResponse)` (lines 1493,
  1643, 1695), not the `InputRequired` arm; the server-side gate on an `InputRequiredResult`
  (`handler/server.rs` lines 308–313) checks only the negotiated protocol version, not the
  continuation fields, so the server sends the value. `new_spec` (V11) with `input_requests :=
  none`, `request_state := none`.
* **R2** (bug H41, low severity, documentation; `new` doc says "both"): the doc of `new` reads
  "Creates a new `InputRequiredResult` with both input requests and request state" (line 293), but
  both parameters are `Option`s (line 294) and are stored as given: either or both may be `None`.
  `new_spec` (V11).
* **R3** (recorded behaviour; no validation of the continuation fields): `from_request_state`
  stores the converted string unchanged (line 310), including the empty string, which the
  `Deserialize` accepts (it checks only `is_none`, line 277) and with which the rmcp client
  retries (`prepare_input_required_retry`, `service/client.rs` lines 2311 and 2325–2328, passes
  `Some("")` on as the next `request_state`); `from_input_requests` stores the map unchanged
  (line 305) and its keys are not checked (any `String`). The empty map is R8.
  `from_input_requests_spec` (V12), `from_request_state_spec` (V13), for arbitrary arguments.
* **R4** (recorded behaviour; `with_meta` replaces, does not merge): `with_meta` sets `meta` to
  `Some(meta)` (line 315), discarding a previous `_meta` map whole, not merged key by key; there is
  no way to reset it to `None` (the argument is a `MetaObject`, not an `Option`). As R3 of
  `prompt.rs` (recorded behaviour, decision PS2). `with_meta_spec` (V14).
* **R5** (recorded behaviour; `result_type` is fixed by the constructors, not re-established by
  the builder): `new`, and through it V12, V13, always set `result_type` to
  `ResultType::INPUT_REQUIRED` (line 296); `with_meta` keeps the `result_type` of `self` (line
  315 assigns only `meta`), so a value whose `pub` field `result_type` (line 231) was changed keeps
  the changed discriminator. Wire effect, checked empirically on `7caec76` with `serde_json`: after
  `result_type = ResultType::COMPLETE` on `from_request_state("s")`, the JSON
  `{"requestState":"s","resultType":"complete"}` is rejected as `InputRequiredResult` (lines
  268–275: `resultType` must be `"input_required"`) and read as `ServerResult::CustomResult` in
  the untagged `ServerResult` (`model.rs` lines 5008–5034), so, from reading the code, the rmcp
  client's `*_once` calls answer `ServiceError::UnexpectedResponse` as in R1. With neither
  continuation field set (`new(None, None)`, then `result_type = ResultType::COMPLETE`), the JSON
  `{"resultType":"complete"}` reads through `ServerResult` as `ServerResult::TaskAckResult`
  (`model.rs` line 5030; its `Deserialize`, `task.rs` lines 392–415, with `deny_unknown_fields`,
  line 398, excludes only extra fields), not `CustomResult`, checked empirically on `7caec76` with
  `serde_json` (features `server`, `client`); the client still gets `UnexpectedResponse`.
  `new_spec` (V11), `from_input_requests_spec`, `from_request_state_spec`, `with_meta_spec`
  (V12–V14).
* **R6** (recorded behaviour; the request kind is lost in `ServerResult`): V03, V07 and V10 map
  their `InputRequired` variant to the same `ServerResult::InputRequiredResult` (lines 131, 169,
  200–202), so the three compositions `…_from_inputRequiredResult` give the same value for the same
  `InputRequiredResult`, and from a `ServerResult` one cannot tell whether it answered
  `tools/call`, `prompts/get` or `resources/read`; the rmcp client still recovers the kind from
  its own call site (`call_tool_once`, `get_prompt_once`, `read_resource_once` map
  `ServerResult::InputRequiredResult` back to the matching `*Response`, `service/client.rs` lines
  1488–1490, 1640–1642, 1692–1694). Each of V03, V07, V10 alone is injective (the
  payload is moved unchanged into a variant determined by the input variant), so nothing else is
  lost. The doc rule "Servers MUST NOT send this for any other request" (line 214) is not enforced
  by these impls (nor by the type `ServerResult`, which has the variant and a `ts_union!` `From`,
  not targets). `ServerResult.Insts.CoreConvertFrom…Response.from_spec` (V03, V07, V10) and the
  three `…_from_inputRequiredResult` compositions.
* **R7** (recorded behaviour; the wrappers do not check the `result_type` discriminator of the
  payload): V01, V05, V08 wrap a `CallToolResult`, `GetPromptResult`, `ReadResourceResult` whose
  `result_type : Option<ResultType>` may be anything (`None`, `"complete"`, `"input_required"`,
  `"task"`, unknown) into `Complete` (lines 117, 155, 186); V04 wraps a `CreateTaskResult` whose
  `result_type` need not be `"task"` into `Task` (line 139); V02, V06, V09 wrap an
  `InputRequiredResult` whatever its `result_type` (lines 123, 161, 192); V03, V07, V10 pass the
  payload on unchanged. Wire effect, checked empirically on `7caec76` with `serde_json` (features
  `server`, `client`): `CallToolResult::success(vec![])` (`model.rs` lines 4241–4249) with
  `result_type = Some(ResultType::INPUT_REQUIRED)`, passed through V01 then V03, serialises to
  `{"content":[],"isError":false,"resultType":"input_required"}`, which reads back as
  `ServerResult::CustomResult` (likewise with `ResultType::TASK`); from reading the code,
  `call_tool_once` then reaches `_ => Err(ServiceError::UnexpectedResponse)` (`service/client.rs`
  line 1493). The server's post-processing (`handler/server.rs` lines 315–321) leaves such a
  `CallToolResult` unchanged: `fill_missing_cache_hints` (version `2026-07-28` or later,
  `model.rs` lines 5112–5140) returns at its `_ => return` arm (line 5131), and
  `strip_result_type_for_legacy_peer` (older versions, lines 5068–5083) removes only a
  `"complete"` discriminator (line 5082). Every `from_spec` above, for arbitrary payloads.
* **R8** (bug H42, low severity; the empty map is accepted by the crate's
  `Deserialize` but rejected by the crate's own client): `from_input_requests` stores the
  map unchanged (line 305), so `from_input_requests(BTreeMap::new())` is `ok` of a value with
  `input_requests: Some({})`, `request_state: None`, serialised as
  `{"inputRequests":{},"resultType":"input_required"}`. The crate's `Deserialize` accepts it (it
  checks only `is_none`, line 277), but the client's MRTR loop rejects it:
  `prepare_input_required_retry` (`service/client.rs` lines 2302–2328, called by
  `call_tool_with_mrtr_max_rounds`, `get_prompt_with_mrtr_max_rounds`,
  `read_resource_with_mrtr_max_rounds` at lines 2197, 2246, 2292) computes `had_input_requests`
  with `is_some_and(|requests| !requests.is_empty())` (lines 2307–2310) and, as it is `false` and
  `request_state` is `None`, returns `Err(ServiceError::UnexpectedResponse)` (lines 2311–2313).
  From reading the code; the `*_once` calls (R6) still return the `InputRequired` variant.
  `from_input_requests_spec` (V12) with the empty map.

Doc observation (no statement): the module doc (lines 18–20) says an `InputRequiredResult`
reaches only peers that negotiated protocol version `2026-07-28` or newer; V03, V07, V10 do not
check the version. The check is the server-side gate of `handler/server.rs` lines 308–313, which
turns a `ServerResult::InputRequiredResult` into an `invalid_request` error unless the negotiated
version is `2026-07-28` or later (not a target).

## Rust tests

Upstream `mod tests` (lines 320–558): `constructors::from_request_state_sets_state_only` (lines
529–535) runs V13 with `&str` (V11 through it): `result_type` `INPUT_REQUIRED`, `input_requests`
`None`, `request_state` `Some("opaque")` (`from_request_state_spec` on that vector);
`constructors::from_input_requests_sets_requests_only` (lines 538–556) runs V12: `input_requests`
`Some`, `request_state` `None` (`from_input_requests_spec`, partially). The other tests check
`ResultType` and the serde impls, which no statement covers. No test of upstream's `mod tests`
runs V01–V10 or V14.

Outside `mod tests`: the doctest of `InputRequiredResult` (lines 218–224) runs V13 with a `&str`
(`input_requests` `None`, `request_state` `Some("opaque-server-state")`). The integration tests
of `crates/rmcp/tests/` (not run by the translation's `cargo test --lib`) run V11 and V13 as
fixtures: `test_mrtr_behavior.rs` calls `new(Some(requests), Some(…))` at lines 73, 167, 199,
206, 630 and `from_request_state("so-1")`, `from_request_state("so-2")` at lines 183–184, the
results converted with `.into()` to the handler's `CallToolResponse`, `GetPromptResponse` or
`ReadResourceResponse` return type (V01, V02, V05, V06, V08, V09) and then by the server with
`ServerResult::from` (`handler/server.rs` lines 161, 177, 248: V07, V10, V03);
`test_abandoned_request_cancel.rs` calls `new(Some(requests), Some("state".into()))` at line 71
(V11). They check the MRTR round trip, not the values of these statements. No test runs V14 or
`new(None, None)` (R1), or `from_input_requests` with the empty map (R8); no translation patch 02
test covers `mrtr.rs`. No Rust test for the `_fail` companion (a failing `Into` is caller code).

## Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.mrtr.<Type>.<function>` (the
`ServerResult` ones `Theorems.mrtr.ServerResult.…`; compositions and companions keep the name of
their statement), proved by its spec theorem in `formal/proofs/Proofs/Model/Mrtr.lean` (function
spec theorems `rmcp.model.mrtr.<Type>.<function>_spec` and
`rmcp.model.ServerResult.Insts.<impl>.from_spec`, companions and compositions under the name of
their statement), and followed by the assumptions its proof depends on, checked by `#print axioms`
under `#guard_msgs`. The restated text is that of the signed-off statements; the restatements stay
in the namespace of the draft (`rmcp.model.mrtr`, `rmcp.model.ServerResult`; `theorem
_root_.Theorems.…`), so that the statement text is unchanged.

*Sign-off.* The 24 statements (21 here, 3 in `formal/proofs/Proofs/Internal/Model/Mrtr.lean`):
signed off by the spec owner (Hoang Le Truong) on 2026-12-01 (decision VS1) and proved; drafted by
AI (Claude Code `mcp-spec`, `claude-opus-5-5`). R1, R2 and R8 are bugs H40, H41, H42, all of
low severity; R3–R7 are recorded behaviours (decision VS2).

*Definitions:* none beyond plain Lean. *External models used*: none (see above). No statement
reaches a native-code assumption.

*Linkage and line citations.* "line" is `crates/rmcp/src/model/mrtr.rs` at upstream `7caec76`. No
translation patch touches `mrtr.rs`, so the generated `Source:` lines equal the upstream lines; all
14 targets are translated from the unmodified source (`ORIGINAL`, decision VD1), certified by the
linkage check.

*Translated configuration.*
The proofs hold only for it: target `x86_64-unknown-linux-gnu`, `--no-default-features` with
the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan
Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan Section 1); the
working-tree translation of upstream `7caec76` with translation patches applied in order.
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statement; theorem named in full

namespace rmcp.model.mrtr

/-! ## V01, V02, V04: `CallToolResponse` (upstream lines 102–141) -/

/-- **Spec theorem for `<rmcp::model::mrtr::CallToolResponse as From<CallToolResult>>::from`**
(V01)

Exactly `CallToolResponse::Complete(result)` (line 117), the payload unchanged (its `result_type`
not checked, R7). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from
    (result : model.CallToolResult) :
    rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from result ⦃
      (response : model.mrtr.CallToolResponse) =>
      response = .Complete result ⦄ :=
  rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from_spec result

/--
info: 'Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from

/-- **Spec theorem for
`<rmcp::model::mrtr::CallToolResponse as From<InputRequiredResult>>::from`** (V02)

Exactly `CallToolResponse::InputRequired(result)` (line 123), the payload unchanged (R7). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from
    (result : model.mrtr.InputRequiredResult) :
    rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from result ⦃
      (response : model.mrtr.CallToolResponse) =>
      response = .InputRequired result ⦄ :=
  rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from_spec result

/--
info: 'Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from

/-- **Spec theorem for `<rmcp::model::mrtr::CallToolResponse as From<CreateTaskResult>>::from`**
(V04)

Exactly `CallToolResponse::Task(result)` (line 139), the payload unchanged (its `result_type`
need not be `"task"`, R7). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from
    (result : model.task.CreateTaskResult) :
    rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from result ⦃
      (response : model.mrtr.CallToolResponse) =>
      response = .Task result ⦄ :=
  rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from_spec result

/--
info: 'Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from

/-! ## V05, V06: `GetPromptResponse` (upstream lines 143–163) -/

/-- **Spec theorem for `<rmcp::model::mrtr::GetPromptResponse as From<GetPromptResult>>::from`**
(V05)

Exactly `GetPromptResponse::Complete(result)` (line 155), the payload unchanged (R7). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from
    (result : model.GetPromptResult) :
    rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from result ⦃
      (response : model.mrtr.GetPromptResponse) =>
      response = .Complete result ⦄ :=
  rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from_spec result

/--
info: 'Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from

/-- **Spec theorem for
`<rmcp::model::mrtr::GetPromptResponse as From<InputRequiredResult>>::from`** (V06)

Exactly `GetPromptResponse::InputRequired(result)` (line 161), the payload unchanged (R7). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from
    (result : model.mrtr.InputRequiredResult) :
    rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from result ⦃
      (response : model.mrtr.GetPromptResponse) =>
      response = .InputRequired result ⦄ :=
  rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from_spec result

/--
info: 'Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from

/-! ## V08, V09: `ReadResourceResponse` (upstream lines 174–194) -/

/-- **Spec theorem for
`<rmcp::model::mrtr::ReadResourceResponse as From<ReadResourceResult>>::from`** (V08)

Exactly `ReadResourceResponse::Complete(result)` (line 186), the payload unchanged (R7). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from
    (result : model.ReadResourceResult) :
    rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from result ⦃
      (response : model.mrtr.ReadResourceResponse) =>
      response = .Complete result ⦄ :=
  rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from_spec result

/--
info: 'Theorems.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from

/-- **Spec theorem for
`<rmcp::model::mrtr::ReadResourceResponse as From<InputRequiredResult>>::from`** (V09)

Exactly `ReadResourceResponse::InputRequired(result)` (line 192), the payload unchanged (R7). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from
    (result : model.mrtr.InputRequiredResult) :
    rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from result ⦃
      (response : model.mrtr.ReadResourceResponse) =>
      response = .InputRequired result ⦄ :=
  rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from_spec result

/--
info: 'Theorems.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from

/-! ## V11–V14: `InputRequiredResult` (upstream lines 292–318) -/

/-- **Spec theorem for `rmcp::model::mrtr::InputRequiredResult::from_input_requests`** (V12)

Exactly the struct `new(Some(input_requests), None)` builds (line 305, through lines 295–300):
`result_type` `INPUT_REQUIRED` (R5), `input_requests` `Some` of the map unchanged (keys
unchecked, R3; an empty map included, which the crate's own client rejects, R8, bug H42),
`request_state` and `meta` `None`. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.InputRequiredResult.from_input_requests
    (input_requests : alloc.collections.btree.map.BTreeMap String model.mrtr.InputRequest
      alloc.alloc.Global) :
    rmcp.model.mrtr.InputRequiredResult.from_input_requests input_requests ⦃
      (result : model.mrtr.InputRequiredResult) =>
      result =
        { result_type := model.ResultType.INPUT_REQUIRED, input_requests := some input_requests,
          request_state := none, «meta» := none } ⦄ :=
  rmcp.model.mrtr.InputRequiredResult.from_input_requests_spec input_requests

/--
info: 'Theorems.mrtr.InputRequiredResult.from_input_requests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.InputRequiredResult.from_input_requests

/-- **Spec theorem for `rmcp::model::mrtr::InputRequiredResult::from_request_state`** (V13)

Exactly the struct `new(None, Some(request_state.into()))` builds (line 310, through lines
295–300): `result_type` `INPUT_REQUIRED` (R5), `input_requests` `None`, `request_state` `Some` of
the result of the caller's `into` conversion (the empty string included, R3), `meta` `None`.
Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.InputRequiredResult.from_request_state {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (request_state : T0)
    (request_state_string : String)
    (h_request_state_into :
      coreconvertIntoT0StringInst.into request_state = ok request_state_string) :
    rmcp.model.mrtr.InputRequiredResult.from_request_state coreconvertIntoT0StringInst
      request_state ⦃ (result : model.mrtr.InputRequiredResult) =>
      result =
        { result_type := model.ResultType.INPUT_REQUIRED, input_requests := none,
          request_state := some request_state_string, «meta» := none } ⦄ :=
  rmcp.model.mrtr.InputRequiredResult.from_request_state_spec coreconvertIntoT0StringInst
    request_state request_state_string h_request_state_into

/--
info: 'Theorems.mrtr.InputRequiredResult.from_request_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.InputRequiredResult.from_request_state

/-- **V13 failure companion**: if the caller's conversion fails, `from_request_state` fails with
the same error (line 310: the conversion is the only fallible step and runs before `new`).
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.InputRequiredResult.from_request_state_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (request_state : T0) (e : Error)
    (h_request_state_into : coreconvertIntoT0StringInst.into request_state = fail e) :
    rmcp.model.mrtr.InputRequiredResult.from_request_state coreconvertIntoT0StringInst
      request_state = fail e :=
  rmcp.model.mrtr.InputRequiredResult.from_request_state_fail coreconvertIntoT0StringInst
    request_state e h_request_state_into

/--
info: 'Theorems.mrtr.InputRequiredResult.from_request_state_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.InputRequiredResult.from_request_state_fail

/-- **Spec theorem for `rmcp::model::mrtr::InputRequiredResult::with_meta`** (V14)

`self` with `meta := Some(meta)`, every other field unchanged, `result_type` included (lines
314–317; R5); a previous `_meta` is replaced whole, not merged (R4). The drop of the replaced
`_meta` (line 315), which may overflow the stack on deep nesting, is a stated exception, not
modelled (see "Not covered"). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.InputRequiredResult.with_meta (self : model.mrtr.InputRequiredResult)
    («meta» : model.meta.MetaObject) :
    rmcp.model.mrtr.InputRequiredResult.with_meta self «meta» ⦃
      (result : model.mrtr.InputRequiredResult) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.mrtr.InputRequiredResult.with_meta_spec self «meta»

/--
info: 'Theorems.mrtr.InputRequiredResult.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.InputRequiredResult.with_meta

end rmcp.model.mrtr

namespace rmcp.model.ServerResult

/-! ## V03, V07, V10: the three `From<…Response> for ServerResult` (upstream lines 127–135,
165–172, 196–205) -/

/-- **Spec theorem for `<rmcp::model::ServerResult as From<CallToolResponse>>::from`** (V03)

One arm per variant (lines 129–133): `Complete(r)` gives `ServerResult::CallToolResult(r)` (line
130), `InputRequired(r)` gives `ServerResult::InputRequiredResult(r)` (line 131), `Task(r)` gives
`ServerResult::CreateTaskResult(r)` (line 132); the payload unchanged (R7). The `InputRequired`
arm gives the same value as in V07 and V10 (R6). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.Insts.CoreConvertFromCallToolResponse.from
    (response : model.mrtr.CallToolResponse) :
    rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from response ⦃
      (result : model.ServerResult) =>
      result =
        match response with
        | .Complete r => .CallToolResult r
        | .InputRequired r => .InputRequiredResult r
        | .Task r => .CreateTaskResult r ⦄ :=
  rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from_spec response

/--
info: 'Theorems.mrtr.ServerResult.Insts.CoreConvertFromCallToolResponse.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.Insts.CoreConvertFromCallToolResponse.from

/-- **Spec theorem for `<rmcp::model::ServerResult as From<GetPromptResponse>>::from`** (V07)

One arm per variant (lines 167–170): `Complete(r)` gives `ServerResult::GetPromptResult(r)` (line
168), `InputRequired(r)` gives `ServerResult::InputRequiredResult(r)` (line 169); the payload
unchanged (R7). The `InputRequired` arm gives the same value as in V03 and V10 (R6). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.Insts.CoreConvertFromGetPromptResponse.from
    (response : model.mrtr.GetPromptResponse) :
    rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from response ⦃
      (result : model.ServerResult) =>
      result =
        match response with
        | .Complete r => .GetPromptResult r
        | .InputRequired r => .InputRequiredResult r ⦄ :=
  rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from_spec response

/--
info: 'Theorems.mrtr.ServerResult.Insts.CoreConvertFromGetPromptResponse.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.Insts.CoreConvertFromGetPromptResponse.from

/-- **Spec theorem for `<rmcp::model::ServerResult as From<ReadResourceResponse>>::from`** (V10)

One arm per variant (lines 198–203): `Complete(r)` gives `ServerResult::ReadResourceResult(r)`
(line 199), `InputRequired(r)` gives `ServerResult::InputRequiredResult(r)` (lines 200–202); the
payload unchanged (R7). The `InputRequired` arm gives the same value as in V03 and V07 (R6). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.Insts.CoreConvertFromReadResourceResponse.from
    (response : model.mrtr.ReadResourceResponse) :
    rmcp.model.ServerResult.Insts.CoreConvertFromReadResourceResponse.from response ⦃
      (result : model.ServerResult) =>
      result =
        match response with
        | .Complete r => .ReadResourceResult r
        | .InputRequired r => .InputRequiredResult r ⦄ :=
  rmcp.model.ServerResult.Insts.CoreConvertFromReadResourceResponse.from_spec response

/--
info: 'Theorems.mrtr.ServerResult.Insts.CoreConvertFromReadResourceResponse.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.Insts.CoreConvertFromReadResourceResponse.from

/-! ### Compositions: wrapping, then converting to `ServerResult` -/

/-- **V03 after V01**: `ServerResult::from(CallToolResponse::from(r))` for a `CallToolResult` is
`ok (ServerResult::CallToolResult r)` (lines 117, 130). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_callToolResponse_from_callToolResult
    (r : model.CallToolResult) :
    (do
      let c ← rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from c) =
      ok (.CallToolResult r) :=
  rmcp.model.ServerResult.from_callToolResponse_from_callToolResult r

/--
info: 'Theorems.mrtr.ServerResult.from_callToolResponse_from_callToolResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_callToolResponse_from_callToolResult

/-- **V03 after V02**: `ServerResult::from(CallToolResponse::from(r))` for an
`InputRequiredResult` is `ok (ServerResult::InputRequiredResult r)` (lines 123, 131); the same
value as through V06/V07 and V09/V10 (R6). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_callToolResponse_from_inputRequiredResult
    (r : model.mrtr.InputRequiredResult) :
    (do
      let c ← rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from c) =
      ok (.InputRequiredResult r) :=
  rmcp.model.ServerResult.from_callToolResponse_from_inputRequiredResult r

/--
info: 'Theorems.mrtr.ServerResult.from_callToolResponse_from_inputRequiredResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_callToolResponse_from_inputRequiredResult

/-- **V03 after V04**: `ServerResult::from(CallToolResponse::from(r))` for a `CreateTaskResult`
is `ok (ServerResult::CreateTaskResult r)` (lines 139, 132). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_callToolResponse_from_createTaskResult
    (r : model.task.CreateTaskResult) :
    (do
      let c ← rmcp.model.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromCallToolResponse.from c) =
      ok (.CreateTaskResult r) :=
  rmcp.model.ServerResult.from_callToolResponse_from_createTaskResult r

/--
info: 'Theorems.mrtr.ServerResult.from_callToolResponse_from_createTaskResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_callToolResponse_from_createTaskResult

/-- **V07 after V05**: `ServerResult::from(GetPromptResponse::from(r))` for a `GetPromptResult`
is `ok (ServerResult::GetPromptResult r)` (lines 155, 168). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_getPromptResponse_from_getPromptResult
    (r : model.GetPromptResult) :
    (do
      let g ← rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from g) =
      ok (.GetPromptResult r) :=
  rmcp.model.ServerResult.from_getPromptResponse_from_getPromptResult r

/--
info: 'Theorems.mrtr.ServerResult.from_getPromptResponse_from_getPromptResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_getPromptResponse_from_getPromptResult

/-- **V07 after V06**: `ServerResult::from(GetPromptResponse::from(r))` for an
`InputRequiredResult` is `ok (ServerResult::InputRequiredResult r)` (lines 161, 169); the same
value as through V02/V03 and V09/V10 (R6). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_getPromptResponse_from_inputRequiredResult
    (r : model.mrtr.InputRequiredResult) :
    (do
      let g ← rmcp.model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from g) =
      ok (.InputRequiredResult r) :=
  rmcp.model.ServerResult.from_getPromptResponse_from_inputRequiredResult r

/--
info: 'Theorems.mrtr.ServerResult.from_getPromptResponse_from_inputRequiredResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_getPromptResponse_from_inputRequiredResult

/-- **V10 after V08**: `ServerResult::from(ReadResourceResponse::from(r))` for a
`ReadResourceResult` is `ok (ServerResult::ReadResourceResult r)` (lines 186, 199). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_readResourceResponse_from_readResourceResult
    (r : model.ReadResourceResult) :
    (do
      let x ← rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromReadResourceResponse.from x) =
      ok (.ReadResourceResult r) :=
  rmcp.model.ServerResult.from_readResourceResponse_from_readResourceResult r

/--
info: 'Theorems.mrtr.ServerResult.from_readResourceResponse_from_readResourceResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_readResourceResponse_from_readResourceResult

/-- **V10 after V09**: `ServerResult::from(ReadResourceResponse::from(r))` for an
`InputRequiredResult` is `ok (ServerResult::InputRequiredResult r)` (lines 192, 200–202); the
same value as through V02/V03 and V06/V07 (R6). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.mrtr.ServerResult.from_readResourceResponse_from_inputRequiredResult
    (r : model.mrtr.InputRequiredResult) :
    (do
      let x ← rmcp.model.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from r
      rmcp.model.ServerResult.Insts.CoreConvertFromReadResourceResponse.from x) =
      ok (.InputRequiredResult r) :=
  rmcp.model.ServerResult.from_readResourceResponse_from_inputRequiredResult r

/--
info: 'Theorems.mrtr.ServerResult.from_readResourceResponse_from_inputRequiredResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mrtr.ServerResult.from_readResourceResponse_from_inputRequiredResult

end rmcp.model.ServerResult
