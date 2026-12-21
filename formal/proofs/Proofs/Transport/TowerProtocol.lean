/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs
public import Proofs.Defs.TowerProtocol
public import Proofs.External.String
public import Proofs.External.WP
public import Proofs.Model.Initialization
public import Proofs.Model.Meta.Common
public import Proofs.Model.Meta.RequestMetaObject
public import Proofs.Model.Skill.Verify
public import Proofs.Transport.TowerChecks
public import Proofs.Transport.TransportServer

@[expose] public section

/-!
# Spec theorems for the protocol-header checks of `tower.rs` (PH01–PH11, PHC1–PHC6)

The 22 statements about the eleven private protocol-header checks and their companions
PHC1–PHC6, drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-19 and signed off by
the spec owner (Hoang Le Truong) on 2026-12-20 with their theorem docstrings (decision PHD24; the
draft `formal/specs/Drafts/ProtocolHeaders.lean` at `a9cb224`, sha256
`a3c3ddaf145a583295654bb17b7e6f9cce994e66c00d83c1018cf33a6bd45a77`, removed at incorporation), from
which the statements and their docstrings are copied byte for byte (checked mechanically). Proved by
AI (Claude Code `mcp-lean`, `claude-opus-5-5`), not the drafter. Signed off under them: translation
patch 27 with its PH hunks, its models and the opaque constants `ExtModel.extensionsRequestMeta`,
`ExtModel.jsonRpcErrorBody`, `ExtModel.toolsCallName` and `ExtModel.standardHeadersOutcome` (PHD2,
PHD15), and the review rule "Protocol-header values" of `formal/docs/TRUSTED_BASE.md` (PHD8, with
its clause for the size bounds (K) and (V), PHD16, and its clause for the tool-name case premise of
a failure companion, PHD20). All 22 are restated in
`formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`; the definitions are in
`formal/proofs/Proofs/Defs/TowerProtocol.lean`.

| ID | Function | Statement | Guarantee | Premises |
|---|---|---|---|---|
| PH09 | `message_has_per_request_protocol_version` | `message_has_per_request_protocol_version_spec` | `hasMetaVersion`: a request whose stored `_meta` holds a JSON string under the version key | (K) |
| PH08 | `is_legacy_request` | `is_legacy_request_spec` | `legacyRequestAnswer`: TR14 with PH09 as `allow_unknown`, PH01 for the handshake request, PH02, then the lifecycle | (F), (K), (V), (H) |
| PH10 | `method_not_allowed_response` | `method_not_allowed_response_spec` | `methodNotAllowed`: 405, `allow: POST`, the text "Method Not Allowed" | none |
| PH05 | `invalid_request_jsonrpc_response` | `invalid_request_jsonrpc_response_spec` | `jsonRpcBadRequest` of the error -32600 with the id and the converted message | caller code; exception (I) |
| PH05 | `…` (`_fail`) | `invalid_request_jsonrpc_response_fail` | a failing conversion fails the call | the failing case |
| PH06 | `invalid_params_jsonrpc_response` | `invalid_params_jsonrpc_response_spec` | as PH05 with -32602 | as PH05 |
| PH06 | `…` (`_fail`) | `invalid_params_jsonrpc_response_fail` | as PH05 | the failing case |
| PH01 | `validate_header_matches_init_body` | `validate_header_matches_init_body_spec` | `handshakeHeaderRefusal`: `Ok` without the header or with a text equal to the body version; else -32600 | (U) |
| PH01 | `…` (`_fail`) | `validate_header_matches_init_body_fail` | off UTF-8 and a mismatch: `undef` (Lean only) | not (U) |
| PH02 | `validate_request_protocol_version_meta` | `validate_request_protocol_version_meta_spec` | `metaVersionRefusal`: exempt kinds, the missing keys (-32602), the missing header or the mismatch (-32020) | (K), (V) |
| PH03 | `validate_required_protocol_header` | `validate_required_protocol_header_spec` | `requiredHeaderRefusal`: with the flag, a request other than the handshake without the header gets -32020 | none |
| PH04 | `validate_required_protocol_meta` | `validate_required_protocol_meta_spec` | `requiredMetaRefusal`: with the flag, a request other than the handshake and `server/discover` without a `_meta` version gets -32602 | (K) |
| PH07 | `header_mismatch_jsonrpc_response` | `header_mismatch_jsonrpc_response_spec` | as PH05 with -32020 | as PH05 |
| PH07 | `…` (`_fail`) | `header_mismatch_jsonrpc_response_fail` | as PH05 | the failing case |
| PH11 | `validate_standard_headers` | `validate_standard_headers_spec` | `standardHeadersAnswer`: the gate, the handshake branch exact, the tail relative to the opaque outcome | caller code, only above the gate on the tail with a tool name (the condition of `h_schema`, PHD17); exceptions (I), (P) |
| PH11 | `…` (`_fail`) | `validate_standard_headers_fail` | the schema closure is called on the tail with the tool name, and its failure fails the call | the failing case: gate, tail, a tool name (Rust witness only, PHD20) |
| PHC1 | PH01 | `validate_header_matches_init_body_eq_ok_iff` | `Ok` exactly without the header or with a text value equal to the body version | none |
| PHC2 | PH03 | `validate_required_protocol_header_spec_of_not_required` | flag off: `Ok` | the case |
| PHC3 | PH04 | `validate_required_protocol_meta_spec_of_not_required` | flag off: `Ok` | the case |
| PHC4 | PH11 | `validate_standard_headers_spec_of_not_required` | below the gate: `Ok`, the closure never called (O10) | the case |
| PHC5 | PH08 | `is_legacy_request_spec_of_handshake` | every admitted handshake request is legacy (O13) | (F), (K), (H) |
| PHC6 | PH11 | `validate_standard_headers_eq` | the equation: the closure call shown, for every closure outcome | none |

PHC1–PHC6 are companions kept by the owner (PHD18). In Rust source order the targets are PH09
(469–476), PH08 (531–588), PH10 (590–596), PH05 (613–624), PH06 (626–637), PH01 (640–669), PH02
(671–720), PH03 (728–752), PH04 (761–785), PH07 (968–979), PH11 (990–1059); the statements below
follow it.

**Targets** (human decision PHD1) of `crates/rmcp/src/transport/streamable_http_server/tower.rs`,
all private. Linkage: `patch-27` for all eleven (none is `ORIGINAL`): the statements are about the
copy with translation patch 27, not about the unmodified source.

**Line citations.** A bare line number is a line of `tower.rs` at upstream `7caec76`. "Patched"
lines are those of the copy with patches 01–27, which are the `Source:` lines of `Rmcp/Funs.lean`:
PH09 837–844, PH08 899–948, PH10 968–975, PH05 992–1003, PH06 1005–1016, PH01 1029–1056, PH02
1058–1109, PH03 1117–1143, PH04 1152–1177, PH07 1360–1371, PH11 1438–1464 (with
`standard_headers_request_id` 1375–1390 and `validate_initialize_method_header` 1394–1427, hunk K),
and the `prim` functions of hunks W, M, H, A, F, J, T at 363–465. `model.rs` lines are upstream
`crates/rmcp/src/model.rs` at `7caec76`.

**What the results are relative to** (each limit stated in the docstrings named):
* the stored `_meta` of a request: the opaque `ExtModel.extensionsRequestMeta` (PH02, PH04, PH08,
  PH09), through `Defs.Tower.requestMeta`; every statement holds for every outcome of it that meets
  (K) (and, where assumed, (V));
* the body of a JSON-RPC error response: the opaque `ExtModel.jsonRpcErrorBody` of the exact
  `JsonRpcError` value (PH01–PH08, PH11; PHD8: never a fixed value of the body);
* the tail of PH11: the opaque `ExtModel.toolsCallName` and `ExtModel.standardHeadersOutcome`, for
  every outcome (PHD1: `mcp_headers::validate_request_headers` is not covered);
* the decoding of stored client capabilities (`ExtModel.decodeClientCapabilities`, through
  `Defs.Meta.missingRequiredKeys`; PH02, PH08);
* the text body of TR14 (`ExtModel.textBody`, PH08) and of PH10.
No statement has a conclusion about the value of these opaque functions. The only premises about
such a value are (K) and (V), size bounds on the stored `_meta` of the statement's own request
(PHD16: met by every Rust map, nothing else said about that value), and the case premise
`ExtModel.toolsCallName message = some toolName` of `validate_standard_headers_fail` (PHD20). In
PH11 the same case is only the condition of the caller-code premise `h_schema` (PHD17), a branch on
the outcome under the rule's sentence on branching.

**Premises**, each a bound that every Rust value meets, a fact about caller code or the case
premise of PH11 `_fail`, each with a witness (for that case premise a Rust one only). PH03, PH10,
PHC1, PHC2, PHC3, PHC4 and PHC6 have none.
* **(K)** (PH02, PH04, PH08, PH09; `Defs.Tower.MetaKeysFit`): every key of the stored `_meta` of a
  request fits a slice (`Defs.Meta.KeysFit`, as Y14; allowed by PHD16). Witness: a notification, a
  response or an error (nothing to meet); for a request no Lean term exists, as its stored `_meta`
  is opaque; every Rust map meets the bound (a Rust `String` has at most `isize::MAX` bytes).
* **(V)** (PH02, PH08; `Defs.Tower.MetaVersionFits`): a JSON string stored under the version key
  fits a slice (`Defs.Meta.StringAtFits`, the bound of `ProtocolVersion::as_str` on an owned text;
  allowed by PHD16). Witness: as (K).
* **(H)** (PH08; `Defs.Tower.HandshakeVersionFits`): the version of a handshake request fits a slice
  and, if borrowed, is UTF-8 (`Defs.Meta.VersionFits`, as I02; UTF-8 as the premise (U) of PH01).
  Witness: `ProtocolVersion::V_2025_06_18`.
* **(U)** (PH01): the body version is UTF-8 (`ExtModel.IsUtf8`; every `&str` is). Witness:
  `2025-06-18`.
* **(F)** (PH08): the TR14 rejection body fits a Rust `String` (the premise of TR14). Witness: no
  `MCP-Protocol-Version` header.
* **caller code** (PH05–PH07 `h_into`; PH11 `h_schema`): the caller's `message.into()` returns,
  resp. the schema closure returns `schema` for the tool name (only above the gate, on the tail,
  when `ExtModel.toolsCallName` gives a name). It cannot be dropped: the result is named through it.
  Witness: a `&str` literal; a closure that returns `None`.
* **tool name** (PH11 `_fail`, `h_name`): `ExtModel.toolsCallName message = some toolName`, a case
  premise, not a bound; it says nothing about which messages have a name. No Lean witness, as
  `ExtModel.toolsCallName` is opaque; in Rust a `tools/call` request or notification whose
  `params.name` is text meets it (lines 1047–1054; `ph_standard_headers`). Allowed by the PHD20
  clause of the rule "Protocol-header values" (failure companions only). In PH11 the same case is
  only the condition of the caller-code premise `h_schema` (PHD17), not a premise of its own: a
  closure that returns `None` meets `h_schema` for every outcome of `ExtModel.toolsCallName`, so
  the rule's sentence on branching (a conclusion that holds for every outcome) covers it.

All of (K), (V), (H), (U) and (F) are Lean-side bounds that every Rust value meets; each is stronger
than needed in some branch (said in its docstring). For the eleven targets none can be dropped, as
each is read in a branch whose model fails without it: (V) and the size part of (H) by I02
`as_str_fail` and I03 `has_initialize_fail` (`formal/proofs/Proofs/Model/Initialization.lean` lines
485, 512); (U) and the UTF-8 part of (H) by PH01 `validate_header_matches_init_body_fail`; (F) by
TR14 `validate_protocol_version_header_fail`; (K) is the premise of Y14 and Y22, which have no
failure companion (their model of `Map::get` borrows the keys it compares). The companions PHC1 and
PHC5 do without (U) and (V).

**Exceptions, not premises** (`formal/docs/TRUSTED_BASE.md` and the keys of
`formal/specs/README.md`), each stated in the docstrings named: the `tracing` event of PH01 (PH01,
PH08); the `join` overflow of the missing-key message (PH02, PH08); the stack overflow in the
serialization of the tail of PH11 (PH11); the abort of `Arc::clone` above `isize::MAX` references
(every clone of a text id: PH01–PH04, PH08, PH11); `MaxSizeReached` of `Builder::header` (HVD2; one
header on an empty map: PH05–PH07, PH10); **(I)** PH05–PH07, PH11 and **(P)** PH11. Also not
covered: allocation failure and capacity overflow (memory convention).

**Behaviours recorded** (observations O1–O19 of the translation stage and O20–O22 of the spec
reviews, PHD23, PHD27; `formal/trusted/evidence/README.md`, "Observations for the owner (PH hunks of
patch 27)"); the statements describe them as they are, and their docstrings say which applies where.
Classified by the owner (PHD13, PHD28) as bugs of low severity: O1, bug H97 (versions compared as
text); O9 with O10, bug H98 (only the first `MCP-Protocol-Version` value is read, and PH11 skips its
checks when that value is absent, not text or sorts before 2026-07-28); O12, bug H99 (the 405 says
`Allow: POST`); the others, O20–O22 included, are recorded behaviours.

**Placement** (rule of `formal/CONTRIBUTING.md`, "Spec files"). All eleven targets are private:
internal, restated in `formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`
with PHC1–PHC6, as `Theorems.tower.<function>` (`_spec` dropped) and, for the `_fail` companions
and PHC1–PHC6, `Theorems.tower.<name>` with the full name.

**Proofs.** By unfolding the translated bodies over the external models. Each target has an
equation in `Proofs.Transport.TowerProtocol` (`invalid_request_eq`, `invalid_params_eq`,
`header_mismatch_eq`, `method_not_allowed_eq`, `validate_header_matches_init_body_eq`,
`validate_request_protocol_version_meta_eq`, `validate_standard_headers_eq_ite`,
`is_legacy_request_eq` and others), from which the spec theorem and the companions follow. The
bridge lemma `handshakeMethod_eq_initializeMethod` (`rfl`, PHD19) relates the models' spelling of
the method name to `Defs.ModelRest.initializeMethod`. PHC6 covers every outcome of the schema
closure through the monad laws (`Std.bind_assoc`), with no case split on it.

A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and that
its result satisfies `P`. The statements are in Rust source order, the companions PHC1–PHC6 last.
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace Proofs.Transport.TowerProtocol


open Aeneas Aeneas.Std Result
open rmcp rmcp.transport.streamable_http_server.tower
open Defs.Tower

/-- The bridge of the round-2 draft: the trusted model's spelling of the handshake method is the
signed-off `Defs.ModelRest.initializeMethod`. -/
theorem handshakeMethod_eq_initializeMethod : ExtModel.handshakeMethod =
    Defs.ModelRest.initializeMethod := rfl

theorem all_valid_json :
    (toStr "application/json").val.all ExtModel.isValidHeaderAscii = true := by
  rw [Proofs.External.Utf8.toStr_val]
  decide +kernel

theorem all_valid_post :
    (toStr "POST").val.all ExtModel.isValidHeaderAscii = true := by
  rw [Proofs.External.Utf8.toStr_val]
  decide +kernel

/-- The common tail of PH05–PH07: the 400 response of an error. -/
theorem jsonrpc_response_tail (err : model.JsonRpcError) :
    (do
      let b ← http.response.ResponseTuple.builder
      let sc ← http.status.StatusCode.BAD_REQUEST
      let b1 ←
        http.response.Builder.status (core.convert.TryInto.Blanket
          (core.convert.TryFromTUNever.Blanket (core.convert.IntoFrom
          (core.convert.FromSame http.status.StatusCode)))) (core.convert.IntoFrom
          http.error.Error.Insts.CoreConvertFromNever) b sc
      let hn ← http.header.name.CONTENT_TYPE
      let b2 ←
        http.response.Builder.header (core.convert.TryInto.Blanket
          (core.convert.TryFromTUNever.Blanket (core.convert.IntoFrom
          (core.convert.FromSame http.header.name.HeaderName))))
          (core.convert.IntoFrom http.error.Error.Insts.CoreConvertFromNever)
          (core.convert.TryInto.Blanket
          http.header.value.HeaderValue.Insts.CoreConvertTryFromShared0StrInvalidHeaderValue)
          (core.convert.IntoFrom
          http.error.Error.Insts.CoreConvertFromInvalidHeaderValue) b1 hn
          transport.common.http_header.JSON_MIME_TYPE
      let bb ← transport.streamable_http_server.tower.prim.jsonrpc_error_body err
      let r ← http.response.Builder.body b2 bb
      core.result.Result.expect http.error.Error.Insts.CoreFmtDebug r (toStr
        "valid response") : Result ErrorResponse) = ok (jsonRpcBadRequest err) := by
  simp only [http.response.ResponseTuple.builder, http.status.StatusCode.BAD_REQUEST,
    http.response.Builder.status, core.convert.TryInto.Blanket.try_into,
    core.convert.TryFromTUNever.Blanket.try_from, core.convert.IntoFrom.into, bind_ok,
    http.header.name.CONTENT_TYPE, http.response.Builder.header,
    http.header.value.HeaderValue.Insts.CoreConvertTryFromShared0StrInvalidHeaderValue.try_from,
    http.header.value.HeaderValue.from_str, transport.common.http_header.JSON_MIME_TYPE,
    all_valid_json, ite_true,
    transport.streamable_http_server.tower.prim.jsonrpc_error_body, http.response.Builder.body,
    core.result.Result.expect, jsonRpcBadRequest, badRequestHead]
  rfl

theorem invalid_request_eq {T0 : Type}
    (inst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (msg : alloc.borrow.Cow Str String)
    (h_into : inst.into message = ok msg) :
    invalid_request_jsonrpc_response inst id message =
      ok (jsonRpcBadRequest (jsonRpcError (-32600)#i32 id msg)) := by
  unfold invalid_request_jsonrpc_response
  simp only [model.ErrorData.invalid_request, model.ErrorData.new, h_into, bind_ok,
    model.JsonRpcError.new, model.ErrorCode.INVALID_REQUEST]
  exact jsonrpc_response_tail _

theorem invalid_params_eq {T0 : Type}
    (inst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (msg : alloc.borrow.Cow Str String)
    (h_into : inst.into message = ok msg) :
    invalid_params_jsonrpc_response inst id message =
      ok (jsonRpcBadRequest (jsonRpcError (-32602)#i32 id msg)) := by
  unfold invalid_params_jsonrpc_response
  simp only [model.ErrorData.invalid_params, model.ErrorData.new, h_into, bind_ok,
    model.JsonRpcError.new, model.ErrorCode.INVALID_PARAMS]
  exact jsonrpc_response_tail _

theorem header_mismatch_eq {T0 : Type}
    (inst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (msg : alloc.borrow.Cow Str String)
    (h_into : inst.into message = ok msg) :
    header_mismatch_jsonrpc_response inst id message =
      ok (jsonRpcBadRequest (jsonRpcError (-32020)#i32 id msg)) := by
  unfold header_mismatch_jsonrpc_response
  simp only [model.ErrorData.header_mismatch, model.ErrorData.new, h_into, bind_ok,
    model.JsonRpcError.new, model.ErrorCode.HEADER_MISMATCH]
  exact jsonrpc_response_tail _

theorem method_not_allowed_eq : method_not_allowed_response = ok methodNotAllowed := by
  simp only [method_not_allowed_response, http.response.ResponseTuple.builder,
    http.status.StatusCode.METHOD_NOT_ALLOWED,
    http.response.Builder.status, core.convert.TryInto.Blanket.try_into,
    core.convert.TryFromTUNever.Blanket.try_from, core.convert.IntoFrom.into, bind_ok,
    http.header.name.ALLOW, http.response.Builder.header,
    http.header.value.HeaderValue.Insts.CoreConvertTryFromShared0StrInvalidHeaderValue.try_from,
    http.header.value.HeaderValue.from_str, all_valid_post, ite_true,
    transport.streamable_http_server.tower.prim.static_text_body, http.response.Builder.body,
    core.result.Result.expect, methodNotAllowed]
  rw [Proofs.External.Utf8.toStr_val, Proofs.External.Utf8.utf8Bytes_eq_utf8]
  rfl


/-! ### Basic equations -/

theorem is_initialize_request_eq (r : model.ClientRequest) :
    is_initialize_request r = ok (isHandshakeRequest r) := by
  cases r <;> rfl

theorem is_discover_request_eq (r : model.ClientRequest) :
    is_discover_request r = ok (isDiscoverRequest r) := by
  cases r <;> rfl

theorem clone_eq (x : model.NumberOrString) :
    model.NumberOrString.Insts.CoreCloneClone.clone x = ok x := by
  cases x <;> simp [model.NumberOrString.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneI64.clone, lift,
    alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone]

theorem into_borrowed (x : Str) :
    (core.convert.IntoFrom alloc.borrow.CowAStrString.Insts.CoreConvertFromSharedAStr).into x =
      ok (.Borrowed x) := rfl

theorem into_owned (x : String) :
    (core.convert.IntoFrom alloc.borrow.CowAStrString.Insts.CoreConvertFromString).into x =
      ok (.Owned x) := rfl

theorem request_meta_eq (r : model.ClientRequest) :
    transport.streamable_http_server.tower.prim.request_meta r = ok (requestMeta r) := by
  unfold transport.streamable_http_server.tower.prim.request_meta requestMeta
  cases ExtModel.extensionsRequestMeta (ExtModel.clientRequestExtensions r) <;> rfl

theorem get_header_pv (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    transport.streamable_http_server.tower.prim.get_header headers
      transport.common.http_header.HEADER_MCP_PROTOCOL_VERSION =
      ok (firstHeaderValue headers Defs.HttpHeader.protocolVersionKey) := by
  simp only [transport.streamable_http_server.tower.prim.get_header,
    headerNameOf?_protocolVersion, firstHeaderValue]

theorem into_response_eq (r : ErrorResponse) :
    core.convert.IntoFrom.into
      ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever r = ok r := by
  rfl

theorem protocol_version_isSome (m : Defs.Meta.JsonObject) (h : Defs.Meta.KeysFit m) :
    ∃ o, model.meta.RequestMetaObject.protocol_version m = ok o ∧
      o.isSome = (Defs.Meta.stringAt m Defs.Meta.protocolVersionKey).isSome := by
  obtain ⟨o, ho, hn⟩ := Proofs.Model.Meta.exists_protocol_version_eq_ok_isNone m h
  refine ⟨o, ho, ?_⟩
  cases o <;> cases h2 : Defs.Meta.stringAt m Defs.Meta.protocolVersionKey <;> simp_all


/-! ### PH01 -/

theorem textOf_eq_of_strOfBytes? {l : List U8} {t : String} (h : ExtModel.strOfBytes? l = some t) :
    Defs.Text.textOf l = t := by
  unfold Defs.Text.textOf
  unfold ExtModel.strOfBytes? at h
  rw [h]; rfl

theorem strOfBytes?_of_isHeaderText (v : http.header.value.HeaderValue) (h : isHeaderText v = true)
    :
    ExtModel.strOfBytes? v.inner.data.val = some (Defs.Text.textOf v.inner.data.val) := by
  have hascii : ∀ b ∈ v.inner.data.val, b.val < 128 := by
    intro b hm
    have := List.all_eq_true.mp h b hm
    simp only [Defs.HttpHeader.isValidHeaderByte, decide_eq_true_eq] at this
    omega
  have hu := Proofs.External.Utf8.utf8_ofList_ascii _ hascii
  have hs : ExtModel.strOfBytes? v.inner.data.val =
      some (String.ofList (v.inner.data.val.map (fun b => Char.ofNat b.val))) := by
    conv => lhs; rw [← hu]
    exact Proofs.External.Utf8.strOfBytes?_utf8 _
  rw [hs, textOf_eq_of_strOfBytes? hs]

theorem option_clone_eq (x : Option model.NumberOrString) :
    core.option.Option.Insts.CoreCloneClone.clone model.NumberOrString.Insts.CoreCloneClone x =
      ok x := by
  cases x <;> simp [core.option.Option.Insts.CoreCloneClone.clone, clone_eq]

theorem validate_header_matches_init_body_eq
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (body_version : Str)
    (request_id : Option model.NumberOrString) (h_utf8 : ExtModel.IsUtf8 body_version.val) :
    validate_header_matches_init_body headers body_version request_id =
      ok (protocolCheckResult (handshakeHeaderRefusal headers body_version.val request_id)) := by
  unfold validate_header_matches_init_body handshakeHeaderRefusal
  rw [get_header_pv, bind_ok]
  cases firstHeaderValue headers Defs.HttpHeader.protocolVersionKey with
  | none => rfl
  | some v =>
    simp only [Proofs.Transport.TowerChecks.to_str_eq, bind_ok]
    cases ht : isHeaderText v
    · simp only [Bool.false_eq_true, ite_false, core.result.Result.map_err,
        validate_header_matches_init_body.closure.Insts.CoreOpsFunctionFnOnceTupleToStrErrorResponseBoxBodyBytesNever.call_once,
        option_clone_eq, bind_ok, invalid_request_eq _ _ _ _ (into_borrowed _),
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from, protocolCheckResult,
        ProtocolRefusal.response, ProtocolRefusal.jsonRpcError, bind_tc_ok]
    · simp only [ite_true, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, Str.Insts.CoreCmpPartialEqStr.eq]
      by_cases he : v.inner.data.val = body_version.val
      · simp only [he, decide_true, ite_true, protocolCheckResult]
      · obtain ⟨t, ht'⟩ := h_utf8
        have hb : ExtModel.strOfBytes? body_version.val = some (Defs.Text.textOf
            body_version.val) := by
          rw [ht', Proofs.External.Utf8.strOfBytes?_utf8, textOf_utf8]
        simp only [he, decide_false, Bool.false_eq_true, ite_false,
          transport.streamable_http_server.tower.prim.warn_init_version_mismatch, bind_ok,
          transport.streamable_http_server.tower.prim.init_mismatch_message,
          Str.Insts.AllocBorrowToOwnedString.to_owned, strOfBytes?_of_isHeaderText v ht, hb,
          invalid_request_eq _ _ _ _ (into_owned _), into_response_eq, protocolCheckResult,
          ProtocolRefusal.response, ProtocolRefusal.jsonRpcError,
              handshakeMethod_eq_initializeMethod]


/-! ### PH02 -/

theorem ge_str_eq (a b : Str) :
    core.cmp.impls.PartialOrdShared.ge Str.Insts.CoreCmpPartialOrdStr a b =
      ok (!ExtModel.bytesLt a.val b.val) := by
  simp only [core.cmp.impls.PartialOrdShared.ge, core.cmp.PartialOrd.ge.default,
    core.cmp.PartialOrd.ge_body, Str.Insts.CoreCmpPartialOrdStr.partial_cmp, bind_tc_ok,
    ExtModel.bytesCmp]
  by_cases h : ExtModel.bytesLt a.val b.val = true
  · simp [h]
  · by_cases he : a.val = b.val
    · rw [he] at h ⊢; simp [h]
    · simp [h, he]

theorem atLeastDraftVersion_eq (t : List U8) :
    (!ExtModel.bytesLt t (toStr "2026-07-28").val) = atLeastDraftVersion t := by
  unfold atLeastDraftVersion
  rw [Proofs.External.Utf8.toStr_val]
  congr 1
  rw [Bool.eq_iff_iff, Proofs.Model.Skill.bytesLt_eq_true_iff_lt, decide_eq_true_iff]
  rfl

theorem as_str_draft :
    model.ProtocolVersion.as_str model.ProtocolVersion.V_2026_07_28 = ok (toStr "2026-07-28") := by
  rw [Proofs.Model.Meta.V_2026_07_28_eq]; rfl

theorem meta_closure_eq (c : validate_request_protocol_version_meta.closure) (t : Str) :
    validate_request_protocol_version_meta.closure.Insts.CoreOpsFunctionFnOnceTupleShared2StrBool.call_once
      c t = ok (atLeastDraftVersion t.val) := by
  simp only
      [validate_request_protocol_version_meta.closure.Insts.CoreOpsFunctionFnOnceTupleShared2StrBool.call_once,
    as_str_draft, bind_ok, ge_str_eq, atLeastDraftVersion_eq]

theorem mapM_to_owned_eq : ∀ (l : List Str) (ks : List String),
    l.map (·.val) = ks.map Defs.utf8Bytes →
    l.mapM Str.Insts.AllocBorrowToOwnedString.to_owned = ok ks
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l, k :: ks, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.mapM_cons, Str.Insts.AllocBorrowToOwnedString.to_owned, h.1,
      Proofs.External.Utf8.utf8Bytes_eq_utf8, Proofs.External.Utf8.strOfBytes?_utf8,
      mapM_to_owned_eq l ks h.2, bind_tc_ok]
    rfl

theorem versionFits_draft : Defs.Meta.VersionFits model.ProtocolVersion.V_2026_07_28 := by
  intro s h; rw [Proofs.Model.Meta.V_2026_07_28_eq] at h; cases h

theorem versionBytes_draft :
    Defs.Meta.versionBytes model.ProtocolVersion.V_2026_07_28 = Defs.utf8Bytes
        Defs.Meta.draftVersion := by
  rw [Proofs.Model.Meta.V_2026_07_28_eq]; exact Proofs.External.Utf8.toStr_val _ _

theorem missing_message_eq (m : Defs.Meta.JsonObject) (hk : Defs.Meta.KeysFit m) :
    ∃ vec, model.meta.RequestMetaObject.missing_required_keys m model.ProtocolVersion.V_2026_07_28 =
      ok vec ∧
    transport.streamable_http_server.tower.prim.missing_meta_message (alloc.vec.Vec.deref vec) =
      ok ("Invalid params: request _meta is missing or has malformed required fields: " ++
        ", ".intercalate (Defs.Meta.missingRequiredKeys m (Defs.utf8Bytes Defs.Meta.draftVersion)))
            := by
  obtain ⟨vec, hv, hvv⟩ := Proofs.External.WP.exists_ok_of_spec
    (rmcp.model.meta.RequestMetaObject.missing_required_keys_spec m _ hk versionFits_draft)
  rw [versionBytes_draft] at hvv
  refine ⟨vec, hv, ?_⟩
  simp only [transport.streamable_http_server.tower.prim.missing_meta_message,
    alloc.vec.Vec.deref, Slice.from_val]
  rw [mapM_to_owned_eq _ _ hvv, bind_ok]

/-- The decoding of the stored `_meta` version: the text `s`, borrowed or owned. -/
def PVOf (pv : model.ProtocolVersion) (s : String) : Prop :=
  pv = .Owned s ∨ ∃ b : Str, b.val = Defs.utf8Bytes s ∧ pv = .Borrowed b

theorem protocol_version_cases (m : Defs.Meta.JsonObject) (hk : Defs.Meta.KeysFit m) :
    ∃ o, model.meta.RequestMetaObject.protocol_version m = ok o ∧
      match Defs.Meta.stringAt m Defs.Meta.protocolVersionKey with
      | none => o = none
      | some s => ∃ pv, o = some pv ∧ PVOf pv s := by
  obtain ⟨o, ho, hP⟩ := Proofs.External.WP.exists_ok_of_spec
    (rmcp.model.meta.RequestMetaObject.protocol_version_spec m hk)
  refine ⟨o, ho, ?_⟩
  unfold Defs.Meta.stringAt
  revert hP
  cases Defs.Skill.mapLookup m Defs.Meta.protocolVersionKey with
  | none => intro h; exact h
  | some v =>
    intro h
    cases v with
    | String s =>
      simp only [Defs.Meta.ProtocolVersionDecodes] at h
      simp only [Option.bind_some, Defs.Meta.stringOfValue]
      split at h
      · obtain ⟨b, hb, hr⟩ := h; exact ⟨_, hr, Or.inr ⟨b, hb, rfl⟩⟩
      · exact ⟨_, h, Or.inl rfl⟩
    | _ => simpa [Defs.Meta.ProtocolVersionDecodes, Defs.Meta.stringOfValue] using h

theorem as_str_of_PVOf {pv : model.ProtocolVersion} {s : String} (h : PVOf pv s)
    (hs : Defs.Skill.UsizeFits s) :
    ∃ str, model.ProtocolVersion.as_str pv = ok str ∧ str.val = Defs.utf8Bytes s := by
  have hf : Defs.Meta.VersionFits pv := by
    intro t ht
    rcases h with h | ⟨b, _, h⟩
    · rw [h] at ht; cases ht; exact hs
    · rw [h] at ht; cases ht
  obtain ⟨str, h1, h2⟩ := Proofs.Model.Meta.exists_as_str_eq_ok pv hf
  refine ⟨str, h1, ?_⟩
  rw [h2]
  rcases h with h | ⟨b, hb, h⟩
  · rw [h]; rfl
  · rw [h]; exact hb

theorem meta_mismatch_of_PVOf {pv : model.ProtocolVersion} {s : String} (h : PVOf pv s)
    (hv : Str) (hs : ExtModel.strOfBytes? hv.val = some (Defs.Text.textOf hv.val)) :
    transport.streamable_http_server.tower.prim.meta_mismatch_message hv pv =
      ok ("MCP-Protocol-Version header (" ++ Defs.Text.textOf hv.val ++
        ") does not match request _meta protocolVersion (" ++ s ++ ")") := by
  rcases h with h | ⟨b, hb, h⟩ <;> subst h
  · simp [transport.streamable_http_server.tower.prim.meta_mismatch_message,
      Str.Insts.AllocBorrowToOwnedString.to_owned, hs]
  · simp [transport.streamable_http_server.tower.prim.meta_mismatch_message,
      Str.Insts.AllocBorrowToOwnedString.to_owned, hs, hb, Proofs.External.Utf8.utf8Bytes_eq_utf8,
      Proofs.External.Utf8.strOfBytes?_utf8]

theorem protocolVersionText?_eq (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    :
    protocolVersionText? headers =
      (firstHeaderValue headers Defs.HttpHeader.protocolVersionKey).bind
        (fun v => if isHeaderText v then some v.inner.data.val else none) := by
  unfold protocolVersionText?
  cases firstHeaderValue headers Defs.HttpHeader.protocolVersionKey <;> rfl


theorem missing_refusal_eq (jrr : model.JsonRpcRequest model.ClientRequest)
    (vec : alloc.vec.Vec Str)
    (hmsg : transport.streamable_http_server.tower.prim.missing_meta_message (alloc.vec.Vec.deref
        vec) =
      ok ("Invalid params: request _meta is missing or has malformed required fields: " ++
        ", ".intercalate (Defs.Meta.missingRequiredKeys (requestMeta jrr.request)
          (Defs.utf8Bytes Defs.Meta.draftVersion)))) :
    (do
      let nos ← model.NumberOrString.Insts.CoreCloneClone.clone jrr.id
      let s := alloc.vec.Vec.deref vec
      let s1 ← transport.streamable_http_server.tower.prim.missing_meta_message s
      let r ← invalid_params_jsonrpc_response
        (core.convert.IntoFrom alloc.borrow.CowAStrString.Insts.CoreConvertFromString) (some nos) s1
      let er ← core.convert.IntoFrom.into
          ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever r
      ok (core.result.Result.Err er) : Result (core.result.Result Unit ErrorResponse)) =
    ok (protocolCheckResult (some (.metaMissing jrr.id
      (Defs.Meta.missingRequiredKeys (requestMeta jrr.request) (Defs.utf8Bytes
          Defs.Meta.draftVersion))))) := by
  simp only [clone_eq, bind_ok, hmsg, invalid_params_eq _ _ _ _ (into_owned _), into_response_eq,
    protocolCheckResult, ProtocolRefusal.response, ProtocolRefusal.jsonRpcError]

theorem validate_request_protocol_version_meta_eq
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (h_keys : MetaKeysFit message) (h_version : MetaVersionFits message) :
    validate_request_protocol_version_meta headers message =
      ok (protocolCheckResult (metaVersionRefusal headers message)) := by
  unfold validate_request_protocol_version_meta metaVersionRefusal
  cases message with
  | Request jrr =>
    simp only [is_initialize_request_eq, bind_ok]
    cases hh : isHandshakeRequest jrr.request
    · have hk := h_keys jrr rfl
      simp only [Bool.false_eq_true, ite_false, is_discover_request_eq, request_meta_eq,
        get_header_pv, bind_ok, metaVersion, protocolVersionText?_eq]
      obtain ⟨o, ho, hP⟩ := protocol_version_cases (requestMeta jrr.request) hk
      obtain ⟨vec, hvec, hmsg⟩ := missing_message_eq (requestMeta jrr.request) hk
      have hmiss := missing_refusal_eq jrr vec hmsg
      cases hf : firstHeaderValue headers Defs.HttpHeader.protocolVersionKey with
      | none =>
        simp only [ho, bind_ok, Option.bind_none]
        revert hP
        cases hs : Defs.Meta.stringAt (requestMeta jrr.request) Defs.Meta.protocolVersionKey with
        | none =>
          intro hP; subst hP
          cases isDiscoverRequest jrr.request
          · simp only [Bool.false_eq_true, ite_false, core.option.Option.is_some_and, bind_ok,
              Option.any_none, Bool.or_false, protocolCheckResult]
          · simp only [ite_true, hvec, bind_ok, Bool.true_or, hmiss]
        | some s =>
          rintro ⟨pv, hpv, -⟩; subst hpv
          simp only [clone_eq, bind_ok, header_mismatch_eq _ _ _ _ (into_borrowed _),
            into_response_eq, protocolCheckResult, ProtocolRefusal.response,
            ProtocolRefusal.jsonRpcError]
      | some v =>
        simp only [Proofs.Transport.TowerChecks.to_str_eq, bind_ok, Option.bind_some]
        cases ht : isHeaderText v
        · simp only [Bool.false_eq_true, ite_false, core.result.Result.ok, bind_ok, ho]
          revert hP
          cases hs : Defs.Meta.stringAt (requestMeta jrr.request) Defs.Meta.protocolVersionKey with
          | none =>
            intro hP; subst hP
            cases isDiscoverRequest jrr.request
            · simp only [Bool.false_eq_true, ite_false, core.option.Option.is_some_and, bind_ok,
                Option.any_none, Bool.or_false, protocolCheckResult]
            · simp only [ite_true, hvec, bind_ok, Bool.true_or, hmiss]
          | some s =>
            rintro ⟨pv, hpv, -⟩; subst hpv
            simp only [clone_eq, bind_ok, header_mismatch_eq _ _ _ _ (into_borrowed _),
              into_response_eq, protocolCheckResult, ProtocolRefusal.response,
              ProtocolRefusal.jsonRpcError]
        · simp only [ite_true, core.result.Result.ok, bind_ok, ho]
          revert hP
          cases hs : Defs.Meta.stringAt (requestMeta jrr.request) Defs.Meta.protocolVersionKey with
          | none =>
            intro hP; subst hP
            cases isDiscoverRequest jrr.request
            · simp only [Bool.false_eq_true, ite_false, core.option.Option.is_some_and,
                Option.any_some, Bool.false_or]
              erw [meta_closure_eq]
              simp only [bind_ok]
              cases atLeastDraftVersion v.inner.data.val
              · simp only [Bool.false_eq_true, ite_false, protocolCheckResult]
              · simp only [ite_true, hvec, bind_ok, hmiss]
            · simp only [ite_true, hvec, bind_ok, Bool.true_or, hmiss]
          | some s =>
            rintro ⟨pv, hpv, hPV⟩; subst hpv
            have hfit : Defs.Skill.UsizeFits s := by
              apply h_version jrr rfl s
              unfold Defs.Meta.stringAt at hs
              cases hl : Defs.Skill.mapLookup (requestMeta jrr.request) Defs.Meta.protocolVersionKey
                  with
              | none => rw [hl] at hs; cases hs
              | some w =>
                rw [hl] at hs
                cases w <;> simp_all [Defs.Meta.stringOfValue]
            obtain ⟨str, hstr, hstrv⟩ := as_str_of_PVOf hPV hfit
            simp only [hstr, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq, hstrv]
            by_cases he : v.inner.data.val = Defs.utf8Bytes s
            · simp only [he, decide_true, ite_true, protocolCheckResult]
            · simp only [he, decide_false, Bool.false_eq_true, ite_false, clone_eq, bind_ok,
                meta_mismatch_of_PVOf hPV _ (strOfBytes?_of_isHeaderText v ht),
                header_mismatch_eq _ _ _ _ (into_owned _), into_response_eq, protocolCheckResult,
                ProtocolRefusal.response, ProtocolRefusal.jsonRpcError]
    · simp only [ite_true, protocolCheckResult]
  | _ => rfl


/-! ### PH11 -/

theorem standard_closure_eq {T0 : Type}
    (inst : core.ops.function.Fn T0 Str (Option (alloc.rcs.arc.Arc Defs.Meta.JsonObject)))
    (c : validate_standard_headers.closure T0) (t : Str) :
    validate_standard_headers.closure.Insts.CoreOpsFunctionFnOnceTupleShared2StrBool.call_once inst
      c t = ok (atLeastDraftVersion t.val) := by
  simp only
      [validate_standard_headers.closure.Insts.CoreOpsFunctionFnOnceTupleShared2StrBool.call_once,
    model.ProtocolVersion.STANDARD_HEADERS, as_str_draft, bind_ok, ge_str_eq,
    atLeastDraftVersion_eq]

theorem standardHeadersRequired_eq
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    standardHeadersRequired headers =
      ((firstHeaderValue headers Defs.HttpHeader.protocolVersionKey).bind
        (fun v => if isHeaderText v then some v.inner.data.val else none)).any
            atLeastDraftVersion := by
  unfold standardHeadersRequired; rw [protocolVersionText?_eq]

/-- The gate: below it, `Ok`; above it, the rest. -/
theorem validate_standard_headers_gate {T0 : Type}
    (inst : core.ops.function.Fn T0 Str (Option (alloc.rcs.arc.Arc Defs.Meta.JsonObject)))
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (tool_schema : T0) :
    validate_standard_headers inst headers message tool_schema =
      if standardHeadersRequired headers then
        (do
          let r ← standard_headers_request_id headers message
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            match val with
            | none => ok (core.result.Result.Ok ())
            | some request_id => do
              let r1 ← transport.streamable_http_server.tower.prim.body_headers_check inst headers
                message tool_schema
              match r1 with
              | core.result.Result.Ok _ => ok (core.result.Result.Ok ())
              | core.result.Result.Err reason => do
                let r2 ← header_mismatch_jsonrpc_response
                  (core.convert.IntoFrom alloc.borrow.CowAStrString.Insts.CoreConvertFromString)
                  request_id reason
                let er ← core.convert.IntoFrom.into
                  ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever r2
                ok (core.result.Result.Err er)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame ErrorResponse) residual)
      else ok (core.result.Result.Ok ()) := by
  unfold validate_standard_headers
  rw [standardHeadersRequired_eq, get_header_pv, bind_ok]
  cases firstHeaderValue headers Defs.HttpHeader.protocolVersionKey with
  | none => simp only [core.option.Option.is_some_and, bind_ok, Option.bind_none, Option.any_none,
      Bool.false_eq_true, ite_false]
  | some v =>
    simp only [Proofs.Transport.TowerChecks.to_str_eq, bind_ok, Option.bind_some]
    by_cases ht : isHeaderText v = true
    · simp only [ht, ite_true, core.result.Result.ok, bind_ok, core.option.Option.is_some_and,
        Option.any_some]
      erw [standard_closure_eq]
      rw [bind_ok]
      rfl
    · simp only [ht, Bool.false_eq_true, ite_false, core.result.Result.ok, bind_ok,
        core.option.Option.is_some_and, Option.any_none]

theorem body_headers_check_eq {T0 : Type}
    (inst : core.ops.function.Fn T0 Str (Option (alloc.rcs.arc.Arc Defs.Meta.JsonObject)))
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (tool_schema : T0) (schema : Option (alloc.rcs.arc.Arc Defs.Meta.JsonObject))
    (h_schema : ∀ toolName, ExtModel.toolsCallName message = some toolName →
      inst.FnMutInst.FnOnceInst.call_once tool_schema toolName = ok schema) :
    transport.streamable_http_server.tower.prim.body_headers_check inst headers message tool_schema
        =
      ok (transport.streamable_http_server.tower.prim.body_headers_check.outcome
        (ExtModel.standardHeadersOutcome headers message
          ((ExtModel.toolsCallName message).bind fun _ => schema.map (·.data)))) := by
  unfold transport.streamable_http_server.tower.prim.body_headers_check
  cases hn : ExtModel.toolsCallName message with
  | none => rfl
  | some nm => simp only [h_schema nm hn, bind_ok, Option.bind_some]

theorem headerNameOf?_method :
    ExtModel.headerNameOf? transport.common.http_header.HEADER_MCP_METHOD.val =
      some (Defs.utf8Bytes "mcp-method") := by
  unfold transport.common.http_header.HEADER_MCP_METHOD
  rw [Proofs.External.Utf8.toStr_val]
  decide +kernel

theorem header_values_method (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    ∃ vec, transport.streamable_http_server.tower.prim.header_values headers
      transport.common.http_header.HEADER_MCP_METHOD = ok vec ∧
      vec.val = (headerValues headers (Defs.utf8Bytes "mcp-method")).take 2 := by
  have hl : ((headerValues headers (Defs.utf8Bytes "mcp-method")).take 2).length ≤ 2 :=
    List.length_take_le _ _
  have h : 8 * ((headerValues headers (Defs.utf8Bytes "mcp-method")).take 2).length ≤
      ExtModel.maxStringBytes ∧
      ((headerValues headers (Defs.utf8Bytes "mcp-method")).take 2).length ≤ Usize.max := by
    unfold ExtModel.maxStringBytes
    constructor <;> scalar_tac
  refine ⟨alloc.vec.Vec.from _ h.2, ?_, ?_⟩
  · simp only [transport.streamable_http_server.tower.prim.header_values, ExtModel.headerValuesOf,
      headerNameOf?_method, ExtModel.collectVec]
    split
    · rfl
    · contradiction
  · exact alloc.vec.Vec.from_val _ _

theorem vec_index_zero {T : Type} (vec : alloc.vec.Vec T) (x : T) (l : List T)
    (h : vec.val = x :: l) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) vec 0#usize = ok x := by
  have h' : vec.slice.val = x :: l := h
  simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize, h']

theorem vec_len_eq {T : Type} (vec : alloc.vec.Vec T) :
    (alloc.vec.Vec.len vec).val = vec.val.length := by
  simp [alloc.vec.Vec.len]

theorem validate_initialize_method_header_eq
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (request_id : model.NumberOrString) :
    validate_initialize_method_header headers request_id =
      ok (protocolCheckResult (handshakeMethodRefusal headers request_id)) := by
  obtain ⟨vec, hvec, hval⟩ := header_values_method headers
  unfold validate_initialize_method_header handshakeMethodRefusal
  rw [hvec, bind_ok]
  revert hval
  cases headerValues headers (Defs.utf8Bytes "mcp-method") with
  | nil =>
    intro hval
    simp [alloc.vec.Vec.is_empty, hval, protocolCheckResult]
  | cons v rest =>
    cases rest with
    | nil =>
      intro hval
      have h1 : alloc.vec.Vec.is_empty vec = ok false := by
        simp [alloc.vec.Vec.is_empty, hval]
      have hl1 : (alloc.vec.Vec.len vec).val = 1 := by rw [vec_len_eq, hval]; rfl
      have hn : ¬ (alloc.vec.Vec.len vec > 1#usize) := by scalar_tac
      simp only [h1, bind_ok, Bool.false_eq_true, ite_false, hn,
        vec_index_zero vec v [] (by rw [hval]; rfl),
        transport.streamable_http_server.tower.prim.is_initialize_value]
      by_cases he : v.inner.data.val = Defs.utf8Bytes ExtModel.handshakeMethod
      · simp only [Proofs.External.Utf8.utf8Bytes_eq_utf8] at he
        simp only [he, decide_true, ite_true, protocolCheckResult,
            Proofs.External.Utf8.utf8Bytes_eq_utf8,
          handshakeMethod_eq_initializeMethod]
      · have he' : ¬ v.inner.data.val = ExtModel.utf8 ExtModel.handshakeMethod := he
        simp only [he', decide_false, Bool.false_eq_true, ite_false, he, clone_eq, bind_ok,
          transport.streamable_http_server.tower.prim.method_mismatch_message,
          header_mismatch_eq _ _ _ _ (into_owned _), into_response_eq, protocolCheckResult,
          ProtocolRefusal.response, ProtocolRefusal.jsonRpcError, Defs.TransportClient.lossyText,
          ← handshakeMethod_eq_initializeMethod]
        rfl
    | cons w rest =>
      intro hval
      have h1 : alloc.vec.Vec.is_empty vec = ok false := by
        simp [alloc.vec.Vec.is_empty, hval]
      have hl1 : (alloc.vec.Vec.len vec).val = 2 := by rw [vec_len_eq, hval]; rfl
      have hn : alloc.vec.Vec.len vec > 1#usize := by scalar_tac
      simp only [h1, bind_ok, Bool.false_eq_true, ite_false, hn, ite_true, clone_eq,
        header_mismatch_eq _ _ _ _ (into_borrowed _), into_response_eq, protocolCheckResult,
        ProtocolRefusal.response, ProtocolRefusal.jsonRpcError]
      congr

theorem standard_headers_request_id_eq
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage) :
    standard_headers_request_id headers message =
      ok (match message with
        | .Request jrr =>
          if isHandshakeRequest jrr.request then
            match handshakeMethodRefusal headers jrr.id with
            | none => .Ok none
            | some r => .Err r.response
          else .Ok (some (some jrr.id))
        | .Notification _ => .Ok (some none)
        | .Response _ => .Ok none
        | .Error _ => .Ok none) := by
  unfold standard_headers_request_id
  cases message with
  | Request jrr =>
    simp only [is_initialize_request_eq, bind_ok]
    cases isHandshakeRequest jrr.request
    · simp only [Bool.false_eq_true, ite_false, clone_eq, bind_ok]
    · simp only [ite_true, validate_initialize_method_header_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      cases handshakeMethodRefusal headers jrr.id with
      | none => simp only [protocolCheckResult, bind_ok]
      | some r =>
        simp only [protocolCheckResult, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
  | _ => rfl

theorem validate_standard_headers_eq_of_call_once_eq {T0 : Type}
    (inst : core.ops.function.Fn T0 Str (Option (alloc.rcs.arc.Arc Defs.Meta.JsonObject)))
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (tool_schema : T0) (schema : Option (alloc.rcs.arc.Arc Defs.Meta.JsonObject))
    (h_schema : ∀ toolName, ExtModel.toolsCallName message = some toolName →
      inst.FnMutInst.FnOnceInst.call_once tool_schema toolName = ok schema) :
    validate_standard_headers inst headers message tool_schema =
      ok (standardHeadersAnswer headers message
        ((ExtModel.toolsCallName message).bind fun _ => schema.map (·.data))) := by
  rw [validate_standard_headers_gate]
  unfold standardHeadersAnswer
  cases standardHeadersRequired headers
  · rfl
  · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
      standard_headers_request_id_eq, bind_ok]
    cases message with
    | Request jrr =>
      cases hh : isHandshakeRequest jrr.request
      · simp only [hh, Bool.false_eq_true, ite_false, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok, body_headers_check_eq inst headers _ tool_schema schema h_schema]
        cases ExtModel.standardHeadersOutcome headers (.Request jrr)
            ((ExtModel.toolsCallName (.Request jrr)).bind fun _ => schema.map (·.data)) with
        | none => rfl
        | some reason =>
          simp only [transport.streamable_http_server.tower.prim.body_headers_check.outcome,
            header_mismatch_eq _ _ _ _ (into_owned _), bind_ok, into_response_eq,
            ProtocolRefusal.response, ProtocolRefusal.jsonRpcError]
      · simp only [hh, ite_true, core.result.Result.Insts.CoreOpsTry.branch]
        cases handshakeMethodRefusal headers jrr.id with
        | none => simp only [protocolCheckResult, bind_ok]
        | some r =>
          simp only [protocolCheckResult,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok, bind_ok]
    | Notification n =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        body_headers_check_eq inst headers _ tool_schema schema h_schema]
      cases ExtModel.standardHeadersOutcome headers (.Notification n)
          ((ExtModel.toolsCallName (.Notification n)).bind fun _ => schema.map (·.data)) with
      | none => rfl
      | some reason =>
        simp only [transport.streamable_http_server.tower.prim.body_headers_check.outcome,
          header_mismatch_eq _ _ _ _ (into_owned _), bind_ok, into_response_eq,
          ProtocolRefusal.response, ProtocolRefusal.jsonRpcError]
    | _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]


/-! ### PH08 -/

theorem message_has_eq (m : ClientMessage) (hk : MetaKeysFit m) :
    message_has_per_request_protocol_version m = ok (hasMetaVersion m) := by
  unfold message_has_per_request_protocol_version hasMetaVersion
  cases m with
  | Request jrr =>
    obtain ⟨o, ho, hs⟩ := protocol_version_isSome _ (hk jrr rfl)
    simp only [request_meta_eq, ho, bind_ok, core.option.Option.is_some, metaVersion, hs]
  | _ => rfl

theorem headerNameOf?_literal :
    ExtModel.headerNameOf? (toStr "MCP-Protocol-Version").val = some
        Defs.HttpHeader.protocolVersionKey := by
  rw [Proofs.External.Utf8.toStr_val]
  decide +kernel

theorem header_protocol_version_eq
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    ∃ o, transport.streamable_http_server.tower.prim.header_protocol_version headers = ok o ∧
      o.map Defs.Meta.versionBytes = protocolVersionText? headers ∧
      ∀ pv, o = some pv → Defs.Meta.VersionFits pv := by
  unfold transport.streamable_http_server.tower.prim.header_protocol_version
  simp only [transport.streamable_http_server.tower.prim.get_header, headerNameOf?_literal, bind_ok]
  rw [protocolVersionText?_eq]
  change ∃ o, (match (firstHeaderValue headers Defs.HttpHeader.protocolVersionKey).bind
      ExtModel.headerValueText? with
    | none => ok none
    | some t =>
      match ExtModel.strOfBytes? t.val with
      | none => ok none
      | some s => model.meta.prim.decode_protocol_version (.String s)) = ok o ∧ _ ∧ _
  cases firstHeaderValue headers Defs.HttpHeader.protocolVersionKey with
  | none => exact ⟨none, rfl, rfl, by simp⟩
  | some v =>
    have hiv : ExtModel.isValidHeaderAscii = Defs.HttpHeader.isValidHeaderByte := rfl
    simp only [Option.bind_some, ExtModel.headerValueText?, hiv]
    by_cases ht : isHeaderText v = true
    · have ht' : v.inner.data.val.all Defs.HttpHeader.isValidHeaderByte = true := ht
      simp only [ht', ite_true, strOfBytes?_of_isHeaderText v ht]
      have hu : v.inner.data.val = ExtModel.utf8 (Defs.Text.textOf v.inner.data.val) :=
        (Proofs.External.Utf8.strOfBytes?_eq_some_iff _ _).1 (strOfBytes?_of_isHeaderText v ht)
      obtain ⟨r, hr, hP⟩ := Proofs.External.WP.exists_ok_of_spec
        (Proofs.Model.Meta.decode_protocol_version_protocolVersionDecodes
          (.String (Defs.Text.textOf v.inner.data.val)))
      refine ⟨r, hr, ?_, ?_⟩
      · simp only [Defs.Meta.ProtocolVersionDecodes] at hP
        split at hP
        · obtain ⟨b, hb, hr'⟩ := hP; subst hr'
          simp only [Option.map_some, Defs.Meta.versionBytes, hb, isHeaderText] at ht ⊢
          simp only [ht, ite_true, Proofs.External.Utf8.utf8Bytes_eq_utf8, ← hu]
        · subst hP
          simp only [Option.map_some, Defs.Meta.versionBytes, isHeaderText] at ht ⊢
          simp only [ht, ite_true, Proofs.External.Utf8.utf8Bytes_eq_utf8, ← hu]
      · intro pv hpv t ht2
        simp only [Defs.Meta.ProtocolVersionDecodes] at hP
        split at hP
        · obtain ⟨b, hb, hr'⟩ := hP; rw [hr'] at hpv; cases hpv; cases ht2
        · rw [hP] at hpv; cases hpv; cases ht2
          exact Proofs.Model.Meta.usizeFits_of_val_eq hu
    · have ht' : ¬ v.inner.data.val.all Defs.HttpHeader.isValidHeaderByte = true := ht
      simp only [ht', ite_false, Bool.false_eq_true]
      refine ⟨none, rfl, ?_, by simp⟩
      simp only [Bool.not_eq_true] at ht
      simp [ht]

theorem uses_legacy_lifecycle_eq (v : model.ProtocolVersion) (d : Bool)
    (h : Defs.Meta.VersionFits v) :
    service.uses_legacy_lifecycle (some v) d =
      ok (!d && decide (Defs.Meta.versionBytes v < Defs.utf8Bytes Defs.Meta.draftVersion)) := by
  cases d
  · simp only [service.uses_legacy_lifecycle, Bool.false_eq_true, ite_false,
      core.option.Option.is_none_or,
      service.uses_legacy_lifecycle.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ProtocolVersionBool.call_once,
      Proofs.Model.Initialization.has_initialize_eq v h, Bool.not_false, Bool.true_and]
    rfl
  · simp [service.uses_legacy_lifecycle]

theorem versionFits_2025 : Defs.Meta.VersionFits model.ProtocolVersion.V_2025_03_26 := by
  intro s h; unfold model.ProtocolVersion.V_2025_03_26 at h; cases h

theorem versionBytes_2025 :
    Defs.Meta.versionBytes model.ProtocolVersion.V_2025_03_26 = Defs.utf8Bytes "2025-03-26" := by
  unfold model.ProtocolVersion.V_2025_03_26; exact Proofs.External.Utf8.toStr_val _ _

theorem stringAt_fits (m : Defs.Meta.JsonObject) (s : String)
    (hv : Defs.Meta.StringAtFits m Defs.Meta.protocolVersionKey)
    (hs : Defs.Meta.stringAt m Defs.Meta.protocolVersionKey = some s) : Defs.Skill.UsizeFits s := by
  apply hv s
  unfold Defs.Meta.stringAt at hs
  cases hl : Defs.Skill.mapLookup m Defs.Meta.protocolVersionKey with
  | none => rw [hl] at hs; cases hs
  | some w =>
    rw [hl] at hs
    cases w <;> simp_all [Defs.Meta.stringOfValue]

theorem versionFits_of_PVOf {pv : model.ProtocolVersion} {s : String} (h : PVOf pv s)
    (hs : Defs.Skill.UsizeFits s) : Defs.Meta.VersionFits pv := by
  intro t ht
  rcases h with h | ⟨b, _, h⟩
  · rw [h] at ht; cases ht; exact hs
  · rw [h] at ht; cases ht

theorem versionBytes_of_PVOf {pv : model.ProtocolVersion} {s : String} (h : PVOf pv s) :
    Defs.Meta.versionBytes pv = Defs.utf8Bytes s := by
  rcases h with h | ⟨b, hb, h⟩
  · rw [h]; rfl
  · rw [h]; exact hb

theorem legacy_tail_eq (message : Option ClientMessage)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (hk : ∀ m, message = some m → MetaKeysFit m) (hv : ∀ m, message = some m → MetaVersionFits m)
    (hnot : ∀ m, message = some m → handshakeVersion? m = none) :
    (do
      let request ← request_of message
      let is_initialize ←
        core.option.Option.is_some_and
          is_legacy_request.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool
          request ()
      if is_initialize
      then ok (core.result.Result.Ok true)
      else
        let uses_discover_lifecycle ←
          core.option.Option.is_some_and
            is_legacy_request.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool
            request ()
        let from_body ←
          core.option.Option.and_then
            is_legacy_request.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestOptionProtocolVersion
            request ()
        let o1 ←
          core.option.Option.or_else
            is_legacy_request.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionProtocolVersion
            from_body headers
        let version ←
          lift (core.option.Option.unwrap_or o1
            model.ProtocolVersion.V_2025_03_26)
        let b ←
          service.uses_legacy_lifecycle (some version)
            uses_discover_lifecycle
        ok (core.result.Result.Ok b) : Result (core.result.Result Bool ErrorResponse)) =
      ok (core.result.Result.Ok (legacyLifecycle message headers)) := by
  obtain ⟨oh, hoh, hohv, hohf⟩ := header_protocol_version_eq headers
  have hfall : Defs.Meta.versionBytes (core.option.Option.unwrap_or oh
      model.ProtocolVersion.V_2025_03_26) =
      (protocolVersionText? headers).getD (Defs.utf8Bytes "2025-03-26") := by
    rw [← hohv]; cases oh <;> simp [versionBytes_2025]
  have hfallf : Defs.Meta.VersionFits (core.option.Option.unwrap_or oh
      model.ProtocolVersion.V_2025_03_26) := by
    cases oh
    · exact versionFits_2025
    · exact hohf _ rfl
  have hnoreq : ∀ (r : Option model.ClientRequest), r = none →
      (do
        let is_initialize ←
          core.option.Option.is_some_and
            is_legacy_request.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool
            r ()
        if is_initialize
        then ok (core.result.Result.Ok true)
        else
          let uses_discover_lifecycle ←
            core.option.Option.is_some_and
              is_legacy_request.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool
              r ()
          let from_body ←
            core.option.Option.and_then
              is_legacy_request.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestOptionProtocolVersion
              r ()
          let o1 ←
            core.option.Option.or_else
              is_legacy_request.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionProtocolVersion
              from_body headers
          let version ←
            lift (core.option.Option.unwrap_or o1
              model.ProtocolVersion.V_2025_03_26)
          let b ←
            service.uses_legacy_lifecycle (some version)
              uses_discover_lifecycle
          ok (core.result.Result.Ok b) : Result (core.result.Result Bool ErrorResponse)) =
        ok (core.result.Result.Ok (!false && decide
          ((protocolVersionText? headers).getD (Defs.utf8Bytes "2025-03-26") <
            Defs.utf8Bytes Defs.Meta.draftVersion))) := by
    intro r hr; subst hr
    simp only [core.option.Option.is_some_and, bind_ok, Bool.false_eq_true, ite_false,
      core.option.Option.and_then, core.option.Option.or_else,
      is_legacy_request.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionProtocolVersion.call_once,
      hoh, lift, uses_legacy_lifecycle_eq _ _ hfallf, hfall]
  cases message with
  | none =>
    simp only [request_of, bind_ok]
    rw [hnoreq none rfl]
    rfl
  | some m =>
    cases m with
    | Request jrr =>
      have hk' := hk _ rfl jrr rfl
      have hv' := hv _ rfl jrr rfl
      have hh : isHandshakeRequest jrr.request = false := by
        have := hnot _ rfl
        cases hr : jrr.request <;> simp_all [handshakeVersion?, isHandshakeRequest]
      obtain ⟨vec, hvec, hvecv⟩ := Proofs.External.WP.exists_ok_of_spec
        (rmcp.model.meta.RequestMetaObject.missing_required_keys_spec (requestMeta jrr.request) _
            hk'
          versionFits_draft)
      rw [versionBytes_draft] at hvecv
      have hempty : alloc.vec.Vec.is_empty vec = ok
          (Defs.Meta.missingRequiredKeys (requestMeta jrr.request)
            (Defs.utf8Bytes Defs.Meta.draftVersion)).isEmpty := by
        have hlen := congrArg List.length hvecv
        simp only [List.length_map] at hlen
        simp only [alloc.vec.Vec.is_empty, ok.injEq]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, List.isEmpty_iff, ← List.length_eq_zero_iff,
          ← hlen]
      obtain ⟨o, ho, hP⟩ := protocol_version_cases (requestMeta jrr.request) hk'
      revert hP
      cases hs : Defs.Meta.stringAt (requestMeta jrr.request) Defs.Meta.protocolVersionKey with
      | none =>
        intro hP; subst hP
        simp only [request_of, bind_ok, core.option.Option.is_some_and,
          is_legacy_request.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool.call_once,
          is_initialize_request_eq, hh, Bool.false_eq_true, ite_false,
          is_legacy_request.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool.call_once,
          request_meta_eq, hvec, hempty, core.option.Option.and_then,
          is_legacy_request.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestOptionProtocolVersion.call_once,
          ho, legacyLifecycle, Option.bind_some, metaVersion, hs, core.option.Option.or_else,
          is_legacy_request.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionProtocolVersion.call_once,
          hoh, lift, uses_legacy_lifecycle_eq _ _ hfallf, hfall]
      | some s =>
        rintro ⟨pv, hpv, hPV⟩; subst hpv
        have hfit := stringAt_fits _ s hv' hs
        simp only [request_of, bind_ok, core.option.Option.is_some_and,
          is_legacy_request.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool.call_once,
          is_initialize_request_eq, hh, Bool.false_eq_true, ite_false,
          is_legacy_request.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool.call_once,
          request_meta_eq, hvec, hempty, core.option.Option.and_then,
          is_legacy_request.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestOptionProtocolVersion.call_once,
          ho, legacyLifecycle, Option.bind_some, metaVersion, hs, core.option.Option.or_else, lift,
          core.option.Option.unwrap_or,
          uses_legacy_lifecycle_eq _ _ (versionFits_of_PVOf hPV hfit), versionBytes_of_PVOf hPV]
    | _ =>
      simp only [request_of, bind_ok]
      rw [hnoreq none rfl]
      rfl


theorem initialize_version_eq (m : ClientMessage) (hH : HandshakeVersionFits m) :
    ∃ o, initialize_version m = ok o ∧
      o.map (fun p => (p.1.val, p.2)) = handshakeVersion? m ∧
      ∀ p, o = some p → ExtModel.IsUtf8 p.1.val := by
  cases m with
  | Request jrr =>
    cases hr : jrr.request with
    | InitializeRequest r =>
      obtain ⟨hf, hu⟩ := hH jrr r rfl hr
      obtain ⟨st, hst, hstv⟩ := Proofs.Model.Meta.exists_as_str_eq_ok _ hf
      refine ⟨some (st, jrr.id), ?_, ?_, ?_⟩
      · simp only [initialize_version, hr, hst, bind_ok, clone_eq]
      · simp only [handshakeVersion?, hr, Option.map_some, hstv]
      · intro p hp; cases hp
        simp only [hstv]
        cases hpv : r.params.protocol_version with
        | Borrowed b => exact hu b hpv
        | Owned t => exact ⟨t, rfl⟩
    | _ => exact ⟨none, by simp [initialize_version, hr], by simp [handshakeVersion?, hr], by simp⟩
  | _ => exact ⟨none, rfl, rfl, by simp⟩

theorem metaVersionRefusal_of_handshake (headers : http.header.map.HeaderMap
    http.header.value.HeaderValue)
    (m : ClientMessage) (p : List U8 × model.NumberOrString) (h : handshakeVersion? m = some p) :
    metaVersionRefusal headers m = none := by
  cases m with
  | Request jrr =>
    cases hr : jrr.request <;> simp_all [handshakeVersion?, metaVersionRefusal, isHandshakeRequest]
  | _ => simp [handshakeVersion?] at h

theorem validate_request_protocol_version_meta_of_handshake
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (m : ClientMessage) (p : List U8 × model.NumberOrString) (h : handshakeVersion? m = some p) :
    validate_request_protocol_version_meta headers m = ok (.Ok ()) := by
  cases m with
  | Request jrr =>
    have hh : isHandshakeRequest jrr.request = true := by
      cases hr : jrr.request <;> simp_all [handshakeVersion?, isHandshakeRequest]
    simp only [validate_request_protocol_version_meta, is_initialize_request_eq, hh, bind_ok,
      ite_true]
  | _ => simp [handshakeVersion?] at h

theorem is_legacy_request_eq (message : Option ClientMessage)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (h_fit : ∀ body, protocolVersionRejection headers (message.any hasMetaVersion) = some body →
      body.length ≤ ExtModel.maxStringBytes)
    (h_keys : ∀ m, message = some m → MetaKeysFit m)
    (h_version : ∀ m, message = some m → handshakeVersion? m = none → MetaVersionFits m)
    (h_handshake : ∀ m, message = some m → HandshakeVersionFits m) :
    is_legacy_request message headers = ok (legacyRequestAnswer message headers) := by
  have hhas : core.option.Option.is_some_and
      is_legacy_request.closure.Insts.CoreOpsFunctionFnOnceTupleShared2JsonRpcMessageClientRequestClientResultClientNotificationBool
      message () = ok (message.any hasMetaVersion) := by
    cases message with
    | none => rfl
    | some m =>
      simp only [core.option.Option.is_some_and,
        is_legacy_request.closure.Insts.CoreOpsFunctionFnOnceTupleShared2JsonRpcMessageClientRequestClientResultClientNotificationBool.call_once,
        message_has_eq m (h_keys m rfl), Option.any_some]
  unfold is_legacy_request legacyRequestAnswer
  rw [hhas, bind_ok, validate_protocol_version_header_eq]
  cases hrej : protocolVersionRejection headers (message.any hasMetaVersion) with
  | some body =>
    simp only [h_fit body hrej, ite_true, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  | none =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases message with
    | none =>
      exact legacy_tail_eq none headers (by simp) (by simp) (by simp)
    | some m =>
      obtain ⟨o, ho, hom, hou⟩ := initialize_version_eq m (h_handshake m rfl)
      dsimp only
      rw [ho, bind_ok]
      cases o with
      | none =>
        have hn : handshakeVersion? m = none := by rw [← hom]; rfl
        simp only [hn, Option.bind_none,
          validate_request_protocol_version_meta_eq headers m (h_keys m rfl) (h_version m rfl hn),
          bind_ok]
        cases metaVersionRefusal headers m with
        | some r =>
          simp only [protocolCheckResult, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
        | none =>
          simp only [protocolCheckResult, bind_ok,
            Option.isSome_none, Bool.false_or]
          exact legacy_tail_eq (some m) headers (fun m' h => by cases h; exact h_keys m rfl)
            (fun m' h => by cases h; exact h_version m rfl hn) (fun m' h => by cases h; exact hn)
      | some p =>
        obtain ⟨bv, rid⟩ := p
        have hp : handshakeVersion? m = some (bv.val, rid) := by rw [← hom]; rfl
        show (do
          let r1 ← validate_header_matches_init_body headers bv (some rid)
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ => do
            let r2 ← validate_request_protocol_version_meta headers m
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue _ => do
              let request ← request_of (some m)
              let is_initialize ←
                core.option.Option.is_some_and
                  is_legacy_request.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool
                  request ()
              if is_initialize
              then ok (core.result.Result.Ok true)
              else
                let uses_discover_lifecycle ←
                  core.option.Option.is_some_and
                    is_legacy_request.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool
                    request ()
                let from_body ←
                  core.option.Option.and_then
                    is_legacy_request.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestOptionProtocolVersion
                    request ()
                let o1 ←
                  core.option.Option.or_else
                    is_legacy_request.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionProtocolVersion
                    from_body headers
                let version ←
                  lift (core.option.Option.unwrap_or o1
                    model.ProtocolVersion.V_2025_03_26)
                let b ←
                  service.uses_legacy_lifecycle (some version)
                    uses_discover_lifecycle
                ok (core.result.Result.Ok b)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Bool (core.convert.FromSame ErrorResponse) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Bool (core.convert.FromSame ErrorResponse) residual) = _
        simp only [validate_header_matches_init_body_eq _ _ _ (hou _ rfl), hp,
          Option.bind_some]
        cases handshakeHeaderRefusal headers bv.val (some rid) with
        | some r =>
          simp only [protocolCheckResult, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
        | none =>
          have hmr := metaVersionRefusal_of_handshake headers m _ hp
          simp only [protocolCheckResult, core.result.Result.Insts.CoreOpsTry.branch,
            validate_request_protocol_version_meta_of_handshake headers m _ hp,
            hmr, Option.isSome_some, Bool.true_or]
          cases m with
          | Request jrr =>
            have hh : isHandshakeRequest jrr.request = true := by
              cases hr : jrr.request <;> simp_all [handshakeVersion?, isHandshakeRequest]
            simp only [request_of, core.option.Option.is_some_and,
              is_legacy_request.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ClientRequestBool.call_once,
              is_initialize_request_eq, hh, ite_true, bind_tc_ok]
          | _ => simp [handshakeVersion?] at hp


/-- PHC1 under (U) (the round-1 form). -/
theorem validate_header_matches_init_body_eq_ok_iff_of_utf8
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (body_version : Str)
    (request_id : Option model.NumberOrString) (h_utf8 : ExtModel.IsUtf8 body_version.val) :
    validate_header_matches_init_body headers body_version request_id = ok (.Ok ()) ↔
      ∀ v, firstHeaderValue headers Defs.HttpHeader.protocolVersionKey = some v →
        isHeaderText v = true ∧ v.inner.data.val = body_version.val := by
  rw [validate_header_matches_init_body_eq _ _ _ h_utf8]
  unfold handshakeHeaderRefusal
  constructor
  · intro h v hv
    rw [hv] at h
    by_cases ht : isHeaderText v = true
    · by_cases he : v.inner.data.val = body_version.val
      · exact ⟨ht, he⟩
      · simp [ht, he, protocolCheckResult] at h
    · simp [ht, protocolCheckResult] at h
  · intro h
    cases hv : firstHeaderValue headers Defs.HttpHeader.protocolVersionKey with
    | none => rfl
    | some v =>
      obtain ⟨ht, he⟩ := h v hv
      simp [ht, he, protocolCheckResult]


/-! ### PH11 round 2: the premise-free equation (PHC6) and the answer off the tail -/

/-- Off the tail or below the gate, the answer does not depend on the schema. -/
theorem standardHeadersAnswer_off_tail
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (x : Option Defs.Meta.JsonObject)
    (h : (standardHeadersRequired headers && reachesStandardHeadersTail message) = false) :
    standardHeadersAnswer headers message x = standardHeadersAnswer headers message none := by
  unfold standardHeadersAnswer
  cases hg : standardHeadersRequired headers
  · rfl
  · rw [hg, Bool.true_and] at h
    cases message with
    | Request jrr =>
      cases hh : isHandshakeRequest jrr.request
      · simp [reachesStandardHeadersTail, hh] at h
      · simp only [hh, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    | Notification n => simp [reachesStandardHeadersTail] at h
    | _ => rfl

/-- The tail after `body_headers_check`, for a request off the handshake: the answer. -/
theorem tail_request_eq (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (jrr : model.JsonRpcRequest model.ClientRequest) (hg : standardHeadersRequired headers = true)
    (hh : isHandshakeRequest jrr.request = false) (x : Option Defs.Meta.JsonObject) :
    (match transport.streamable_http_server.tower.prim.body_headers_check.outcome
        (ExtModel.standardHeadersOutcome headers (.Request jrr) x) with
      | core.result.Result.Ok _ => ok (core.result.Result.Ok ())
      | core.result.Result.Err reason => do
        let r2 ← header_mismatch_jsonrpc_response
          (core.convert.IntoFrom alloc.borrow.CowAStrString.Insts.CoreConvertFromString)
          (some jrr.id) reason
        let er ← core.convert.IntoFrom.into
          ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever r2
        ok (core.result.Result.Err er) : Result (core.result.Result Unit ErrorResponse)) =
      ok (standardHeadersAnswer headers (.Request jrr) x) := by
  unfold standardHeadersAnswer
  simp only [hg, Bool.not_true, Bool.false_eq_true, ite_false, hh]
  cases ExtModel.standardHeadersOutcome headers (.Request jrr) x with
  | none => rfl
  | some reason =>
    simp only [transport.streamable_http_server.tower.prim.body_headers_check.outcome,
      header_mismatch_eq _ _ _ _ (into_owned _), bind_ok, into_response_eq,
      ProtocolRefusal.response, ProtocolRefusal.jsonRpcError]

/-- The same for a notification (no id). -/
theorem tail_notification_eq (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (n : model.JsonRpcNotification model.ClientNotification)
    (hg : standardHeadersRequired headers = true) (x : Option Defs.Meta.JsonObject) :
    (match transport.streamable_http_server.tower.prim.body_headers_check.outcome
        (ExtModel.standardHeadersOutcome headers (.Notification n) x) with
      | core.result.Result.Ok _ => ok (core.result.Result.Ok ())
      | core.result.Result.Err reason => do
        let r2 ← header_mismatch_jsonrpc_response
          (core.convert.IntoFrom alloc.borrow.CowAStrString.Insts.CoreConvertFromString)
          none reason
        let er ← core.convert.IntoFrom.into
          ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever r2
        ok (core.result.Result.Err er) : Result (core.result.Result Unit ErrorResponse)) =
      ok (standardHeadersAnswer headers (.Notification n) x) := by
  unfold standardHeadersAnswer
  simp only [hg, Bool.not_true, Bool.false_eq_true, ite_false]
  cases ExtModel.standardHeadersOutcome headers (.Notification n) x with
  | none => rfl
  | some reason =>
    simp only [transport.streamable_http_server.tower.prim.body_headers_check.outcome,
      header_mismatch_eq _ _ _ _ (into_owned _), bind_ok, into_response_eq,
      ProtocolRefusal.response, ProtocolRefusal.jsonRpcError]

/-- PHC6 (premise-free equation). -/
theorem validate_standard_headers_eq_ite {T0 : Type}
    (inst : core.ops.function.Fn T0 Str (Option (alloc.rcs.arc.Arc Defs.Meta.JsonObject)))
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (tool_schema : T0) :
    validate_standard_headers inst headers message tool_schema =
      if standardHeadersRequired headers && reachesStandardHeadersTail message then
        match ExtModel.toolsCallName message with
        | none => ok (standardHeadersAnswer headers message none)
        | some toolName => do
          let schema ← inst.FnMutInst.FnOnceInst.call_once tool_schema toolName
          ok (standardHeadersAnswer headers message (schema.map (·.data)))
      else ok (standardHeadersAnswer headers message none) := by
  rw [validate_standard_headers_gate]
  cases hg : standardHeadersRequired headers
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and]
    unfold standardHeadersAnswer
    simp only [hg, Bool.not_false, ite_true]
  · simp only [ite_true, Bool.true_and, standard_headers_request_id_eq, bind_ok]
    cases message with
    | Request jrr =>
      cases hh : isHandshakeRequest jrr.request
      · simp only [hh, reachesStandardHeadersTail, Bool.not_false, ite_true, Bool.false_eq_true,
          ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        unfold transport.streamable_http_server.tower.prim.body_headers_check
        cases ExtModel.toolsCallName (.Request jrr) with
        | none => simp only [bind_ok]; exact tail_request_eq headers jrr hg hh none
        | some nm =>
          simp only [Std.bind_assoc, bind_ok]
          refine congrArg (bind _) (funext fun sc => ?_)
          exact tail_request_eq headers jrr hg hh _
      · simp only [hh, reachesStandardHeadersTail, Bool.not_true, ite_true, Bool.false_eq_true,
          ite_false, core.result.Result.Insts.CoreOpsTry.branch]
        unfold standardHeadersAnswer
        simp only [hg, hh, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        cases handshakeMethodRefusal headers jrr.id with
        | none => simp only [protocolCheckResult, bind_ok]
        | some r =>
          simp only [protocolCheckResult,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok, bind_ok]
    | Notification n =>
      simp only [reachesStandardHeadersTail, ite_true, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok]
      unfold transport.streamable_http_server.tower.prim.body_headers_check
      cases ExtModel.toolsCallName (.Notification n) with
      | none => simp only [bind_ok]; exact tail_notification_eq headers n hg none
      | some nm =>
        simp only [Std.bind_assoc, bind_ok]
        refine congrArg (bind _) (funext fun sc => ?_)
        exact tail_notification_eq headers n hg _
    | _ =>
      simp only [reachesStandardHeadersTail, Bool.false_eq_true, ite_false,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      unfold standardHeadersAnswer
      simp only [hg, Bool.not_true, Bool.false_eq_true, ite_false]

end Proofs.Transport.TowerProtocol

open Proofs.Transport

open Defs (utf8Bytes)
open Defs.Meta (JsonObject)
open Defs.Tower

namespace rmcp.transport.streamable_http_server.tower

/-! ## PH09: `message_has_per_request_protocol_version` (lines 469–476; patched 837–844) -/

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::message_has_per_request_protocol_version`** (PH09)

`true` exactly for a request whose stored `_meta` holds a JSON string under
`io.modelcontextprotocol/protocolVersion` (`hasMetaVersion`; any string, `""` included; a number is
not a version), the handshake request included (O11); `false` for a notification (even with a
`_meta` version, O5), a response and an error.

Relative to the opaque `ExtModel.extensionsRequestMeta`: the statement holds for every stored
`_meta` that meets (K) and says nothing about which a request has. Premise (K) (`h_keys`), only
for a request. Linkage `patch-27` (hunk M; `prim::request_meta`). Placement: internal (private;
called by PH08 and by the async handlers at lines 2210, 2264 and 2384, not translated). -/
@[step]
theorem message_has_per_request_protocol_version_spec (message : ClientMessage)
    (h_keys : MetaKeysFit message) :
    message_has_per_request_protocol_version message ⦃ (result : Bool) =>
      result = hasMetaVersion message ⦄ := by
  unfold message_has_per_request_protocol_version hasMetaVersion
  cases message with
  | Request jrr =>
    obtain ⟨o, ho, hs⟩ := TowerProtocol.protocol_version_isSome _ (h_keys jrr rfl)
    simp only [TowerProtocol.request_meta_eq, ho, bind_ok, core.option.Option.is_some, metaVersion,
        hs,
      WP.spec_ok]
  | _ => exact (WP.spec_ok _).2 rfl

/-! ## PH08: `is_legacy_request` (lines 531–588; patched 899–948) -/

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::is_legacy_request`** (PH08)

The one answer `legacyRequestAnswer` for every message and header map, in the Rust order of the
checks:
1. TR14 with `allow_unknown` the answer of PH09 (lines 535–536): a first `MCP-Protocol-Version`
   value that is not header text gets the 400 "Bad Request: Invalid MCP-Protocol-Version header
   encoding", an unknown version (byte for byte, O8) the 400 "Bad Request: Unsupported
   MCP-Protocol-Version: " with the value, unless the message has a `_meta` version (then every
   header text passes TR14, O11, O13); both with the default head and no `Content-Type` (TR14);
2. a handshake request: PH01 with its body version and its id (lines 538–546);
3. PH02 for every message (line 547; it passes notifications, responses, errors and the handshake
   request);
4. `Ok(true)` for a handshake request that passed, whatever its version (lines 554–560; O13);
5. else `Ok` of `legacyLifecycle`: not legacy if the stored `_meta` misses none of the keys required
   for 2026-07-28 (a JSON string under the version key and client capabilities that decode; O16),
   else legacy exactly when the `_meta` version, the first header text or
   `2025-03-26`, in this order, sorts before `2026-07-28` as text (O1, O9).
Without a message: 1 and 5 only.

Relative to: the opaque `ExtModel.extensionsRequestMeta` and `ExtModel.decodeClientCapabilities`
(through `missingRequiredKeys`), for every outcome that meets (K) and (V); the bodies
`ExtModel.textBody` (TR14) and `ExtModel.jsonRpcErrorBody` (PH01, PH02), unopened.

Premises: (F) (`h_fit`, the premise of TR14 for this `allow_unknown`; `_fail` of TR14 shows it
exact); (K) (`h_keys`) and (V) (`h_version`) for a message; (H) (`h_handshake`) for a handshake
request. Each is stronger than needed in the branches that do not read it.

Recorded: O1, O2 (a non-text header is refused by TR14 first), O8, O9, O11, O13, O14 (TR14 and
PH02 run here and again later on some paths; read from the source, not stated), O16, O20 (a request
with the handshake method whose `params` do not decode is not the handshake request: no PH01,
and step 4 does not apply). Exceptions, not premises: the `tracing` event of PH01 (lines 655–659,
`prim::warn_init_version_mismatch`, not modelled; nor a subscriber that panics or blocks); the
`join` overflow of the PH02 message (at most two keys, unreachable); the abort of `Arc::clone` of a
text id above `isize::MAX` references.
Linkage `patch-27` (hunks L1, K, M, H of `tower.rs` and L2 of `service.rs`; through PH01, PH02 and
PH09 also W, F, G, J) and, through TR14, patch 23. Placement: internal (private; called by the async
handlers, lines 2012, 2179 and 2511, not translated). -/
@[step]
theorem is_legacy_request_spec (message : Option ClientMessage)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (h_fit : ∀ body, protocolVersionRejection headers (message.any hasMetaVersion) = some body →
      body.length ≤ ExtModel.maxStringBytes)
    (h_keys : ∀ m, message = some m → MetaKeysFit m)
    (h_version : ∀ m, message = some m → MetaVersionFits m)
    (h_handshake : ∀ m, message = some m → HandshakeVersionFits m) :
    is_legacy_request message headers ⦃ (result : core.result.Result Bool ErrorResponse) =>
      result = legacyRequestAnswer message headers ⦄ := by
  rw [TowerProtocol.is_legacy_request_eq _ _ h_fit h_keys (fun m h _ => h_version m h) h_handshake,
    WP.spec_ok]

/-! ## PH10: `method_not_allowed_response` (lines 590–596; patched 968–975) -/

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::method_not_allowed_response`** (PH10)

The response `methodNotAllowed`: status 405, `HTTP/1.1`, the one header `allow: POST`, no
extension, and the opaque text body of "Method Not Allowed" (named only as the value returned). The
`expect("valid response")` (line 595) never panics. No premise.

Recorded: O12: `Allow: POST` also on the `GET` and `DELETE` paths that use it (lines 2020, 2023,
2512) where `handle` supports those methods (lines 1967–1977; read from the source, not stated).
Exception, not a premise: `MaxSizeReached` of `Builder::header` (HVD2), which one header on an
empty map cannot reach. Linkage `patch-27` (hunk N; `prim::static_text_body` from patch 23).
Placement: internal (private). -/
@[step]
theorem method_not_allowed_response_spec :
    method_not_allowed_response ⦃ (result : ErrorResponse) => result = methodNotAllowed ⦄ := by
  rw [TowerProtocol.method_not_allowed_eq, WP.spec_ok]

/-! ## PH05: `invalid_request_jsonrpc_response` (lines 613–624; patched 992–1003) -/

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::invalid_request_jsonrpc_response`** (PH05)

The 400 response `jsonRpcBadRequest` of the JSON-RPC error with code -32600 (`INVALID_REQUEST`), the
id `id` (none: no `id` member in the body, O15) and the converted message, kept as the `Cow` the
conversion returns: status 400, `HTTP/1.1`, the one header `content-type: application/json`, no
extension, and the opaque body `ExtModel.jsonRpcErrorBody` of that error (PHD8). The two
`expect`s (lines 618, 623) never panic.

Premise: caller code (`h_into`: `message.into()` returns `msg`; `_fail` is the failing case; a
conversion that does not return is not stated); in PH01 the argument is a `&str` literal or a
`String`, whose conversions return `Cow::Borrowed` and `Cow::Owned` of it. Exceptions, not premises:
(I) a conversion with side effects outside its argument, or whose result depends on anything else;
`MaxSizeReached` as PH10. Linkage `patch-27` (hunk J; `prim::jsonrpc_error_body`). Placement:
internal (private; called by PH01 and by the async handler at line 2497, not translated). -/
@[step]
theorem invalid_request_jsonrpc_response_spec {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (msg : alloc.borrow.Cow Str String)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = ok msg) :
    invalid_request_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message ⦃
      (result : ErrorResponse) =>
      result = jsonRpcBadRequest (jsonRpcError (-32600)#i32 id msg) ⦄ := by
  rw [TowerProtocol.invalid_request_eq _ id message msg h_into, WP.spec_ok]

/-- **Failure companion of `invalid_request_jsonrpc_response`** (PH05): a failure of the caller's
`message.into()` (inside `ErrorData::new`, `model.rs` line 679) is the failure of the call.
Placement: internal. -/
theorem invalid_request_jsonrpc_response_fail {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (e : Error)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = fail e) :
    invalid_request_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message =
      fail e := by
  simp only [invalid_request_jsonrpc_response, model.ErrorData.invalid_request,
    model.ErrorData.new, h_into, bind_fail]

/-! ## PH06: `invalid_params_jsonrpc_response` (lines 626–637; patched 1005–1016) -/

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::invalid_params_jsonrpc_response`** (PH06)

As PH05 with the code -32602 (`INVALID_PARAMS`): the 400 response `jsonRpcBadRequest` of the error
with that code, the id and the converted message. Premise, exceptions and the failing case as PH05.
Linkage `patch-27` (hunk J). Placement: internal (private; called by PH02, PH04). -/
@[step]
theorem invalid_params_jsonrpc_response_spec {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (msg : alloc.borrow.Cow Str String)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = ok msg) :
    invalid_params_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message ⦃
      (result : ErrorResponse) =>
      result = jsonRpcBadRequest (jsonRpcError (-32602)#i32 id msg) ⦄ := by
  rw [TowerProtocol.invalid_params_eq _ id message msg h_into, WP.spec_ok]

/-- **Failure companion of `invalid_params_jsonrpc_response`** (PH06): as PH05. Placement:
internal. -/
theorem invalid_params_jsonrpc_response_fail {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (e : Error)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = fail e) :
    invalid_params_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message =
      fail e := by
  simp only [invalid_params_jsonrpc_response, model.ErrorData.invalid_params,
    model.ErrorData.new, h_into, bind_fail]

/-! ## PH01: `validate_header_matches_init_body` (lines 640–669; patched 1029–1056) -/

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::validate_header_matches_init_body`** (PH01)

`Ok(())` exactly when `handshakeHeaderRefusal` finds no reason to refuse: there is no
`MCP-Protocol-Version` header (lines 645–647; the doc comment, line 639), or its first value is
header text equal to the body version byte for byte (line 654). Otherwise `Err` of the 400
`jsonRpcBadRequest` of the error -32600 with the caller's `request_id`: "Invalid Request:
MCP-Protocol-Version header is not valid UTF-8" for a value that is not header text (lines
648–653), else "Invalid Request: MCP-Protocol-Version header (<header>) does not match
<method> params.protocolVersion (<body>)" with the header text and the body version (lines
660–666; <method> is `Defs.ModelRest.initializeMethod`).

Premise (U) (`h_utf8`): the body version is UTF-8 (every `&str` is); only the mismatch reads it;
`validate_header_matches_init_body_fail` shows it exact there.

Recorded: O2 (a value that is not visible ASCII is refused), O3 (valid UTF-8 such as `é` gets the
"not valid UTF-8" message), O7 (the message repeats the header text), O8 (byte comparison: case,
leading and trailing blanks count), O9 (later values not read), O11 (a header that repeats the
body version passes, also an unknown version; in stateless mode the only check of that version,
read from the source, not stated). Exceptions, not premises: the `tracing` event of a mismatch
(lines 655–659, `prim::warn_init_version_mismatch`, hunk W, not modelled; nor a subscriber that
panics or blocks); the abort of `Arc::clone` of a text id (the `request_id.clone()` of line 650);
`MaxSizeReached` as PH05. Linkage `patch-27` (hunks H, F, W, G; through PH05 also J). Placement:
internal (private; called by PH08 and by the async handlers at lines 2293 and 2388, not
translated). -/
@[step]
theorem validate_header_matches_init_body_spec
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (body_version : Str)
    (request_id : Option model.NumberOrString) (h_utf8 : ExtModel.IsUtf8 body_version.val) :
    validate_header_matches_init_body headers body_version request_id ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result =
        protocolCheckResult (handshakeHeaderRefusal headers body_version.val request_id) ⦄ := by
  rw [TowerProtocol.validate_header_matches_init_body_eq _ _ _ h_utf8, WP.spec_ok]

/-- **Failure companion of `validate_header_matches_init_body`** (PH01): off UTF-8, a header text
that differs from the body version makes the model of `str::to_owned` (patched
`prim::init_mismatch_message`, line 416) fail with `undef`. Lean only: no Rust `&str` is such a
value. Placement: internal. -/
theorem validate_header_matches_init_body_fail
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (body_version : Str)
    (request_id : Option model.NumberOrString) (v : http.header.value.HeaderValue)
    (h_first : firstHeaderValue headers Defs.HttpHeader.protocolVersionKey = some v)
    (h_text : isHeaderText v = true) (h_ne : v.inner.data.val ≠ body_version.val)
    (h_utf8 : ¬ ExtModel.IsUtf8 body_version.val) :
    validate_header_matches_init_body headers body_version request_id = fail .undef := by
  have hb : ExtModel.strOfBytes? body_version.val = none :=
    (Proofs.External.Utf8.strOfBytes?_eq_none_iff _).2 fun s hs => h_utf8 ⟨s, hs⟩
  unfold validate_header_matches_init_body
  simp only [TowerProtocol.get_header_pv, h_first, bind_ok, Proofs.Transport.TowerChecks.to_str_eq,
    h_text, ite_true, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    Str.Insts.CoreCmpPartialEqStr.eq, h_ne, decide_false, Bool.false_eq_true, ite_false,
    transport.streamable_http_server.tower.prim.warn_init_version_mismatch,
    transport.streamable_http_server.tower.prim.init_mismatch_message,
    Str.Insts.AllocBorrowToOwnedString.to_owned, TowerProtocol.strOfBytes?_of_isHeaderText v h_text,
        hb,
    bind_fail]

/-! ## PH02: `validate_request_protocol_version_meta` (lines 671–720; patched 1058–1109) -/

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::validate_request_protocol_version_meta`** (PH02)

`Ok(())` exactly when `metaVersionRefusal` finds no reason to refuse; otherwise `Err` of the 400
`jsonRpcBadRequest` of its error, with the request's own id:
1. a notification, a response, an error or the handshake request: `Ok` (lines 675–680; O5);
2. no `_meta` version, and the request is `server/discover` (O4) or the first header value is text
   from 2026-07-28 on as text (O1): -32602 "Invalid params: request _meta is missing or has
   malformed required fields: " with the missing keys of `missingRequiredKeys` for 2026-07-28,
   joined with ", " (lines 686–700); else `Ok` (line 701);
3. a `_meta` version and no first header value that is text: -32020 "request _meta
   protocolVersion requires MCP-Protocol-Version header" (lines 703–709; O2);
4. a `_meta` version and a header text that differs from it byte for byte: -32020
   "MCP-Protocol-Version header (<header>) does not match request _meta protocolVersion
   (<version>)" (lines 710–718; O7, O8); equal: `Ok`.

Relative to the opaque `ExtModel.extensionsRequestMeta` (the stored `_meta`) and
`ExtModel.decodeClientCapabilities` (whether the client-capabilities key counts as missing), for
every outcome that meets (K) and (V). Premises (K) (`h_keys`) and (V) (`h_version`), only for a
request.

Recorded: O1, O2, O4, O5, O7, O8, O9, O11 (the handshake request is exempt), O20 (a request with
the handshake method whose `params` do not decode is checked as an ordinary request); the version
is not checked against the known ones. Read from the source, not stated: O14 (in stateless mode
this check runs after `get_service`; in legacy session mode it may run twice), O17 (in stateless
mode PH11 runs before this check). Exceptions, not premises: the `join` overflow of
`prim::missing_meta_message` (at most two keys, unreachable); the abort of `Arc::clone` of a text
id. Linkage `patch-27` (hunks K, M, H, F, G; through PH06 and PH07 also J). Placement: internal
(private; called by PH08 and the async handlers, not translated). -/
@[step]
theorem validate_request_protocol_version_meta_spec
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (h_keys : MetaKeysFit message) (h_version : MetaVersionFits message) :
    validate_request_protocol_version_meta headers message ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = protocolCheckResult (metaVersionRefusal headers message) ⦄ := by
  rw [TowerProtocol.validate_request_protocol_version_meta_eq _ _ h_keys h_version, WP.spec_ok]

/-! ## PH03: `validate_required_protocol_header` (lines 728–752; patched 1117–1143) -/

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::validate_required_protocol_header`** (PH03)

`Ok(())` exactly when `requiredHeaderRefusal` finds no reason to refuse: the flag
`stateless_protocol_metadata_required` is off (lines 733–735), the message is not a request (lines
736–739; exempt as O5 records for PH02 and PH04), it is the handshake request (lines 740–743), or
the map has an `MCP-Protocol-Version` value of any kind (line 744: also one that is not text or is
empty, O2; the name in any case, O8).
Otherwise `Err` of the 400 `jsonRpcBadRequest` of the error -32020 "Missing MCP-Protocol-Version
header for request requiring per-request protocol metadata" with the request's own id (lines
747–751), `server/discover` included (O4). No premise.

Recorded: O2, O4, O8, O11 (the handshake request is exempt), O20 (a request with the handshake
method whose `params` do not decode is checked as an ordinary request).

Exceptions, not premises: the abort of `Arc::clone` of a text id; `MaxSizeReached` as PH05.
Linkage `patch-27` (hunks K, H; through PH07 also J). Placement: internal (private; called by the
async handlers, not translated). -/
@[step]
theorem validate_required_protocol_header_spec (config : StreamableHttpServerConfig)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage) :
    validate_required_protocol_header config headers message ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = protocolCheckResult (requiredHeaderRefusal config headers message) ⦄ := by
  unfold validate_required_protocol_header requiredHeaderRefusal
  cases hflag : config.stateless_protocol_metadata_required
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, protocolCheckResult,
      WP.spec_ok]
  cases message with
  | Request jrr =>
    simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
      TowerProtocol.is_initialize_request_eq, bind_ok]
    cases isHandshakeRequest jrr.request
    · simp only [Bool.false_eq_true, ite_false,
        transport.streamable_http_server.tower.prim.contains_header, TowerProtocol.get_header_pv,
        bind_ok]
      cases firstHeaderValue headers Defs.HttpHeader.protocolVersionKey
      · simp only [Option.isSome_none, Bool.false_eq_true, ite_false, TowerProtocol.clone_eq,
          bind_ok,
          TowerProtocol.header_mismatch_eq _ _ _ _ (TowerProtocol.into_borrowed _),
              TowerProtocol.into_response_eq, protocolCheckResult,
          ProtocolRefusal.response, ProtocolRefusal.jsonRpcError, WP.spec_ok]
      · simp only [Option.isSome_some, ite_true, protocolCheckResult, WP.spec_ok]
    · simp only [ite_true, protocolCheckResult, WP.spec_ok]
  | _ => simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, protocolCheckResult,
      WP.spec_ok]

/-! ## PH04: `validate_required_protocol_meta` (lines 761–785; patched 1152–1177) -/

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::validate_required_protocol_meta`** (PH04)

`Ok(())` exactly when `requiredMetaRefusal` finds no reason to refuse: the flag is off (lines
765–767), the message is not a request (lines 768–770; O5), it is the handshake request or
`server/discover` (lines 771–776; O4), or its stored `_meta` holds a JSON string under the version
key (line 777; `""` counts, a number does not). Otherwise `Err` of the 400 `jsonRpcBadRequest` of
the error -32602 "Invalid params: request requires protocolVersion in request _meta" with the
request's own id (lines 780–784).

Relative to the opaque `ExtModel.extensionsRequestMeta`, for every outcome that meets (K). Premise
(K) (`h_keys`), only for a request (it is not read with the flag off or for an exempt request).

Recorded: O4, O5, O11 (the handshake request is exempt), O14 (in stateless mode this check runs
after `get_service`; read from the source, not stated), O20 (a request with the handshake method
whose `params` do not decode is checked as an ordinary request).

Exceptions, not premises: the abort of `Arc::clone` of a text id; `MaxSizeReached` as PH05.
Linkage `patch-27` (hunks K, M; through PH06 also J). Placement: internal (private; called by the
async handlers, not translated). -/
@[step]
theorem validate_required_protocol_meta_spec (config : StreamableHttpServerConfig)
    (message : ClientMessage) (h_keys : MetaKeysFit message) :
    validate_required_protocol_meta config message ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = protocolCheckResult (requiredMetaRefusal config message) ⦄ := by
  unfold validate_required_protocol_meta requiredMetaRefusal
  cases hflag : config.stateless_protocol_metadata_required
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, protocolCheckResult,
      WP.spec_ok]
  cases message with
  | Request jrr =>
    simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
      TowerProtocol.is_initialize_request_eq, TowerProtocol.is_discover_request_eq, bind_ok]
    cases isHandshakeRequest jrr.request
    · cases isDiscoverRequest jrr.request
      · obtain ⟨o, ho, hs⟩ := TowerProtocol.protocol_version_isSome _ (h_keys jrr rfl)
        simp only [Bool.false_eq_true, ite_false, Bool.or_false, TowerProtocol.request_meta_eq, ho,
          bind_ok, core.option.Option.is_some, hs, metaVersion]
        by_cases hb :
            (Defs.Meta.stringAt (requestMeta jrr.request) Defs.Meta.protocolVersionKey).isSome =
                true
        · simp only [hb, ite_true, protocolCheckResult, WP.spec_ok]
        · simp only [hb, Bool.false_eq_true, ite_false, TowerProtocol.clone_eq, bind_ok,
            TowerProtocol.invalid_params_eq _ _ _ _ (TowerProtocol.into_borrowed _),
                TowerProtocol.into_response_eq,
            protocolCheckResult, ProtocolRefusal.response, ProtocolRefusal.jsonRpcError,
            WP.spec_ok]
      · simp only [ite_true, Bool.or_true, protocolCheckResult, Bool.false_eq_true,
          ite_self, WP.spec_ok]
    · simp only [ite_true, Bool.true_or, protocolCheckResult, WP.spec_ok]
  | _ => simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, protocolCheckResult,
      WP.spec_ok]

/-! ## PH07: `header_mismatch_jsonrpc_response` (lines 968–979; patched 1360–1371) -/

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::header_mismatch_jsonrpc_response`** (PH07)

As PH05 with the code -32020 (`HEADER_MISMATCH`): the 400 response `jsonRpcBadRequest` of the
error with that code, the id and the converted message. Premise, exceptions and the failing case as
PH05. Linkage `patch-27` (hunk J). Placement: internal (private; called by PH02, PH03, PH11). -/
@[step]
theorem header_mismatch_jsonrpc_response_spec {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (msg : alloc.borrow.Cow Str String)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = ok msg) :
    header_mismatch_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message ⦃
      (result : ErrorResponse) =>
      result = jsonRpcBadRequest (jsonRpcError (-32020)#i32 id msg) ⦄ := by
  rw [TowerProtocol.header_mismatch_eq _ id message msg h_into, WP.spec_ok]

/-- **Failure companion of `header_mismatch_jsonrpc_response`** (PH07): as PH05. Placement:
internal. -/
theorem header_mismatch_jsonrpc_response_fail {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (e : Error)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = fail e) :
    header_mismatch_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message =
      fail e := by
  simp only [header_mismatch_jsonrpc_response, model.ErrorData.header_mismatch,
    model.ErrorData.new, h_into, bind_fail]

/-! ## PH11: `validate_standard_headers` (lines 990–1059; patched 1438–1464, with 1375–1427) -/

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::validate_standard_headers`**
(PH11)

The answer `standardHeadersAnswer` for the schema the closure returns:
1. the gate (lines 995–1001): unless the first `MCP-Protocol-Version` value is header text from
   2026-07-28 on as text, `Ok(())` for every message (O1, O9, O10);
2. a handshake request (lines 1004–1035): `Ok` without `Mcp-Method` value; -32020 "multiple
   Mcp-Method header values supplied; <method> requires exactly one" for two or more, even
   identical; for one value, `Ok` if it is the method name byte for byte, else -32020 "Mcp-Method
   header `<value>` does not match body method `<method>`" with the value decoded lossily; the
   request's own id; <method> is `Defs.ModelRest.initializeMethod`;
3. a response or an error: `Ok` (line 1040);
4. another request (its id) or a notification (no id): the opaque outcome
   `ExtModel.standardHeadersOutcome` of the headers, the message and, if `ExtModel.toolsCallName`
   gives a tool name, the schema of the closure (lines 1043–1058): `Ok` for `none`, else -32020
   with the reason as message.
Every refusal is the 400 `jsonRpcBadRequest` of its error.

The closure `tool_schema` is called only above the gate, on the tail (case 4), and there only when
`ExtModel.toolsCallName` gives a name, with that name (line 1054; hunk T,
`prim::body_headers_check`): the premise `h_schema` (caller code) is required only there, so the
statement rules out a call anywhere else (PHD17). That the call happens once is a property of the
model of hunk T, not stated. The failing case is `validate_standard_headers_fail`; a closure that
does not return is covered only by the equation `validate_standard_headers_eq` (PHC6).

Relative to the opaque `ExtModel.toolsCallName` and `ExtModel.standardHeadersOutcome` (PHD1: the
checks of `mcp_headers::validate_request_headers` are not covered), for every outcome; no statement
says which messages are `tools/call` or which headers pass.

Recorded: O1, O2 (a first version value that is not visible ASCII counts as absent), O5
(notifications checked, no id), O7 (the mismatch message repeats the `Mcp-Method` value, lossily),
O8, O9 (only the first version value; repeated `Mcp-Method` values refused), O10 (everything
skipped below the gate), O11 (the handshake branch checks only `Mcp-Method`), O14 (in stateless
mode this check runs after `get_service`; not stated), O17 (the order with PH02 depends on the
mode; not stated), O18 (a `tools/call` notification gets the schema lookup), O19, O20 (a request
with the handshake method whose `params` do not decode goes to the tail, not the handshake branch),
O21 (above the gate a response or an error passes unchecked, case 3).
Exceptions, not premises: (I) a closure with side effects outside its argument or state, or whose
result depends on anything else; (P) a closure whose `Drop` panics; the stack overflow of the
serialization of a deeply nested message or of the checks on a deeply nested schema (stated
exception of `prim::body_headers_check`); the abort of `Arc::clone` of a text id; `MaxSizeReached`
as PH05. Linkage `patch-27` (hunks H, K, A, T; through PH07 also J). Placement: internal (private;
called by the async handlers, not translated). -/
@[step]
theorem validate_standard_headers_spec {T0 : Type}
    (coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst :
      core.ops.function.Fn T0 Str (Option (alloc.rcs.arc.Arc JsonObject)))
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (tool_schema : T0) (schema : Option (alloc.rcs.arc.Arc JsonObject))
    (h_schema : standardHeadersRequired headers = true → reachesStandardHeadersTail message = true →
      ∀ toolName, ExtModel.toolsCallName message = some toolName →
        coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst.FnMutInst.FnOnceInst.call_once
          tool_schema toolName = ok schema) :
    validate_standard_headers coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst
      headers message tool_schema ⦃ (result : core.result.Result Unit ErrorResponse) =>
      result = standardHeadersAnswer headers message
        ((ExtModel.toolsCallName message).bind fun _ => schema.map (·.data)) ⦄ := by
  by_cases hg : (standardHeadersRequired headers && reachesStandardHeadersTail message) = true
  · rw [Bool.and_eq_true] at hg
    rw [TowerProtocol.validate_standard_headers_eq_of_call_once_eq _ _ _ _ schema (h_schema hg.1
        hg.2), WP.spec_ok]
  · rw [Bool.not_eq_true] at hg
    rw [TowerProtocol.validate_standard_headers_eq_ite, hg]
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact (TowerProtocol.standardHeadersAnswer_off_tail headers message _ hg).symm

/-- **Failure companion of `validate_standard_headers`** (PH11): above the gate, on the tail, with
a tool name, a failure of the closure's call on that name is the failure of the call (hunk T,
`prim::body_headers_check`). Placement: internal.

Witnesses of the premises: `h_gate`, the header `2026-07-28`; `h_tail`, a notification or a
request other than the handshake request; `h_call`, a closure that panics. `h_name` has no Lean
witness, as `ExtModel.toolsCallName` is opaque; in Rust a `tools/call` request or notification
whose `params.name` is text meets it (lines 1047–1054; `ph_standard_headers`). A case premise
allowed by the PHD20 clause of the rule "Protocol-header values" (`formal/docs/TRUSTED_BASE.md`).
-/
theorem validate_standard_headers_fail {T0 : Type}
    (coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst :
      core.ops.function.Fn T0 Str (Option (alloc.rcs.arc.Arc JsonObject)))
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (tool_schema : T0) (toolName : Str) (e : Error)
    (h_gate : standardHeadersRequired headers = true)
    (h_tail : reachesStandardHeadersTail message = true)
    (h_name : ExtModel.toolsCallName message = some toolName)
    (h_call :
      coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst.FnMutInst.FnOnceInst.call_once
        tool_schema toolName = fail e) :
    validate_standard_headers coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst
      headers message tool_schema = fail e := by
  have hb : transport.streamable_http_server.tower.prim.body_headers_check
      coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst headers message tool_schema =
      fail e := by
    unfold transport.streamable_http_server.tower.prim.body_headers_check
    rw [h_name]
    simp only [h_call, bind_fail]
  rw [TowerProtocol.validate_standard_headers_gate, h_gate]
  simp only [↓reduceIte]
  rw [TowerProtocol.standard_headers_request_id_eq, bind_ok]
  cases message with
  | Request jrr =>
    have hh : isHandshakeRequest jrr.request = false := by
      simpa [reachesStandardHeadersTail] using h_tail
    simp only [hh, Bool.false_eq_true, ite_false, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, hb, bind_fail]
  | Notification n =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hb, bind_fail]
  | _ => simp [reachesStandardHeadersTail] at h_tail

/-! ## Companions (PHC1–PHC6)

Kept by the owner (PHD18), apart from the eleven targets; all internal, and no docstring of a target
depends on them except PH11, which names PHC6 for a closure that does not return. PHC1 needs no
premise and is proved from the model, not from PH01 and its `_fail` (a body version that is not
UTF-8 with no header or a first value that is not text is outside both); PHC2 from PH03; PHC3
from PH04 except that it needs no premise; PHC4 from PH11 (its premise holds trivially below the
gate); PHC5 from PH08 except that it needs no (V); PHC6 implies PH11, PH11 `_fail` and PHC4. -/

/-- **PHC1: when PH01 passes**: `Ok(())` exactly when there is no `MCP-Protocol-Version` header or
its first value is header text equal to the body version byte for byte (lines 645–668). The doc
comment's "Absent header is allowed" (line 639). No premise; proved from the model: an absent first
value passes and a value that is not header text is refused before the body version is read (lines
645–653), a text one passes exactly when it equals the body version (line 654; off UTF-8 a mismatch
fails, `validate_header_matches_init_body_fail`, which is not `Ok` either).
Linkage `patch-27`, as PH01. -/
theorem validate_header_matches_init_body_eq_ok_iff
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (body_version : Str)
    (request_id : Option model.NumberOrString) :
    validate_header_matches_init_body headers body_version request_id = ok (.Ok ()) ↔
      ∀ v, firstHeaderValue headers Defs.HttpHeader.protocolVersionKey = some v →
        isHeaderText v = true ∧ v.inner.data.val = body_version.val := by
  by_cases hu : ExtModel.IsUtf8 body_version.val
  · exact TowerProtocol.validate_header_matches_init_body_eq_ok_iff_of_utf8 headers body_version
      request_id hu
  · constructor
    · intro h v hv
      by_cases ht : isHeaderText v = true
      · by_cases he : v.inner.data.val = body_version.val
        · exact ⟨ht, he⟩
        · rw [validate_header_matches_init_body_fail headers body_version request_id v hv ht he hu]
            at h
          simp at h
      · exfalso
        have hx : validate_header_matches_init_body headers body_version request_id =
            ok (protocolCheckResult (some (.headerNotText request_id))) := by
          unfold validate_header_matches_init_body
          have hf : isHeaderText v = false := by simpa using ht
          simp only [TowerProtocol.get_header_pv, hv, bind_ok,
              Proofs.Transport.TowerChecks.to_str_eq,
            hf, Bool.false_eq_true, ite_false, core.result.Result.map_err,
            validate_header_matches_init_body.closure.Insts.CoreOpsFunctionFnOnceTupleToStrErrorResponseBoxBodyBytesNever.call_once,
            TowerProtocol.option_clone_eq,
                TowerProtocol.invalid_request_eq _ _ _ _ (TowerProtocol.into_borrowed _),
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from, protocolCheckResult,
            ProtocolRefusal.response, ProtocolRefusal.jsonRpcError, bind_tc_ok]
        rw [hx, ok.injEq] at h
        simp [protocolCheckResult] at h
    · intro h
      unfold validate_header_matches_init_body
      rw [TowerProtocol.get_header_pv, bind_ok]
      cases hv : firstHeaderValue headers Defs.HttpHeader.protocolVersionKey with
      | none => rfl
      | some v =>
        obtain ⟨ht, he⟩ := h v hv
        simp only [Proofs.Transport.TowerChecks.to_str_eq, ht, ite_true, bind_ok,
          core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
          Str.Insts.CoreCmpPartialEqStr.eq, he, decide_true]

/-- **PHC2: PH03 does nothing with the flag off** (lines 733–735; the default configuration, HV06):
`Ok(())` for every header map and message. Linkage `patch-27`, as PH03. -/
theorem validate_required_protocol_header_spec_of_not_required
    (config : StreamableHttpServerConfig)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (h_flag : config.stateless_protocol_metadata_required = false) :
    validate_required_protocol_header config headers message ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ := by
  simp only [validate_required_protocol_header, h_flag, Bool.false_eq_true, ite_false, WP.spec_ok]

/-- **PHC3: PH04 does nothing with the flag off** (lines 765–767): `Ok(())` for every message; no
premise, as no `_meta` is read. Linkage `patch-27`, as PH04. -/
theorem validate_required_protocol_meta_spec_of_not_required (config : StreamableHttpServerConfig)
    (message : ClientMessage) (h_flag : config.stateless_protocol_metadata_required = false) :
    validate_required_protocol_meta config message ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ := by
  simp only [validate_required_protocol_meta, h_flag, Bool.false_eq_true, ite_false, WP.spec_ok]

/-- **PHC4: PH11 checks nothing below the gate** (lines 995–1001; O10, with O9 and O1): unless the
first `MCP-Protocol-Version` value is header text from 2026-07-28 on as text, `Ok(())` for every
message and every closure, which is not called (no premise about it). (O9: only the first value
is read.) Follows from PH11 (its premise is vacuous here); kept as the direct statement of O10.
Linkage `patch-27`, as PH11. -/
theorem validate_standard_headers_spec_of_not_required {T0 : Type}
    (coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst :
      core.ops.function.Fn T0 Str (Option (alloc.rcs.arc.Arc JsonObject)))
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (tool_schema : T0) (h_gate : standardHeadersRequired headers = false) :
    validate_standard_headers coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst
      headers message tool_schema ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ := by
  rw [TowerProtocol.validate_standard_headers_gate, h_gate]
  exact (WP.spec_ok _).2 rfl

/-- **PHC5: every admitted handshake request is legacy** (from PH08; lines 554–560; O13): for a
handshake request, an `Ok` answer is `Ok(true)`, whatever its body, `_meta` or header version.
Premises (F), (K) and (H) as PH08; (V) is not needed, as PH02 passes the handshake request at its
first check (lines 675–680) and the lifecycle is not reached. Linkage `patch-27`, as PH08. -/
theorem is_legacy_request_spec_of_handshake (jrr : model.JsonRpcRequest model.ClientRequest)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (h_handshake_request : isHandshakeRequest jrr.request = true)
    (h_fit : ∀ body,
      protocolVersionRejection headers (hasMetaVersion (.Request jrr)) = some body →
        body.length ≤ ExtModel.maxStringBytes)
    (h_keys : MetaKeysFit (.Request jrr)) (h_handshake : HandshakeVersionFits (.Request jrr)) :
    is_legacy_request (some (.Request jrr)) headers ⦃
      (result : core.result.Result Bool ErrorResponse) => ∀ b, result = .Ok b → b = true ⦄ := by
  have hhv : (handshakeVersion? (.Request jrr)).isSome = true := by
    unfold isHandshakeRequest at h_handshake_request
    unfold handshakeVersion?
    split at h_handshake_request <;> simp_all
  rw [TowerProtocol.is_legacy_request_eq _ _ h_fit (fun m h => by cases h; exact h_keys)
    (fun m h hn => by cases h; rw [hn] at hhv; cases hhv) (fun m h => by cases h; exact
        h_handshake),
    WP.spec_ok]
  intro b hb
  unfold legacyRequestAnswer at hb
  revert hb
  simp only [Option.any_some]
  split
  · intro hb; cases hb
  · split
    · intro hb; cases hb
    · split
      · intro hb; cases hb
      · intro hb; cases hb; simp [hhv]

/-- **PHC6: the equation of `validate_standard_headers`** (PH11, lines 990–1059; patched 1438–1464
with `prim::body_headers_check`, hunk T): below the gate or off the tail, `ok` of the answer for no
schema; above the gate on the tail, `ok` of the answer for no schema without a tool name, else the
closure's call on that name followed by the answer for the schema it returns. No premise: it covers
every outcome of the closure (`ok`, `fail`, a call that does not return). Exceptions as PH11.
Linkage `patch-27`, as PH11. -/
theorem validate_standard_headers_eq {T0 : Type}
    (inst : core.ops.function.Fn T0 Str (Option (alloc.rcs.arc.Arc JsonObject)))
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (tool_schema : T0) :
    validate_standard_headers inst headers message tool_schema =
      if standardHeadersRequired headers && reachesStandardHeadersTail message then
        match ExtModel.toolsCallName message with
        | none => ok (standardHeadersAnswer headers message none)
        | some toolName => do
          let schema ← inst.FnMutInst.FnOnceInst.call_once tool_schema toolName
          ok (standardHeadersAnswer headers message (schema.map (·.data)))
      else ok (standardHeadersAnswer headers message none) := by
  exact TowerProtocol.validate_standard_headers_eq_ite inst headers message tool_schema

end rmcp.transport.streamable_http_server.tower
