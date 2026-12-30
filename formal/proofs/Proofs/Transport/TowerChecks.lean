/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.CodecState
public import Defs.Skill
public import Defs.TransportServer
public import Proofs.Defs.TowerChecks
public import Proofs.External.Http
public import Proofs.External.Resource
public import Proofs.External.String
public import Proofs.External.WP
public import Proofs.Model.Subscriptions
public import Proofs.Transport.TransportClient

@[expose] public section

/-!
# Spec theorems for the HTTP `Host` and `Origin` checks of `tower.rs` (HV01–HV11, C1–C6)

The 25 statements about the eleven targets and their companions C1–C6, drafted by AI (Claude Code
`mcp-spec`, `claude-opus-5-5`) on 2026-12-17 and signed off by the spec owner (Hoang Le Truong) on
2026-12-18 with their theorem docstrings (decision HVD8; the draft
`formal/specs/Drafts/HttpChecks.lean` at `406918c`, sha256
`3002b55952e496f7aeb9c86fdf1c31605d661cfdda3c83f9e3fb99b4d2f14c1f`, removed at incorporation), from
which the statements and their docstrings are copied byte for byte (checked mechanically). The
prover of a statement was not its drafter. The 12 top-level statements (HV06–HV11) are restated in
`formal/specs/Specs/Transport/StreamableHttpServer/Tower.lean`, the 13 internal ones (HV01–HV05,
C1–C6) in `formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`. The two laws
AL1 and AL2, signed off with them, are in `formal/proofs/Proofs/External/Http.lean`.

| ID | Function | Statement | Guarantee | Premises |
|---|---|---|---|---|
| HV06 | `Default::default` | `StreamableHttpServerConfig.Insts.CoreDefaultDefault.default_spec` | every field of the default configuration | none |
| HV07 | `with_allowed_hosts` | `StreamableHttpServerConfig.with_allowed_hosts_spec` | `allowed_hosts` is the list of the converted entries, in order; nothing else changes | caller code, list size; exceptions (I), (P) |
| HV07 | `…` (`_fail_into_iter`, `_fail_into`, `_fail_size`) | three companions | a failing `into_iter`, the first failing `into`, and the Lean-only list bound | the failing case |
| HV08 | `disable_allowed_hosts` | `StreamableHttpServerConfig.disable_allowed_hosts_spec` | `allowed_hosts` is empty; nothing else changes | none |
| HV09 | `with_allowed_origins` | `StreamableHttpServerConfig.with_allowed_origins_spec` | as HV07 for `allowed_origins`; the enforcement flag is kept | as HV07 |
| HV09 | `…` (`_fail_into_iter`, `_fail_into`, `_fail_size`) | three companions | as for HV07 | the failing case |
| HV10 | `enforce_origin_validation` | `StreamableHttpServerConfig.enforce_origin_validation_spec` | the enforcement flag is set; nothing else changes | none |
| HV11 | `disable_allowed_origins` | `StreamableHttpServerConfig.disable_allowed_origins_spec` | `allowed_origins` is empty and the flag cleared; nothing else changes | none |
| HV02 | `forbidden_response` | `forbidden_response_spec` | the response `forbidden` of the converted message | caller code; exception (I) |
| HV02 | `…` (`_fail`) | `forbidden_response_fail` | a failing conversion fails the call | the failing case |
| HV01 | `bad_request_response` | `bad_request_response_spec` | the response `badRequest` of the message | (U) |
| HV01 | `…` (`_fail`) | `bad_request_response_fail` | off UTF-8: `undef` (Lean only) | not (U) |
| HV03 | `parse_host_header` | `parse_host_header_spec` | `requestHost`: the normalized host, or the 400 of the first failing check | none |
| HV05 | `validate_dns_rebinding_headers` | `validate_dns_rebinding_headers_spec` | `requestRejection`: `Ok` or the response of the first failing check | fits (hosts, origins) |
| HV04 | `validate_origin_header` | `validate_origin_header_spec` | `originRejection`: `Ok` or the 403 of the first failing check | fits (origins) |
| C1 | HV05 | `validate_dns_rebinding_headers_eq_ok_iff` | when a request passes | as HV05 |
| C2 | HV04 | `validate_origin_header_spec_of_enforced_nil` | an enforced empty list refuses every present `Origin` | the case |
| C3 | HV04 | `validate_origin_header_spec_of_firstHeaderValue_eq_none` | an absent `Origin` passes | the case |
| C4 | HV06, HV05 | `validate_dns_rebinding_headers_spec_of_default` | what the default configuration lets pass | none |
| C5 | HV11, HV04 | `validate_origin_header_spec_of_disable_allowed_origins` | after `disable_allowed_origins` no request is refused for its `Origin` | none |
| C6 | HV06, HV08, HV05 | `validate_dns_rebinding_headers_spec_of_default_disable_allowed_hosts` | the default configuration after `disable_allowed_hosts` lets every request with a usable host pass | none |
| AL1 | model of `Authority::try_from` | `authorityTryFrom_utf8` | on a Rust `&str` the parse is the check of the bytes and the end-of-text test | size bound |
| AL2 | models of `Authority::try_from`, `host` | `afterLast_ne_nil_and_mem_of_authorityTryFrom_eq_ok` | in an accepted text `fn host` finds its host | accepted text |

**Targets** (human decision HVD1; translation patch 27, signed off, HVD6) of
`crates/rmcp/src/transport/streamable_http_server/tower.rs`. Linkage: `patch-27` for all eleven:
the statements are about the copy with translation patch 27, not about the unmodified source.

**Line citations.** A bare line number is a line of `tower.rs` at upstream `7caec76`. "Patched"
lines are those of the copy with patches 01–27, which are the `Source:` lines of `Rmcp/Funs.lean`.
Per target: HV06 impl 336–352, `fn` 337–351, patched `fn` 697–711; HV07 355–361, patched 717–727;
HV08 363–366, patched 729–732; HV09 367–373, patched 734–744; HV10 375–378, patched 746–749; HV11
380–384, patched 751–755; HV02 1061–1066, patched 1466–1472; HV01 1303–1311, patched 1717–1726; HV03
1313–1338, patched 1728–1748; HV05 1340–1355, patched 1750–1763; HV04 1357–1388, patched 1765–1789.

**Translated configuration** (the statements hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), with `overflow-checks=true` and `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`);
the copy with translation patches 01–27.

**What the results are relative to** (each limit is stated in the docstring named): the exact
`Authority` model (`Proofs.Defs.TowerChecks`; HV03), the opaque authority of the request URI (HV03),
the opaque `Uri` parser (HV04), the opaque response body (HV01, HV02) and the opaque new token
(HV06).

**Premises**, each a bound that every Rust value meets or a fact about caller code, with a witness.
HV03, HV06, HV08, HV10, HV11, C4, C5 and C6 have none.
* **fits** (HV04, HV05, C1): every allowlist entry has at most `usize::MAX` bytes
  (`Defs.Skill.UsizeFits`), as in TR23 and TR26. Witness: the default configuration.
* **(U)** (HV01): the message is UTF-8. Witness: each of the three messages of HV03.
* **caller code** (HV02 `h_into`; HV07, HV09 `h_into_iter`, `h_yields`, `h_into`). It cannot be
  dropped: the result is named through it. Witness: a `Vec<String>` or an array of `&str`.
* **list size** (HV07, HV09 `h_len`): at most `usize::MAX` entries. Witness: as before.
* **the case** (C2 `h_flag`, `h_nil`, `h_origin`; C3 `h_origin`). Witness: the flag set, an empty
  list and `Origin: null`; a request with only a `Host`.

**Exceptions, not premises** (`docs/TRUSTED_BASE.md` and the keys of `formal/specs/README.md`), each
stated in the docstrings named: the `tracing` events and `MaxSizeReached` (HV03–HV05; HV01);
**(I)** HV02, HV07, HV09 and **(P)** HV07, HV09, accepted by the spec owner with the statements.
Also not covered: allocation failure and capacity overflow (memory convention) and the drop of a
replaced list.

**Behaviours recorded** (observations O1–O13 of the translation stage,
`formal/trusted/evidence/README.md`, "Observations for the owner (patch 27)"); the statements
describe them as they are, and their docstrings say which applies where: O1 only the first `Host`
and the first `Origin` value is read; O2 a `Host` value decides alone, whatever the URI names, also
when it is malformed; O3 an empty `Host` list lets every well-formed host pass; O4 the default
configuration checks no `Origin`, and an absent `Origin` always passes; O5 `null` is compared with
the entry `null` only; O6 the rules for ports; O7, O8 names and addresses compared as text; O9 user
information in a `Host` value is dropped; O10 the two forms of refusal; O11 an `Origin` naming the
request's own host is not excused; O12 the "encoding" refusals cover valid UTF-8 outside ASCII; O13
the setters accept every text. The allowlist entries are read as TR22 and TR25 state (bug H82
included, which is about these entries only).

**Proofs.** By unfolding the translated bodies over the external models. HV01–HV05 each have an
equation in `Proofs.Transport.TowerChecks` (`forbidden_response_eq`, `bad_request_response_eq`,
`parse_host_header_eq`, `validate_origin_header_eq`, `validate_dns_rebinding_headers_eq`), from
which their spec theorems follow, and C1, C2, C4 and C6; C3 and C5 follow from
`validate_origin_header_eq_of_firstHeaderValue_eq_none` and
`validate_origin_header_eq_of_originIsChecked_eq_false`, the `_fail` companions by unfolding, those
of HV07 and HV09 past `into_iter` with the loop lemma `resource_subscriptions_loop_eq_fail`. HV03
uses TR21, HV04 uses TR24 and TR26, HV05 uses TR23, HV03 and HV04. The loops of HV07 and HV09 are
definitionally the loop of Z09, so the loop lemmas of `Proofs.Model.Subscriptions` apply. A checked
`Origin` is handled once, on the branch of a set flag
(`validate_origin_header_eq_of_originIsChecked`). C4 evaluates the `Authority` model on the three
default entries through AL1 (`hostIsAllowed_default`).

A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and that
its result satisfies `P`. The statements are in Rust source order, the companions C1–C6 last.
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.CodecState (IterYields)
open Defs.HttpHeader (isValidHeaderByte)
open Defs.Skill (UsizeFits)
open Defs.Tower
open Defs.TransportServer (seconds)
open Proofs.External.Utf8 (toStr_val strOfBytes?_utf8 strOfBytes?_eq_none_iff utf8Bytes_eq_utf8)
open Proofs.External.WP (exists_ok_of_spec vec_new_val)
open rmcp.transport.streamable_http_server.tower

namespace Proofs.Transport.TowerChecks

/-! ### The default configuration and the setters (HV06, HV07, HV09) -/

/-- `DEFAULT_MAX_REQUEST_BODY_BYTES` (line 54), `4 * 1024 * 1024`, is 4194304. -/
theorem default_max_request_body_bytes_eq :
    DEFAULT_MAX_REQUEST_BODY_BYTES = ok 4194304#usize := by
  unfold DEFAULT_MAX_REQUEST_BODY_BYTES
  obtain ⟨i, hi, hv⟩ := exists_ok_of_spec
    (Usize.mul_spec (x := 4#usize) (y := 1024#usize) (by scalar_tac))
  obtain ⟨j, hj, hw⟩ := exists_ok_of_spec
    (Usize.mul_spec (x := i) (y := 1024#usize) (by scalar_tac))
  rw [hi, bind_ok, hj]
  congr 1
  scalar_tac

section

variable {T0 T1 I : Type} (iInto : core.convert.Into T0 String)
  (iIter : core.iter.traits.collect.IntoIterator T1 T0 I)

/-- The loop of `with_allowed_hosts` is that of `SubscriptionFilterBuilder::resource_subscriptions`
(Z09): both convert and push every item of the iterator. -/
theorem with_allowed_hosts_loop_eq (iter : I) (list : alloc.vec.Vec String) :
    StreamableHttpServerConfig.with_allowed_hosts_loop iInto iIter iter list =
      model.SubscriptionFilterBuilder.resource_subscriptions_loop iInto iIter iter list := by
  unfold StreamableHttpServerConfig.with_allowed_hosts_loop
    model.SubscriptionFilterBuilder.resource_subscriptions_loop
  rfl

/-- The loop of `with_allowed_origins` is that of Z09 too. -/
theorem with_allowed_origins_loop_eq (iter : I) (list : alloc.vec.Vec String) :
    StreamableHttpServerConfig.with_allowed_origins_loop iInto iIter iter list =
      model.SubscriptionFilterBuilder.resource_subscriptions_loop iInto iIter iter list := by
  unfold StreamableHttpServerConfig.with_allowed_origins_loop
    model.SubscriptionFilterBuilder.resource_subscriptions_loop
  rfl

end

/-! ### The two responses (HV01, HV02) -/

/-- `forbidden_response` of a message that converts to `text`. -/
theorem forbidden_response_eq {T0 : Type} (iInto : core.convert.Into T0 String) (message : T0)
    (text : String) (h_into : iInto.into message = ok text) :
    forbidden_response iInto message = ok (forbidden (utf8Bytes text)) := by
  simp only [forbidden_response, http.response.ResponseTuple.builder,
    http.status.StatusCode.FORBIDDEN, http.response.Builder.status,
    core.convert.TryInto.Blanket.try_into, core.convert.TryFromTUNever.Blanket.try_from,
    core.convert.IntoFrom.into, bind_ok, h_into,
    transport.streamable_http_server.tower.prim.text_body, http.response.Builder.body,
    core.result.Result.expect, forbidden, utf8Bytes_eq_utf8]
  rfl

/-- `forbidden_response` of a string literal, as HV04 and HV05 call it. -/
theorem forbidden_response_toStr (s : String) (h : s.toByteArray.size ≤ U32.max) :
    forbidden_response (core.convert.IntoFrom alloc.string.String.Insts.CoreConvertFromShared0Str)
      (toStr s h) = ok (forbidden (utf8Bytes s)) :=
  forbidden_response_eq _ _ s (Proofs.External.Resource.into_toStr s h)

/-- The value of the `content-type` header is valid header text. -/
theorem all_isValidHeaderAscii_contentType :
    (toStr "text/plain; charset=utf-8").val.all ExtModel.isValidHeaderAscii = true := by
  rw [toStr_val]
  decide +kernel

/-- `bad_request_response` of the bytes of a string. -/
theorem bad_request_response_eq (message : Str) (s : String) (h : message.val = ExtModel.utf8 s) :
    bad_request_response message = ok (badRequest message.val) := by
  simp only [bad_request_response, Str.Insts.AllocBorrowToOwnedString.to_owned, h, strOfBytes?_utf8,
    http.response.ResponseTuple.builder, http.status.StatusCode.BAD_REQUEST,
    http.response.Builder.status, core.convert.TryInto.Blanket.try_into,
    core.convert.TryFromTUNever.Blanket.try_from, core.convert.IntoFrom.into, bind_ok,
    http.header.name.CONTENT_TYPE, http.response.Builder.header,
    http.header.value.HeaderValue.Insts.CoreConvertTryFromShared0StrInvalidHeaderValue.try_from,
    http.header.value.HeaderValue.from_str, all_isValidHeaderAscii_contentType, ite_true,
    transport.streamable_http_server.tower.prim.text_body, http.response.Builder.body,
    core.result.Result.expect, badRequest, badRequestHead]
  rfl

/-- `bad_request_response` of a string literal, as HV03 calls it. -/
theorem bad_request_response_toStr (s : String) (h : s.toByteArray.size ≤ U32.max) :
    bad_request_response (toStr s h) = ok (badRequest (utf8Bytes s)) := by
  rw [bad_request_response_eq _ s (toStr_val s h), toStr_val, utf8Bytes_eq_utf8]

/-! ### The host of a request (HV03) -/

/-- `prim::get_header` with the name `host` is the first `Host` value. -/
theorem get_header_host (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    transport.streamable_http_server.tower.prim.get_header headers (toStr "host") =
      ok (firstHeaderValue headers (utf8Bytes "host")) := by
  have h : ExtModel.headerNameOf? (toStr "host").val = some (utf8Bytes "host") := by
    rw [toStr_val]
    decide +kernel
  simp only [transport.streamable_http_server.tower.prim.get_header, h, firstHeaderValue]

/-- `prim::get_header` with the name `origin` is the first `Origin` value. -/
theorem get_header_origin (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    transport.streamable_http_server.tower.prim.get_header headers (toStr "origin") =
      ok (firstHeaderValue headers (utf8Bytes "origin")) := by
  have h : ExtModel.headerNameOf? (toStr "origin").val = some (utf8Bytes "origin") := by
    rw [toStr_val]
    decide +kernel
  simp only [transport.streamable_http_server.tower.prim.get_header, h, firstHeaderValue]

/-- `HeaderValue::to_str` returns the value when it is header text, an error otherwise. -/
theorem to_str_eq (v : http.header.value.HeaderValue) :
    http.header.value.HeaderValue.to_str v =
      ok (if isHeaderText v then .Ok v.inner.data else .Err {}) := by
  have h : ExtModel.isValidHeaderAscii = isValidHeaderByte := rfl
  simp only [http.header.value.HeaderValue.to_str, ExtModel.headerValueText?, h, isHeaderText]
  by_cases hv : v.inner.data.val.all isValidHeaderByte = true
  · simp only [hv, ite_true]
  · simp only [hv, ite_false, Bool.false_eq_true]

/-- `normalize_authority` of the host and the port of an authority (lines 1329, 1337). -/
theorem normalize_authority_authorityHost (a : http.uri.authority.Authority) :
    normalize_authority (ExtModel.authorityHost a).toStr (ExtModel.authorityPortU16 a) =
      ok (authorityHostPort a) := by
  have hv : (ExtModel.authorityHost a).toStr.val = ExtModel.utf8 (ExtModel.authorityHost a).val :=
    Slice.from_val _ _
  obtain ⟨r, hr, hrv⟩ := exists_ok_of_spec
    (normalize_authority_spec _ (ExtModel.authorityPortU16 a) ⟨_, hv⟩)
  rw [hr, hrv _ hv]
  rfl

/-- `parse_host_header` as an equation: the host of `requestHost`, or the response of the
refusal. -/
theorem parse_host_header_eq (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    parse_host_header uri headers = ok
      (match requestHost uri headers with
        | .ok host => .Ok host
        | .error r => .Err r.response) := by
  unfold parse_host_header requestHost
  rw [get_header_host, bind_ok]
  cases firstHeaderValue headers (utf8Bytes "host") with
  | none =>
    simp only [http.uri.Uri.authority, bind_ok]
    cases ExtModel.uriAuthority uri with
    | none =>
      simp only [core.option.Option.ok_or_else,
        parse_host_header.closure_4.Insts.CoreOpsFunctionFnOnceTupleResponseBoxBodyBytesNever.call_once,
        transport.streamable_http_server.tower.prim.warn_missing_host, bind_ok, bind_tc_ok,
        bad_request_response_toStr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from, Rejection.response]
    | some a =>
      simp only [core.option.Option.ok_or_else, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        http.uri.authority.Authority.host, http.uri.authority.Authority.port_u16,
        normalize_authority_authorityHost]
  | some v =>
    simp only [to_str_eq, bind_ok]
    cases isHeaderText v with
    | true =>
      simp only [ite_true, bind_ok, core.result.Result.inspect_err, core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch,
        http.uri.authority.Authority.Insts.CoreConvertTryFromShared0StrInvalidUri.try_from]
      cases ExtModel.authorityTryFrom v.inner.data.val with
      | Ok a =>
        simp only [bind_ok, http.uri.authority.Authority.host,
          http.uri.authority.Authority.port_u16, normalize_authority_authorityHost]
      | Err e =>
        simp only [bind_ok, bind_tc_ok,
          parse_host_header.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3InvalidUriTuple.call_once,
          transport.streamable_http_server.tower.prim.warn_malformed_host,
          parse_host_header.closure_3.Insts.CoreOpsFunctionFnOnceTupleInvalidUriResponseBoxBodyBytesNever.call_once,
          bad_request_response_toStr,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from, Rejection.response]
    | false =>
      simp only [Bool.false_eq_true, ite_false, bind_ok, bind_tc_ok, core.result.Result.inspect_err,
        parse_host_header.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ToStrErrorTuple.call_once,
        transport.streamable_http_server.tower.prim.warn_non_utf8_host, core.result.Result.map_err,
        parse_host_header.closure_1.Insts.CoreOpsFunctionFnOnceTupleToStrErrorResponseBoxBodyBytesNever.call_once,
        bad_request_response_toStr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from, Rejection.response]

/-! ### The `Origin` check (HV04) -/

/-- `Vec::is_empty` is the emptiness of the vector's list. -/
theorem is_empty_eq (v : alloc.vec.Vec String) : alloc.vec.Vec.is_empty v = ok v.val.isEmpty := by
  rw [alloc.vec.Vec.is_empty]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.isEmpty_iff]
  exact List.length_eq_zero_iff

/-- A request whose `Origin` is not checked passes; no size premise. -/
theorem validate_origin_header_eq_of_originIsChecked_eq_false
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) (h : originIsChecked config = false) :
    validate_origin_header headers config = ok (.Ok ()) := by
  simp only [originIsChecked, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  simp only [validate_origin_header, h.1, Bool.false_eq_true, ite_false, is_empty_eq, bind_ok, h.2,
    ite_true]

/-- Once the `Origin` is checked, the answer is that of the branch of a set flag. -/
theorem validate_origin_header_eq_of_originIsChecked
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) (h : originIsChecked config = true) :
    validate_origin_header headers config =
      validate_origin_header headers { config with validate_empty_origin_allowlist := true } := by
  simp only [originIsChecked, Bool.or_eq_true, Bool.not_eq_true'] at h
  unfold validate_origin_header
  cases hf : config.validate_empty_origin_allowlist with
  | true => rfl
  | false =>
    rw [hf] at h
    simp only [Bool.false_eq_true, ite_false, is_empty_eq, bind_ok,
      h.resolve_left Bool.false_ne_true, ite_true]

/-- A request without an `Origin` passes; no size premise. -/
theorem validate_origin_header_eq_of_firstHeaderValue_eq_none
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h : firstHeaderValue headers (utf8Bytes "origin") = none) :
    validate_origin_header headers config = ok (.Ok ()) := by
  cases hf : originIsChecked config with
  | false => exact validate_origin_header_eq_of_originIsChecked_eq_false headers config hf
  | true =>
    rw [validate_origin_header_eq_of_originIsChecked headers config hf]
    simp only [validate_origin_header, ite_true, get_header_origin, h, bind_ok]

/-- `validate_origin_header` as an equation: the answer of `originRejection`. -/
theorem validate_origin_header_eq
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_origins : ∀ e ∈ config.allowed_origins.val, UsizeFits e) :
    validate_origin_header headers config = ok (checkResult (originRejection headers config)) := by
  unfold originRejection
  cases hf : originIsChecked config with
  | false => exact validate_origin_header_eq_of_originIsChecked_eq_false headers config hf
  | true =>
    cases hv : firstHeaderValue headers (utf8Bytes "origin") with
    | none =>
      rw [validate_origin_header_eq_of_firstHeaderValue_eq_none headers config hv]
      simp only [ite_true, checkedOriginRejection, hv, checkResult]
    | some v =>
      have hd : (alloc.vec.Vec.deref config.allowed_origins).val = config.allowed_origins.val :=
        Slice.from_val _ _
      obtain ⟨o, ho, rfl⟩ := exists_ok_of_spec (parse_origin_value_spec v.inner.data)
      have hall : ∀ origin,
          origin_is_allowed origin (alloc.vec.Vec.deref config.allowed_origins) =
            ok (originIsAllowed origin config.allowed_origins.val) := fun origin => by
        obtain ⟨b, hb, hbv⟩ := exists_ok_of_spec
          (origin_is_allowed_spec origin (alloc.vec.Vec.deref config.allowed_origins)
            (by rw [hd]; exact h_origins))
        rw [hb, hbv, hd]
      rw [validate_origin_header_eq_of_originIsChecked headers config hf]
      simp only [validate_origin_header, ite_true, get_header_origin, hv, bind_ok, to_str_eq,
        checkedOriginRejection]
      cases isHeaderText v with
      | true =>
        simp only [ite_true, core.result.Result.inspect_err, core.result.Result.map_err, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, ho]
        cases originValue? v.inner.data.val with
        | none =>
          simp only [core.option.Option.ok_or_else,
            validate_origin_header.closure_2.Insts.CoreOpsFunctionFnOnceTupleResponseBoxBodyBytesNever.call_once,
            transport.streamable_http_server.tower.prim.warn_malformed_origin, bind_ok, bind_tc_ok,
            forbidden_response_toStr,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from, checkResult,
            Rejection.response]
        | some origin =>
          simp only [core.option.Option.ok_or_else, bind_ok, hall]
          cases originIsAllowed origin config.allowed_origins.val with
          | true => simp only [ite_true, checkResult]
          | false =>
            simp only [Bool.false_eq_true, ite_false,
              transport.streamable_http_server.tower.prim.warn_disallowed_origin, bind_ok,
              forbidden_response_toStr, core.convert.IntoFrom.into,
              ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from, checkResult,
              Rejection.response]
      | false =>
        simp only [Bool.false_eq_true, ite_false, core.result.Result.inspect_err,
          validate_origin_header.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ToStrErrorTuple.call_once,
          transport.streamable_http_server.tower.prim.warn_non_utf8_origin,
          core.result.Result.map_err, bind_ok, bind_tc_ok,
          validate_origin_header.closure_1.Insts.CoreOpsFunctionFnOnceTupleToStrErrorResponseBoxBodyBytesNever.call_once,
          forbidden_response_toStr, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from, checkResult,
          Rejection.response]

/-! ### Both checks (HV05) -/

/-- `validate_dns_rebinding_headers` as an equation: the answer of `requestRejection`. -/
theorem validate_dns_rebinding_headers_eq (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_hosts : ∀ e ∈ config.allowed_hosts.val, UsizeFits e)
    (h_origins : ∀ e ∈ config.allowed_origins.val, UsizeFits e) :
    validate_dns_rebinding_headers uri headers config =
      ok (checkResult (requestRejection uri headers config)) := by
  have hd : (alloc.vec.Vec.deref config.allowed_hosts).val = config.allowed_hosts.val :=
    Slice.from_val _ _
  unfold validate_dns_rebinding_headers requestRejection
  rw [parse_host_header_eq, bind_ok]
  cases requestHost uri headers with
  | error r =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, checkResult]
  | ok host =>
    obtain ⟨b, hb, hbv⟩ := exists_ok_of_spec
      (host_is_allowed_spec host (alloc.vec.Vec.deref config.allowed_hosts)
        (by rw [hd]; exact h_hosts))
    rw [hd] at hbv
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hb, ← hbv]
    cases b with
    | true =>
      simp only [ite_true, validate_origin_header_eq headers config h_origins, bind_ok]
      cases originRejection headers config with
      | none => simp only [checkResult, bind_ok]
      | some r =>
        simp only [checkResult, bind_ok, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    | false =>
      simp only [Bool.false_eq_true, ite_false,
        transport.streamable_http_server.tower.prim.warn_disallowed_host, bind_ok,
        forbidden_response_toStr, core.convert.IntoFrom.into,
        ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from, checkResult,
        Rejection.response]

/-! ### The default `Host` allowlist (C4) -/

/-- A text that the `Authority` model accepts whole, with itself as its host and no `:`, is read as
a host without port. The hypotheses are closed computations for a concrete text; `authorityTryFrom`
itself does not evaluate in the kernel, hence AL1. -/
theorem allowedAuthority_eq_of_authorityCheck_eq_ok {e : String} (h_fits : UsizeFits e)
    (h_trim : Defs.AuthMetadata.trimUnicodeWhitespace e = e) (h_ne : e ≠ "")
    (h_check : (ExtModel.authorityCheck (ExtModel.utf8 e)).toOption =
      some (ExtModel.utf8 e).length)
    (h_host : normalizeHost (String.ofList (ExtModel.authorityHostChars e.toList)) = e)
    (h_colon : ':' ∉ e.toList) : allowedAuthority e = some { host := e, port := none } := by
  have hc : ExtModel.authorityCheck (ExtModel.utf8 e) = .ok (ExtModel.utf8 e).length := by
    cases h : ExtModel.authorityCheck (ExtModel.utf8 e) with
    | error k => rw [h] at h_check; cases h_check
    | ok n => rw [h] at h_check; rw [Option.some.inj h_check]
  have hp := Proofs.External.Http.authorityTryFrom_utf8 e h_fits
  simp only [hc, ne_eq, not_true_eq_false, ite_false] at hp
  simp only [allowedAuthority, h_trim, h_ne, ite_false, utf8Bytes_eq_utf8, hp,
    ExtModel.authorityHost, h_host, ExtModel.authorityPortU16, h_colon]

/-- A text of fewer than `2^32` bytes fits a slice. -/
theorem usizeFits_of_le {s : String} (h : s.utf8ByteSize ≤ 4294967295) : UsizeFits s :=
  h.trans (by scalar_tac)

/-- `normalizeHost` from the chars of the trimmed text. In a module the kernel does not unfold
`String.map`, so `normalizeHost` of a literal is not evaluated directly. -/
theorem normalizeHost_eq_of_map_toLower_eq {s t : String}
    (h : (trimChar ']' (trimChar '[' s)).toList.map Char.toLower = t.toList) :
    normalizeHost s = t :=
  String.toList_injective (String.toList_map.trans h)

/-- The entry `localhost` is the host `localhost` without port. -/
theorem allowedAuthority_localhost :
    allowedAuthority "localhost" = some { host := "localhost", port := none } :=
  allowedAuthority_eq_of_authorityCheck_eq_ok (usizeFits_of_le (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (normalizeHost_eq_of_map_toLower_eq (by decide +kernel)) (by decide +kernel)

/-- The entry `127.0.0.1` is the host `127.0.0.1` without port. -/
theorem allowedAuthority_ipv4Loopback :
    allowedAuthority "127.0.0.1" = some { host := "127.0.0.1", port := none } :=
  allowedAuthority_eq_of_authorityCheck_eq_ok (usizeFits_of_le (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (normalizeHost_eq_of_map_toLower_eq (by decide +kernel)) (by decide +kernel)

/-- The entry `::1` is no authority (more than one colon outside brackets), so it is read whole as a
host without port (line 1097, TR22). -/
theorem allowedAuthority_ipv6Loopback :
    allowedAuthority "::1" = some { host := "::1", port := none } := by
  have h_check : (ExtModel.authorityCheck (ExtModel.utf8 "::1")).toOption = none := by
    decide +kernel
  have h_trim : Defs.AuthMetadata.trimUnicodeWhitespace "::1" = "::1" := by decide +kernel
  have h_ne : "::1" ≠ "" := by decide +kernel
  have h_host : normalizeHost "::1" = "::1" :=
    normalizeHost_eq_of_map_toLower_eq (by decide +kernel)
  have hp := Proofs.External.Http.authorityTryFrom_utf8 "::1" (usizeFits_of_le (by decide +kernel))
  cases h : ExtModel.authorityCheck (ExtModel.utf8 "::1") with
  | ok n => rw [h] at h_check; cases h_check
  | error k =>
    simp only [h] at hp
    simp only [allowedAuthority, h_trim, h_ne, ite_false, utf8Bytes_eq_utf8, hp, h_host]

/-- The default `Host` allowlist (line 344) allows exactly its three hosts, on every port. -/
theorem hostIsAllowed_default (host : NormalizedAuthority) :
    hostIsAllowed host ["localhost", "127.0.0.1", "::1"] =
      decide (host.host ∈ ["localhost", "127.0.0.1", "::1"]) := by
  simp only [hostIsAllowed, List.isEmpty_cons, Bool.false_or, List.any_cons, List.any_nil,
    allowedAuthority_localhost, allowedAuthority_ipv4Loopback, allowedAuthority_ipv6Loopback,
    authorityAdmits, beq_eq_decide, Bool.and_true, Bool.or_false, List.mem_cons, List.not_mem_nil,
    or_false, Bool.decide_or, eq_comm (a := host.host)]

end Proofs.Transport.TowerChecks

namespace rmcp.transport.streamable_http_server.tower

open Proofs.Transport.TowerChecks

/-! ## HV06: `Default for StreamableHttpServerConfig` (lines 336–352; patched `fn` 697–711) -/

/-- **Spec theorem for `<StreamableHttpServerConfig as Default>::default`** (HV06)

Every field of the default configuration (lines 338–350): SSE keep-alive 15 s, SSE retry 3 s, the
legacy session mode on, JSON responses off, a new cancellation token, the `Host` allowlist
`localhost`, `127.0.0.1`, `::1`, an empty `Origin` allowlist with the enforcement flag cleared, no
session store, a request body limit of 4 MiB (`DEFAULT_MAX_REQUEST_BODY_BYTES`, line 54), no
required protocol metadata. No premise.

Recorded: O4: with an empty `Origin` list and the flag cleared no `Origin` is checked (lines
1361–1363, HV04). This departs from the MCP specification, which requires servers to validate the
`Origin` header (`formal/trusted/evidence/README.md`, O4); `with_allowed_origins` with a non-empty
list (HV09) or `enforce_origin_validation` (HV10) switches the check on. O6: the three hosts have no
port, so they pass on every port.

The token is the opaque `ExtModel.newCancellationToken`, named only as the value returned: nothing
is said about it, nor about the tokens or the configurations of two calls (HVD5). Linkage `patch-27`
(hunk D). Placement: top-level. -/
@[step]
theorem StreamableHttpServerConfig.Insts.CoreDefaultDefault.default_spec :
    StreamableHttpServerConfig.Insts.CoreDefaultDefault.default ⦃
      (result : StreamableHttpServerConfig) =>
      ∃ hosts : alloc.vec.Vec String,
        hosts.val = ["localhost", "127.0.0.1", "::1"] ∧
        result =
          { sse_keep_alive := some (seconds 15#u64), sse_retry := some (seconds 3#u64),
            legacy_session_mode := true, json_response := false,
            cancellation_token := ExtModel.newCancellationToken,
            allowed_hosts := hosts, allowed_origins := alloc.vec.Vec.new String,
            validate_empty_origin_allowlist := false, session_store := none,
            max_request_body_bytes := 4194304#usize,
            stateless_protocol_metadata_required := false } ⦄ := by
  simp only [StreamableHttpServerConfig.Insts.CoreDefaultDefault.default,
    core.time.Duration.from_secs, tokio_util.sync.cancellation_token.CancellationToken.new,
    Proofs.External.Resource.into_toStr, default_max_request_body_bytes_eq, bind_ok, lift,
    WP.spec_ok]
  exact ⟨_, Slice.from_val _ _, rfl⟩

/-! ## HV07: `StreamableHttpServerConfig::with_allowed_hosts` (lines 355–361; patched 717–727) -/

/-- **Spec theorem for `StreamableHttpServerConfig::with_allowed_hosts`** (HV07)

The configuration with `allowed_hosts` replaced by the entries of the argument, each converted by
the caller's `into()`, in iteration order, repetitions and blank entries kept (line 359; patched
721–725, hunk S1: `into_iter`, then `next`, `into` and `push` per entry until `None`). Every other
field is unchanged.

Recorded: O13: every text is accepted, without an error. O3: an empty argument gives the empty list,
with which every well-formed host passes (HV05), as with `disable_allowed_hosts` (HV08); a
non-empty list of blank entries lets none pass. What an entry admits: TR22, TR23 (O6; bug H82).

Premises: caller code (`h_into_iter`: `allowed_hosts.into_iter()` returns `it`; `h_yields`: `it`
yields `items`, then `None`, `Defs.CodecState.IterYields`; `h_into`: each item converts to the
string at the same position), and the list size (`h_len`, the bound of the Lean `Vec::push`; every
Rust `Vec` meets it). The `_fail` companions state a failing `into_iter`, the first failing `into`
and the list bound. **Not stated** (as for Z09): a `next` that fails or does not return, an iterator
that never ends, and an `into_iter` or `into` that does not return.

Exceptions, not premises: (I) a caller conversion or iterator with side effects outside its argument
or state, or whose result depends on anything else; (P) a caller `Drop` (of the iterator) that
panics.

**Rust-level condition** (that of Z09, human decisions ZD5 to ZD5c), not a premise: the theorem
holds for the patched code without it. It says when the statement also describes upstream, whose
`collect` (line 359), unlike the loop of hunk S1, calls the iterator's `size_hint` and may consume
it through `fold` or `try_fold`. The iterator is finite; its `size_hint` returns, without side
effect or panic, with a lower bound not above the number of items still to be yielded; and no impl,
written outside the standard library, of `TrustedLen`, `InPlaceIterable`, `TrustedRandomAccess`,
`TrustedRandomAccessNoCoerce` or `TrustedStep` applies to the iterator or anything it is built from.
Exception: for a finite length, announced by `size_hint`, whose `Vec<String>` would exceed
`isize::MAX` bytes both forms fail, at different points (not modelled). Reasons and library lines:
`Theorems.model.SubscriptionFilterBuilder.resource_subscriptions` (Z09, the same expression).

Linkage `patch-27` (hunks S1, D). Placement: top-level. -/
@[step]
theorem StreamableHttpServerConfig.with_allowed_hosts_spec {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_hosts : T1)
    (it : Clause1_IntoIter) (items : List T0) (strings : List String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_hosts = ok it)
    (h_yields : IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it items)
    (h_into :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) items strings)
    (h_len : strings.length ≤ Usize.max) :
    StreamableHttpServerConfig.with_allowed_hosts coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_hosts ⦃
      (result : StreamableHttpServerConfig) =>
      ∃ v : alloc.vec.Vec String,
        v.val = strings ∧ result = { self with allowed_hosts := v } ⦄ := by
  obtain ⟨v, hv, hvv⟩ := Proofs.Model.Subscriptions.resource_subscriptions_loop_eq_ok
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst items it strings
    (alloc.vec.Vec.new String) h_yields h_into
    (by rwa [vec_new_val, List.length_nil, Nat.zero_add])
  simp only [StreamableHttpServerConfig.with_allowed_hosts, h_into_iter, bind_ok,
    with_allowed_hosts_loop_eq, hv, WP.spec_ok]
  exact ⟨v, hvv, rfl⟩

/-- **HV07, failing `into_iter`**: a failure of the caller's `allowed_hosts.into_iter()`, which is
called first (line 359; patched 722), is the failure of the call. The Rust-level condition is not
needed: upstream too calls `into_iter` before anything else. Placement: top-level. -/
theorem StreamableHttpServerConfig.with_allowed_hosts_fail_into_iter
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_hosts : T1) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_hosts = fail e) :
    StreamableHttpServerConfig.with_allowed_hosts coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_hosts = fail e := by
  rw [StreamableHttpServerConfig.with_allowed_hosts, h_into_iter, bind_fail]

/-- **HV07, failing `into`**: if the iterator yields `pre`, then `x`, then `post`, the entries of
`pre`, at most `usize::MAX` of them (`h_len`), convert and the conversion of `x` fails with `e`, the
call fails with `e`: the entries are converted in order, each before the next is requested (patched
722–724). The iterator premise covers the whole list, also the entries after `x`, which Rust never
requests (as for Z09): if `next` fails or does not return there, this companion says nothing. The
exceptions and the Rust-level condition of HV07 apply. Placement: top-level. -/
theorem StreamableHttpServerConfig.with_allowed_hosts_fail_into
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_hosts : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_hosts = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length ≤ Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = fail e) :
    StreamableHttpServerConfig.with_allowed_hosts coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_hosts = fail e := by
  rw [StreamableHttpServerConfig.with_allowed_hosts, h_into_iter, bind_ok,
    with_allowed_hosts_loop_eq,
    Proofs.Model.Subscriptions.resource_subscriptions_loop_eq_fail _ _ x post e pre_strings.length
      h_len (.inl h_into_x) pre it pre_strings _ h_yields h_into_pre
      (Nat.zero_add _), bind_fail]

/-- **HV07, too many entries (Lean only)**: after exactly `Usize.max` converted entries, one more
that converts makes the push fail with `maximumSizeExceeded` (the bound of the Lean `Vec::push`;
patched 723). The iterator premise covers the whole list, also the entries after `x`. No Rust run
reaches this push: a `Vec<String>` has at most `isize::MAX` bytes, so the loop fails earlier
(capacity overflow or allocation failure, not modelled). Under the Rust-level condition of HV07
upstream's `collect` fails too; outside it `collect` may return. The exceptions of HV07 apply: under
(I), with an `into()` that ends the iteration, both forms may return. Placement: top-level. -/
theorem StreamableHttpServerConfig.with_allowed_hosts_fail_size
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_hosts : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (s : String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_hosts = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length = Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = ok s) :
    StreamableHttpServerConfig.with_allowed_hosts coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_hosts = fail .maximumSizeExceeded := by
  rw [StreamableHttpServerConfig.with_allowed_hosts, h_into_iter, bind_ok,
    with_allowed_hosts_loop_eq,
    Proofs.Model.Subscriptions.resource_subscriptions_loop_eq_fail _ _ x post
      .maximumSizeExceeded pre_strings.length h_len.le (.inr ⟨⟨s, h_into_x⟩, h_len, rfl⟩) pre it
      pre_strings _ h_yields h_into_pre (Nat.zero_add _), bind_fail]

/-! ## HV08: `StreamableHttpServerConfig::disable_allowed_hosts` (lines 363–366; patched 729–732) -/

/-- **Spec theorem for `StreamableHttpServerConfig::disable_allowed_hosts`** (HV08)

The configuration with an empty `allowed_hosts` (line 364) and every other field unchanged. Never
fails; no premise.

Recorded: O3: with the empty list every well-formed host passes (HV05). Still refused with a 400
(HV03): a malformed `Host` value, whatever the URI names (O2), and a request with neither a `Host`
nor an authority of the URI. The `Origin` settings are untouched: with the default ones neither
allowlist check remains (O4, a departure from the MCP specification, see HV06). Linkage `patch-27`
(hunk D only). Placement: top-level. -/
@[step]
theorem StreamableHttpServerConfig.disable_allowed_hosts_spec (self : StreamableHttpServerConfig) :
    StreamableHttpServerConfig.disable_allowed_hosts self ⦃
      (result : StreamableHttpServerConfig) =>
      result = { self with allowed_hosts := alloc.vec.Vec.new String } ⦄ := by
  simp only [StreamableHttpServerConfig.disable_allowed_hosts, alloc.vec.Vec.clear, bind_ok,
    WP.spec_ok]

/-! ## HV09: `StreamableHttpServerConfig::with_allowed_origins` (lines 367–373; patched 734–744) -/

/-- **Spec theorem for `StreamableHttpServerConfig::with_allowed_origins`** (HV09)

As HV07 for `allowed_origins` (line 371; patched 738–742, hunk S2): the list is replaced by the
converted entries, in iteration order, repetitions and blank entries kept; every other field is
unchanged, in particular the enforcement flag `validate_empty_origin_allowlist`.

Recorded: O13: every text is accepted, without an error; an entry that denotes no origin still
makes the list non-empty, so the `Origin` is checked (line 1361, HV04). O4: an empty argument
switches the check off, unless the flag is set; with any list a request without an `Origin` passes
this check (lines 1364–1366, HV04). What an entry admits: TR25, TR26 (O6; bug H82).

Premises, what is not stated, the exceptions (I) and (P) and the Rust-level condition (for the
`collect` of line 371): as HV07. Linkage `patch-27` (hunks S2, D). Placement: top-level. -/
@[step]
theorem StreamableHttpServerConfig.with_allowed_origins_spec {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_origins : T1)
    (it : Clause1_IntoIter) (items : List T0) (strings : List String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_origins = ok it)
    (h_yields : IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it items)
    (h_into :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) items strings)
    (h_len : strings.length ≤ Usize.max) :
    StreamableHttpServerConfig.with_allowed_origins coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_origins ⦃
      (result : StreamableHttpServerConfig) =>
      ∃ v : alloc.vec.Vec String,
        v.val = strings ∧ result = { self with allowed_origins := v } ⦄ := by
  obtain ⟨v, hv, hvv⟩ := Proofs.Model.Subscriptions.resource_subscriptions_loop_eq_ok
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst items it strings
    (alloc.vec.Vec.new String) h_yields h_into
    (by rwa [vec_new_val, List.length_nil, Nat.zero_add])
  simp only [StreamableHttpServerConfig.with_allowed_origins, h_into_iter, bind_ok,
    with_allowed_origins_loop_eq, hv, WP.spec_ok]
  exact ⟨v, hvv, rfl⟩

/-- **HV09, failing `into_iter`**: as `with_allowed_hosts_fail_into_iter` (line 371; patched 739).
Placement: top-level. -/
theorem StreamableHttpServerConfig.with_allowed_origins_fail_into_iter
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_origins : T1) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_origins = fail e) :
    StreamableHttpServerConfig.with_allowed_origins coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_origins = fail e := by
  rw [StreamableHttpServerConfig.with_allowed_origins, h_into_iter, bind_fail]

/-- **HV09, failing `into`**: as `with_allowed_hosts_fail_into` (patched 739–741), the exceptions
and the Rust-level condition of HV07 included. Placement: top-level. -/
theorem StreamableHttpServerConfig.with_allowed_origins_fail_into
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_origins : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_origins = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length ≤ Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = fail e) :
    StreamableHttpServerConfig.with_allowed_origins coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_origins = fail e := by
  rw [StreamableHttpServerConfig.with_allowed_origins, h_into_iter, bind_ok,
    with_allowed_origins_loop_eq,
    Proofs.Model.Subscriptions.resource_subscriptions_loop_eq_fail _ _ x post e pre_strings.length
      h_len (.inl h_into_x) pre it pre_strings _ h_yields h_into_pre
      (Nat.zero_add _), bind_fail]

/-- **HV09, too many entries (Lean only)**: as `with_allowed_hosts_fail_size` (patched 740), the
exceptions and the Rust-level condition of HV07 included. Placement: top-level. -/
theorem StreamableHttpServerConfig.with_allowed_origins_fail_size
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_origins : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (s : String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_origins = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length = Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = ok s) :
    StreamableHttpServerConfig.with_allowed_origins coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_origins = fail .maximumSizeExceeded := by
  rw [StreamableHttpServerConfig.with_allowed_origins, h_into_iter, bind_ok,
    with_allowed_origins_loop_eq,
    Proofs.Model.Subscriptions.resource_subscriptions_loop_eq_fail _ _ x post
      .maximumSizeExceeded pre_strings.length h_len.le (.inr ⟨⟨s, h_into_x⟩, h_len, rfl⟩) pre it
      pre_strings _ h_yields h_into_pre (Nat.zero_add _), bind_fail]

/-! ## HV10: `StreamableHttpServerConfig::enforce_origin_validation` (lines 375–378; patched
746–749) -/

/-- **Spec theorem for `StreamableHttpServerConfig::enforce_origin_validation`** (HV10)

The configuration with the flag `validate_empty_origin_allowlist` set (line 376) and every other
field unchanged, in particular the `Origin` allowlist. Never fails; no premise.

The `Origin` is then checked whatever the list (line 1361, HV04): with an empty list every present
`Origin` is refused, while a request without one still passes this check (O4). Linkage `patch-27`
(hunk D only). Placement: top-level. -/
@[step]
theorem StreamableHttpServerConfig.enforce_origin_validation_spec
    (self : StreamableHttpServerConfig) :
    StreamableHttpServerConfig.enforce_origin_validation self ⦃
      (result : StreamableHttpServerConfig) =>
      result = { self with validate_empty_origin_allowlist := true } ⦄ := by
  simp only [StreamableHttpServerConfig.enforce_origin_validation, WP.spec_ok]

/-! ## HV11: `StreamableHttpServerConfig::disable_allowed_origins` (lines 380–384; patched
751–755) -/

/-- **Spec theorem for `StreamableHttpServerConfig::disable_allowed_origins`** (HV11)

The configuration with an empty `allowed_origins` (line 381) and the flag
`validate_empty_origin_allowlist` cleared (line 382), also after `enforce_origin_validation`; every
other field is unchanged. Never fails; no premise. With this configuration no `Origin` is checked
(lines 1361–1363, HV04; O4, see HV06). Linkage `patch-27` (hunk D only). Placement: top-level. -/
@[step]
theorem StreamableHttpServerConfig.disable_allowed_origins_spec
    (self : StreamableHttpServerConfig) :
    StreamableHttpServerConfig.disable_allowed_origins self ⦃
      (result : StreamableHttpServerConfig) =>
      result =
        { self with
          allowed_origins := alloc.vec.Vec.new String
          validate_empty_origin_allowlist := false } ⦄ := by
  simp only [StreamableHttpServerConfig.disable_allowed_origins, alloc.vec.Vec.clear, bind_ok,
    WP.spec_ok]

/-! ## HV02: `forbidden_response` (lines 1061–1066; patched 1466–1472) -/

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::forbidden_response`** (HV02)

The response `forbidden` of the converted message: status 403, `HTTP/1.1`, no header, in particular
no `content-type` (O10), no extension, and the body of the message's bytes (opaque, named only as
the value returned). The `expect("valid response")` (line 1065) never panics.

Premise: caller code (`h_into`: `message.into()` returns `text`; `forbidden_response_fail` is the
failing case; a conversion that does not return is not stated); in HV04 and HV05 the argument is a
`&str` literal, whose conversion returns it. Exception (I), not a premise: a conversion with side
effects outside its argument, or whose result depends on anything else. Linkage `patch-27` (hunk B2;
`prim::text_body` from patch 23). Placement: internal (private). -/
@[step]
theorem forbidden_response_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (message : T0) (text : String)
    (h_into : coreconvertIntoT0StringInst.into message = ok text) :
    forbidden_response coreconvertIntoT0StringInst message ⦃ (result : ErrorResponse) =>
      result = forbidden (utf8Bytes text) ⦄ := by
  rw [forbidden_response_eq _ message text h_into, WP.spec_ok]

/-- **Failure companion of `forbidden_response`** (HV02): a failure of the caller's `message.into()`
(line 1064) is the failure of the call. Placement: internal. -/
theorem forbidden_response_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (message : T0) (e : Error)
    (h_into : coreconvertIntoT0StringInst.into message = fail e) :
    forbidden_response coreconvertIntoT0StringInst message = fail e := by
  simp only [forbidden_response, http.response.ResponseTuple.builder,
    http.status.StatusCode.FORBIDDEN, http.response.Builder.status,
    core.convert.TryInto.Blanket.try_into, core.convert.TryFromTUNever.Blanket.try_from,
    core.convert.IntoFrom.into, bind_ok, h_into, bind_fail]

/-! ## HV01: `bad_request_response` (lines 1303–1311; patched 1717–1726) -/

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::bad_request_response`**
(HV01)

The response `badRequest` of the message: status 400, `HTTP/1.1`, the one header `content-type:
text/plain; charset=utf-8` (O10), no extension, and the body of the message's bytes (opaque, named
only as the value returned). The `expect` (line 1310) never panics.

Premise (U): the message is UTF-8 (every `&str` is); `bad_request_response_fail` shows it exact.
Stated exception `MaxSizeReached` (HVD2): `Builder::header` is modelled without it; it cannot occur
for one header on an empty map. Linkage `patch-27` (hunk B1; `prim::text_body` from patch 23).
Placement: internal (private). -/
@[step]
theorem bad_request_response_spec (message : Str) (h_utf8 : ExtModel.IsUtf8 message.val) :
    bad_request_response message ⦃ (result : ErrorResponse) =>
      result = badRequest message.val ⦄ := by
  obtain ⟨s, hs⟩ := h_utf8
  rw [bad_request_response_eq message s hs, WP.spec_ok]

/-- **Failure companion of `bad_request_response`** (HV01): off UTF-8 the model of `str::to_owned`
(line 1304, `to_string`; patched 1719) fails with `undef`. Lean only: no Rust `&str` is such a
value. Placement: internal. -/
theorem bad_request_response_fail (message : Str) (h_utf8 : ¬ ExtModel.IsUtf8 message.val) :
    bad_request_response message = fail .undef := by
  have h : ExtModel.strOfBytes? message.val = none :=
    (strOfBytes?_eq_none_iff _).2 fun s hs => h_utf8 ⟨s, hs⟩
  simp only [bad_request_response, Str.Insts.AllocBorrowToOwnedString.to_owned, h, bind_fail]

/-! ## HV03: `parse_host_header` (lines 1313–1338; patched 1728–1748) -/

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::parse_host_header`** (HV03)

`Ok` of the request's host and port, or `Err` of the 400 response of the first failing check
(`Defs.Tower.requestHost`). With a `Host` header, its first value decides: not header text, "Invalid
Host header encoding" (lines 1315–1320); not an authority, "Invalid Host header" (1321–1328);
otherwise the normalized host of that authority (`normalizeHost`, TR20) and its port
(`Authority::port_u16`) (1329). The value is not trimmed. Without a `Host` header, the same from the
authority of the request URI, or "missing Host header" if it has none (1333–1337). No premise.

Relative to: for the `Host` value, the exact `Authority` model, so the answer is decided for every
concrete value. For the request URI, the opaque `ExtModel.uriAuthority`: the statement holds for
every value of it and says nothing about its text. The model may hold a text there that Rust never
gives, as `uri.authority()` returns only parsed authorities; on such a text the statement describes
the model only.

Recorded: O1: later `Host` values are not read. O2: with a `Host` value the URI is not consulted,
also when the value is refused. O9: user information is dropped, and a comma is part of the name.
O12: the encoding refusal covers valid UTF-8 outside ASCII. Exceptions, not premises: the `tracing`
event of each refusal (lines 1318, 1323–1326, 1334) is not modelled, nor a subscriber that panics or
blocks; `MaxSizeReached` as HV01. Linkage `patch-27` (hunk H1; through HV01 also B1) and, through
`prim::get_header`, HV01 and TR21, patch 23. Placement: internal (private). -/
@[step]
theorem parse_host_header_spec (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    parse_host_header uri headers ⦃
      (result : core.result.Result NormalizedAuthority ErrorResponse) =>
      result =
        match requestHost uri headers with
        | .ok host => .Ok host
        | .error r => .Err r.response ⦄ := by
  rw [parse_host_header_eq, WP.spec_ok]

/-! ## HV05: `validate_dns_rebinding_headers` (lines 1340–1355; patched 1750–1763) -/

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::validate_dns_rebinding_headers`** (HV05)

The one answer for every request head and every configuration: `Ok(())` exactly when
`Defs.Tower.requestRejection` finds no reason to refuse, otherwise `Err` of the response of the
first failing check, in this order (`Rejection.response` gives status, headers and body):

1. the first `Host` value is not header text: 400 "Bad Request: Invalid Host header encoding";
2. it is not an authority: 400 "Bad Request: Invalid Host header";
3. there is no `Host` and the URI has no authority: 400 "Bad Request: missing Host header";
4. the host does not pass the `Host` allowlist (`hostIsAllowed`, TR23): 403 "Forbidden: Host header
   is not allowed";
5. the `Origin` is checked (the allowlist is not empty, or the enforcement flag is set) and its
   first value is not header text: 403 "Forbidden: Invalid Origin header encoding";
6. it denotes no origin (`originValue?`, TR24): 403 "Forbidden: Invalid Origin header";
7. the origin does not pass the allowlist (`originIsAllowed`, TR26): 403 "Forbidden: Origin header
   is not allowed".

Relative to: for the host and the `Host` entries, the exact `Authority` model (HV03, TR22); for a
host from the URI, the opaque `ExtModel.uriAuthority` (HV03); for the `Origin` value and entries, as
HV04.

Premises: every allowlist entry fits a slice (`h_hosts`, `h_origins`): as HV04, for both lists
(lines 1346, 1380; TR23, TR26).

Recorded: O1 and O2: the first `Host` value decides, also when a second one, or the URI, names
another host. O3: check 4 never refuses with an empty `Host` list. O4: a request without an `Origin`
passes checks 5 to 7; with the default configuration they do not apply, so every `Origin` passes (a
departure from the MCP specification, see HV06). O6: a `Host` entry without a port admits every port
(bug H82: so does an entry whose port is not a `u16`); one with a port admits only that port, and no
`Host` without one, as no default port is supplied (TR23); `Origin` entries as HV04. O11: an
`Origin` that names the request's own host is not excused. O5, O7, O8, O12: as HV04; O9: as HV03;
O10: 400 with a `content-type`, 403 without. Exceptions, not premises: the `tracing` events and
`MaxSizeReached`, as HV03.

Not covered: the async `handle`, whose first statement is this call and which returns the response
on `Err` (lines 1960–1964; read from the source, not proved). Not claimed: that every request is
checked, or that DNS rebinding is prevented; the headers are what the client sends. Linkage
`patch-27` (hunks V1, D; through HV01–HV04 also B1, B2, H1, V2) and, through these and TR23, patch
23. Placement: internal (private). -/
@[step]
theorem validate_dns_rebinding_headers_spec (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_hosts : ∀ e ∈ config.allowed_hosts.val, UsizeFits e)
    (h_origins : ∀ e ∈ config.allowed_origins.val, UsizeFits e) :
    validate_dns_rebinding_headers uri headers config ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = checkResult (requestRejection uri headers config) ⦄ := by
  rw [validate_dns_rebinding_headers_eq uri headers config h_hosts h_origins, WP.spec_ok]

/-! ## HV04: `validate_origin_header` (lines 1357–1388; patched 1765–1789) -/

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::validate_origin_header`**
(HV04)

`Ok(())` exactly when `Defs.Tower.originRejection` finds no reason to refuse: the `Origin` is not
checked, since the allowlist is empty and the enforcement flag is not set (lines 1361–1363), or
there is no `Origin` header (1364–1366), or its first value is header text, denotes an origin and
passes the allowlist. Otherwise `Err` of the 403 response of the first failing check: "Invalid
Origin header encoding" (1367–1372), "Invalid Origin header" (1373–1379), "Origin header is not
allowed" (1380–1386).

Relative to the opaque `Uri` parser (`ExtModel.uriTryFrom`, `uriSchemeStr`, `uriAuthority`), for the
value and for the entries: the statement holds for every joint outcome (TRD9) and does not say which
texts parse. So where the `Origin` is checked, the answer for a concrete value is decided only if
the value is not header text, blank, or `null`; for any other text it depends on the parser.

Premise: every entry of `allowed_origins` fits a slice (`h_origins`, as TR26; every Rust `String`
does). It is stronger than needed, as an entry that is not read does not matter, but cannot be
dropped: the model of `String::deref` (line 1380) fails above `usize::MAX` bytes.

Recorded: O1: later `Origin` values are not read. O4: an absent `Origin` passes, also with the flag
set. O5: `null`, in any ASCII case, is compared with the entry `null` only. O6: an entry without a
port admits every port (bug H82: in `http` 1.6.0 so does an entry whose port is not a `u16`), one
with the scheme's default port also an `Origin` without a port (TR25, TR26). O7, O8: names and
addresses are compared as text. O10: every refusal is a 403 without a `content-type`. O12: the
encoding refusal covers valid UTF-8 outside ASCII. Exception, not a premise: the `tracing` event of
each refusal (lines 1370, 1374–1377, 1381–1384), as HV03. Linkage `patch-27` (hunks V2, D; through
HV02 also B2) and, through `prim::get_header`, HV02, TR24 and TR26, patch 23. Placement: internal
(private). -/
@[step]
theorem validate_origin_header_spec
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_origins : ∀ e ∈ config.allowed_origins.val, UsizeFits e) :
    validate_origin_header headers config ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = checkResult (originRejection headers config) ⦄ := by
  rw [validate_origin_header_eq headers config h_origins, WP.spec_ok]

/-! ## Companions (C1–C6)

Apart from the eleven targets; all internal, all six kept by the spec owner (decision HVD8). C1
follows from HV05 alone and C2 from HV04. C3 follows from HV04 except that it needs no size premise.
C4 follows from HV06 and HV05 with a computation of the exact `Authority` model on the three default
entries; C5 from HV11 and HV04; C6 from HV06, HV08 and HV05. -/

/-- **C1: when a request passes** (from HV05). The answer is `Ok(())` exactly when the request has a
host (`requestHost`) that passes the `Host` allowlist and, if the `Origin` is checked, its first
value, if there is one, is header text and denotes an origin that passes the `Origin` allowlist.
Premises and relativity as HV05. Linkage `patch-27`, as HV05. -/
theorem validate_dns_rebinding_headers_eq_ok_iff (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_hosts : ∀ e ∈ config.allowed_hosts.val, UsizeFits e)
    (h_origins : ∀ e ∈ config.allowed_origins.val, UsizeFits e) :
    validate_dns_rebinding_headers uri headers config = ok (.Ok ()) ↔
      (∃ host, requestHost uri headers = .ok host ∧
        hostIsAllowed host config.allowed_hosts.val = true) ∧
      (originIsChecked config = true →
        ∀ v, firstHeaderValue headers (utf8Bytes "origin") = some v →
          isHeaderText v = true ∧
          ∃ origin, originValue? v.inner.data.val = some origin ∧
            originIsAllowed origin config.allowed_origins.val = true) := by
  have hok : ∀ o : Option Rejection, ok (checkResult o) = ok (.Ok ()) ↔ o = none := fun o => by
    cases o with
    | none => exact iff_of_true rfl rfl
    | some r => simp only [checkResult, ok.injEq, reduceCtorEq]
  rw [validate_dns_rebinding_headers_eq uri headers config h_hosts h_origins, hok, requestRejection]
  cases requestHost uri headers with
  | error r => simp only [reduceCtorEq, false_and, exists_false]
  | ok host =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases hostIsAllowed host config.allowed_hosts.val with
    | false => simp only [Bool.false_eq_true, ite_false, reduceCtorEq, false_and]
    | true =>
      simp only [ite_true, true_and, originRejection]
      cases originIsChecked config with
      | false => simp only [Bool.false_eq_true, ite_false, false_imp_iff]
      | true =>
        simp only [ite_true, forall_const, checkedOriginRejection]
        cases firstHeaderValue headers (utf8Bytes "origin") with
        | none => simp only [reduceCtorEq, false_imp_iff, implies_true]
        | some v =>
          simp only [Option.some.injEq, forall_eq']
          cases isHeaderText v with
          | false => simp only [Bool.false_eq_true, ite_false, reduceCtorEq, false_and]
          | true =>
            simp only [ite_true, true_and]
            cases originValue? v.inner.data.val with
            | none => simp only [reduceCtorEq, false_and, exists_false]
            | some origin =>
              simp only [ite_eq_left_iff, Bool.not_eq_true, reduceCtorEq, imp_false,
                Bool.not_eq_false, Option.some.injEq, exists_eq_left']

/-- **C2: an enforced empty list refuses every present `Origin`** (from HV04): with the flag set
(HV10) and no entry, this check refuses a request with an `Origin` header, `null` included, with a
403 whose text depends on the value only (lines 1361–1386). The documented purpose of
`enforce_origin_validation` (lines 268–269). No size premise: there is no entry. Linkage `patch-27`,
as HV04. -/
theorem validate_origin_header_spec_of_enforced_nil
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) (v : http.header.value.HeaderValue)
    (h_flag : config.validate_empty_origin_allowlist = true)
    (h_nil : config.allowed_origins.val = [])
    (h_origin : firstHeaderValue headers (utf8Bytes "origin") = some v) :
    validate_origin_header headers config ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = .Err (Rejection.response
        (if isHeaderText v then
          if (originValue? v.inner.data.val).isSome then .originNotAllowed else .originInvalid
        else .originEncoding)) ⦄ := by
  have hc : originIsChecked config = true := by rw [originIsChecked, h_flag, Bool.true_or]
  have hn : ∀ origin, originIsAllowed origin [] = false := fun _ => rfl
  rw [validate_origin_header_eq headers config (by rw [h_nil]; exact fun _ he => nomatch he),
    WP.spec_ok]
  simp only [originRejection, hc, ite_true, checkedOriginRejection, h_origin, h_nil, hn]
  cases isHeaderText v with
  | false => rfl
  | true =>
    cases originValue? v.inner.data.val with
    | none => rfl
    | some origin => rfl

/-- **C3: an absent `Origin` always passes this check**, for every configuration, also with the flag
set (lines 1364–1366, O4; the field's documentation, line 257: "missing-`Origin` requests still
pass"). No size premise: no entry is read. Linkage `patch-27`, as HV04. -/
theorem validate_origin_header_spec_of_firstHeaderValue_eq_none
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_origin : firstHeaderValue headers (utf8Bytes "origin") = none) :
    validate_origin_header headers config ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ := by
  rw [validate_origin_header_eq_of_firstHeaderValue_eq_none headers config h_origin, WP.spec_ok]

/-- **C4: what the default configuration lets pass** (HV06, then HV05): exactly the requests whose
host is `localhost`, `127.0.0.1` or `::1`, as text after normalization, on every port (O6, O7, O8)
and with every `Origin` (O4); another host gets the 403 of the `Host` allowlist, a request without a
usable host its 400. No premise; for the host from the URI, relative as HV03. Linkage `patch-27`, as
HV05. -/
theorem validate_dns_rebinding_headers_spec_of_default (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    (do
      let config ← StreamableHttpServerConfig.Insts.CoreDefaultDefault.default
      validate_dns_rebinding_headers uri headers config) ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result =
        match requestHost uri headers with
        | .error r => .Err r.response
        | .ok host =>
          if host.host ∈ ["localhost", "127.0.0.1", "::1"] then .Ok ()
          else .Err Rejection.hostNotAllowed.response ⦄ := by
  obtain ⟨config, hd, hosts, hhosts, hconfig⟩ :=
    exists_ok_of_spec StreamableHttpServerConfig.Insts.CoreDefaultDefault.default_spec
  have h1 : config.allowed_hosts.val = ["localhost", "127.0.0.1", "::1"] := by
    rw [hconfig]; exact hhosts
  have h2 : config.allowed_origins.val = [] := by rw [hconfig]; rfl
  have h3 : originIsChecked config = false := by rw [hconfig]; rfl
  have h_hosts : ∀ e ∈ config.allowed_hosts.val, UsizeFits e := by
    rw [h1]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨usizeFits_of_le (by decide +kernel), usizeFits_of_le (by decide +kernel),
      usizeFits_of_le (by decide +kernel)⟩
  rw [hd, bind_ok, validate_dns_rebinding_headers_eq uri headers config h_hosts
    (by rw [h2]; exact fun _ he => nomatch he), WP.spec_ok]
  simp only [requestRejection, originRejection, h1, h3, hostIsAllowed_default, Bool.false_eq_true,
    ite_false, decide_eq_true_eq]
  cases requestHost uri headers with
  | error r => rfl
  | ok host =>
    dsimp only
    split <;> rfl

/-- **C5: after `disable_allowed_origins` no request is refused for its `Origin`** (HV11, then
HV04), whatever the configuration before, also after `enforce_origin_validation` (lines 380–384
and 1361–1363; O4). No size premise: no entry is left. Linkage `patch-27`, as HV04. -/
theorem validate_origin_header_spec_of_disable_allowed_origins
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) :
    (do
      let config' ← StreamableHttpServerConfig.disable_allowed_origins config
      validate_origin_header headers config') ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ := by
  obtain ⟨config', hd, hconfig⟩ :=
    exists_ok_of_spec (StreamableHttpServerConfig.disable_allowed_origins_spec config)
  rw [hd, bind_ok, validate_origin_header_eq_of_originIsChecked_eq_false headers config'
    (by rw [hconfig]; rfl), WP.spec_ok]

/-- **C6: the default configuration after `disable_allowed_hosts`** (HV06, then HV08 and HV05):
every request with a usable host passes, with every `Origin`; a request without one still gets its
400 (lines 363–366 and 1340–1363; O3 with O4, a departure from the MCP specification, see HV06). No
premise; for the host from the URI, relative as HV03. Linkage `patch-27`, as HV05. -/
theorem validate_dns_rebinding_headers_spec_of_default_disable_allowed_hosts (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    (do
      let config ← StreamableHttpServerConfig.Insts.CoreDefaultDefault.default
      let config' ← StreamableHttpServerConfig.disable_allowed_hosts config
      validate_dns_rebinding_headers uri headers config') ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result =
        match requestHost uri headers with
        | .error r => .Err r.response
        | .ok _ => .Ok () ⦄ := by
  obtain ⟨config, hd, hosts, -, hconfig⟩ :=
    exists_ok_of_spec StreamableHttpServerConfig.Insts.CoreDefaultDefault.default_spec
  obtain ⟨config', hd', hconfig'⟩ :=
    exists_ok_of_spec (StreamableHttpServerConfig.disable_allowed_hosts_spec config)
  have h1 : config'.allowed_hosts.val = [] := by rw [hconfig']; rfl
  have h2 : config'.allowed_origins.val = [] := by rw [hconfig', hconfig]; rfl
  have h3 : originIsChecked config' = false := by rw [hconfig', hconfig]; rfl
  rw [hd, bind_ok, hd', bind_ok, validate_dns_rebinding_headers_eq uri headers config'
    (by rw [h1]; exact fun _ he => nomatch he) (by rw [h2]; exact fun _ he => nomatch he),
    WP.spec_ok]
  simp only [requestRejection, originRejection, h1, h3, hostIsAllowed, List.isEmpty_nil,
    Bool.true_or, ite_true, Bool.false_eq_true, ite_false]
  cases requestHost uri headers with
  | error r => rfl
  | ok host => rfl

end rmcp.transport.streamable_http_server.tower
