/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Transport.TransportClient

@[expose] public section

/-!
# Public API of `crates/rmcp/src/transport/streamable_http_client.rs` (TR35–TR37, TR44)

The 4 top-level statements, in Rust source order: TR36 `InsufficientScopeError::can_upgrade` (line
170), TR37 `InsufficientScopeError::get_required_scope` (line 175), TR35 `HttpStatusError::new`
(line 207) and TR44 `Default for StreamableHttpResponseLimits` (line 482), all `ORIGINAL`; line
numbers are upstream `7caec76`. The internal statements of this file, TR43
`negotiate_version_headers` (line 118) and TR38 `json_rpc_body_preview` (line 275), are in
`formal/proofs/Proofs/Internal/Transport/StreamableHttpClient.lean`. Definitions used:
`Defs.Skill.UsizeFits`.

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| TR36 | `InsufficientScopeError::can_upgrade` | `true` exactly when a required scope is known. | none |
| TR37 | `InsufficientScopeError::get_required_scope` | The text of the required scope, `None` if there is none (the clients set it from TR02's result, bugs H78, H79). | fits |
| TR35 | `HttpStatusError::new` | The status unchanged; the `Retry-After` value kept exactly when it has at most 128 bytes, else dropped; its text not otherwise checked (TRSR-B4). | fits |
| TR44 | `Default for StreamableHttpResponseLimits` | 16 MiB per SSE event, 16 MiB per JSON response, 64 KiB per error-body prefix, as documented. | none |

Each row says that the call does not panic and that its result satisfies the guarantee. Assumption
**fits** (TR35, TR37): a given `String` fits a slice (`Defs.Skill.UsizeFits`; every Rust `String`
meets it).

Classification (TRD20): TRSR-B4 is a recorded behaviour, not a bug (`formal/docs/FINDINGS.md`); the
theorem docstrings keep their signed-off wording.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), `overflow-checks=true`, `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`;
until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).

## Not covered

Not translated, so no statement: the re-export `SseError` (line 14); the aliases `BoxedSseStream`
and `SseTaskResult` (lines 41–42); `build_request_headers` (line 45), `request_version_headers`
(line 73) and `cache_tools_from_response` (line 94); `AuthRequiredError` with `new` (from line 139);
`InsufficientScopeError::new` (line 162); `StreamableHttpError` with `auth_challenge` (from lines
217 and 299); `json_rpc_parse_error_message` (line 292); `StreamableHttpProtocolError` (line 317);
`StreamableHttpPostResponse` with its `Debug` impl, `expect_initialized`, `expect_json` and
`expect_accepted_or_json` (from line 327); `legacy_discover_response` (line 423); the
`StreamableHttpResponseLimits` struct (line 467; its `Default` is TR44); the trait
`StreamableHttpClient` (from line 512); `RetryConfig` (line 629); `StreamableHttpClientReconnect`
with its `SseStreamReconnect` impl (from line 634); `SessionCleanupInfo` (line 684);
`StreamableHttpClientWorker` with `PostResult`, `PostSession`, its constructors, its methods and its
`Worker` impl (from line 694); `StreamableHttpClientTransport` with `with_client` (from line 2081);
`StreamableHttpClientTransportConfig` with its builder methods, `response_limits` and its `Default`
impl (from line 2170); and the tests (from line 2356). The constants `SESSION_CLEANUP_TIMEOUT` (line
43), `MAX_RETRY_AFTER_BYTES` (line 180) and `JSON_RPC_BODY_PREVIEW_LEN` (line 272) have no statement
of their own. Not covered either: allocation failure.

## Provenance

Each statement was signed off by the spec owner (Hoang Le Truong) on 2026-12-10 (TRD16); the
definitions it names were accepted (TRD17). The statements are byte-identical to the signed-off
drafts (checked mechanically, comments stripped and whitespace normalised). The theorem docstrings
are reproduced unchanged. Each statement is restated as a theorem `Theorems.<module>.<function>`
(`_spec` dropped; `_fail` and `_eq` companions keep their names), proved by the spec theorem in
`formal/proofs/Proofs/Transport/TransportClient.lean` and followed by the assumptions its proof
depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace
of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged, and appear
in Rust source order (TRD23).
-/

open Aeneas Aeneas.Std Result

namespace rmcp.transport.streamable_http_client

/-- **Spec theorem for `InsufficientScopeError::can_upgrade`** (TR36, top-level)

`true` exactly when a required scope is known (`streamable_http_client.rs` lines 169–172). No
premise. -/
theorem
    _root_.Theorems.streamable_http_client.InsufficientScopeError.can_upgrade
    (self : InsufficientScopeError) :
    InsufficientScopeError.can_upgrade self ⦃ (result : Bool) =>
      result = self.required_scope.isSome ⦄ :=
  rmcp.transport.streamable_http_client.InsufficientScopeError.can_upgrade_spec self

/--
info: 'Theorems.streamable_http_client.InsufficientScopeError.can_upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.streamable_http_client.InsufficientScopeError.can_upgrade

/-- **Spec theorem for `InsufficientScopeError::get_required_scope`** (TR37, top-level)

The text of the required scope, `None` if there is none (`streamable_http_client.rs` lines
174–177, `self.required_scope.as_deref()`). Premise: the scope fits a slice
(`Defs.Skill.UsizeFits`, the bound of the model of `String::deref`). -/
theorem
    _root_.Theorems.streamable_http_client.InsufficientScopeError.get_required_scope
    (self : InsufficientScopeError)
    (h_fits : ∀ s, self.required_scope = some s → Defs.Skill.UsizeFits s) :
    InsufficientScopeError.get_required_scope self ⦃ (result : Option Str) =>
      result.map (·.val) = self.required_scope.map Defs.utf8Bytes ⦄ :=
  rmcp.transport.streamable_http_client.InsufficientScopeError.get_required_scope_spec self h_fits

/--
info: 'Theorems.streamable_http_client.InsufficientScopeError.get_required_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.streamable_http_client.InsufficientScopeError.get_required_scope

/-- **Spec theorem for `HttpStatusError::new`** (TR35, top-level)

The status unchanged and the `Retry-After` value kept exactly when it has at most
`MAX_RETRY_AFTER_BYTES = 128` UTF-8 bytes, else dropped (`streamable_http_client.rs` lines 180,
207–212: `retry_after.filter(|value| value.len() <= MAX_RETRY_AFTER_BYTES)`); the value is not
otherwise checked (any text of at most 128 bytes is kept, TRSR-B4) and the status not restricted
(the doc comment, lines 203–206). Premise: a
given value fits a slice (`Defs.Skill.UsizeFits`, the bound of the model of `String::len`; every
Rust `String` meets it). -/
theorem
    _root_.Theorems.streamable_http_client.HttpStatusError.new
    (status : U16) (retry_after : Option String)
    (h_fits : ∀ s, retry_after = some s → Defs.Skill.UsizeFits s) :
    HttpStatusError.new status retry_after ⦃ (result : HttpStatusError) =>
      result =
        { status,
          retry_after := retry_after.filter (fun s => decide (s.utf8ByteSize ≤ 128)) } ⦄ :=
  rmcp.transport.streamable_http_client.HttpStatusError.new_spec status retry_after h_fits

/--
info: 'Theorems.streamable_http_client.HttpStatusError.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.streamable_http_client.HttpStatusError.new

/-- **Spec theorem for `Default for StreamableHttpResponseLimits`** (TR44, top-level)

16 MiB per SSE event (`DEFAULT_MAX_SSE_EVENT_SIZE = 16 * 1024 * 1024`, `client_side_sse.rs` line
18), 16 MiB per JSON response and 64 KiB per error-body prefix (`streamable_http_client.rs` lines
481–489, the method lines 482–488), as the doc comment says (lines 458–459). No premise. -/
theorem
    _root_.Theorems.streamable_http_client.StreamableHttpResponseLimits.Insts.CoreDefaultDefault.default :
    StreamableHttpResponseLimits.Insts.CoreDefaultDefault.default
      ⦃ (result : StreamableHttpResponseLimits) =>
      result = { max_sse_event_size := 16777216#usize,
                 max_json_response_size := 16777216#usize,
                 max_error_response_size := 65536#usize } ⦄ :=
  rmcp.transport.streamable_http_client.StreamableHttpResponseLimits.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.streamable_http_client.StreamableHttpResponseLimits.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.streamable_http_client.StreamableHttpResponseLimits.Insts.CoreDefaultDefault.default

end rmcp.transport.streamable_http_client
