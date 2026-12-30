/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Transport.TransportServer

@[expose] public section

/-!
# Public API of `crates/rmcp/src/transport/streamable_http_server/session/local.rs` (TR08, TR09)

The 2 top-level statements: TR08 `<EventId as FromStr>::from_str` (line 214, `patch-23`, hunk E1)
and TR09 `<SessionConfig as Default>::default` (line 1259, `ORIGINAL`); line numbers are upstream
`7caec76`. Definitions used: `Defs.TransportServer.eventIdOf` and `Defs.TransportServer.seconds`
(`formal/specs/Defs/TransportServer.lean`).

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| TR08 | `EventId::from_str` | Never fails; `Ok` exactly when `eventIdOf` succeeds: the index before the first `/`, the request id after it, each by Rust's unsigned `from_str` grammar; every error is `InvalidIndex` with the kind of the first failing parse (TRSR-A1, bug H77); `+5`, `007`, `1/02` accepted (TRSR-A2). `patch-23`. | none |
| TR09 | `Default for SessionConfig` | Channel capacity 16, keep-alive `Some(300 s)`, SSE retry `Some(3 s)`, completed-cache TTL 60 s, `init_timeout` `Some(60 s)`, as documented. | none |

Each row says that the call does not panic and that its result satisfies the guarantee.

Classification (TRD20): TRSR-A1 is the bug H77 and TRSR-A2 a recorded behaviour, not a bug
(`formal/docs/FINDINGS.md`); the theorem docstrings keep their signed-off wording.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), `overflow-checks=true`, `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`;
until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).

## Not covered

Not translated, so no statement: `LocalSessionManager` with `with_event_store`, `session_handle`
and its `SessionManager` impl (from line 33); `LocalSessionManagerError` (line 63); the `Display`
impl of `EventId` (line 189); the `EventIdParseError` enum itself (line 201; its `InvalidIndex`
constructor is reached by TR08); `CachedTx` and its methods (from line 236); `HttpRequestWise`,
`HttpRequestId` and `ResourceKey` (lines 353–365); `LocalSessionWorker` and its methods (from line
366); `SessionError` with its `From` impl (from line 391); `OutboundChannel` (line 417);
`StreamableHttpMessageReceiver` (line 423); `SessionEvent` (line 803); `SessionQuitReason` (line
838); `LocalSessionHandle` and its methods (from line 847); `SessionTransport` (line 1020);
`LocalSessionWorkerError` (line 1025); the `Worker` impl of `LocalSessionWorker` (from line 1041);
the `SessionConfig` struct and its associated constants (lines 1220–1256; TR09 states the default
values); `create_local_session` and `create_local_session_with_event_store` (from line 1275); and
the tests (from line 1310). Not covered either: allocation failure.

## Provenance

Each statement was signed off by the spec owner (Hoang Le Truong) on 2026-12-10 (TRD16); the
definitions it names were accepted (TRD17). The statements are byte-identical to the signed-off
drafts (checked mechanically, comments stripped and whitespace normalised). The theorem docstrings
are reproduced unchanged. Each statement is restated as a theorem `Theorems.<module>.<function>`
(`_spec` dropped; `_fail` and `_eq` companions keep their names), proved by the spec theorem in
`formal/proofs/Proofs/Transport/TransportServer.lean` and followed by the assumptions its proof
depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace
of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged, and appear
in Rust source order (TRD23).
-/

open Aeneas Aeneas.Std Result
open Defs.TransportServer (eventIdOf seconds)

namespace rmcp.transport.streamable_http_server.session.local

/-- **Spec theorem for `<EventId as FromStr>::from_str`** (TR08)

The call never fails. `Ok(e)` exactly when `Defs.TransportServer.eventIdOf` succeeds, with the
index and the request id of `e` as the numbers it gives: with a `/`, the text before the first `/`
is the index (`usize`) and the text after it the request id (`u64`); without one, the whole text
is the index and there is no request id. Each part follows Rust's unsigned `from_str` (one optional
leading `+`, decimal digits, leading zeros allowed, no white space). On failure the error is always
`InvalidIndex` with the error kind of the first failing parse (upstream lines 212–230; patched
212–231, hunk E1: `split_once` in `prim`, patched lines 1314–1316). No premise.

Recorded behaviour TRSR-A1: a request id that does not parse is reported as `InvalidIndex`
(line 217, `.map_err(EventIdParseError::InvalidIndex)`), not as `InvalidNumericRequestId`, which no
code path builds (nor `InvalidRequestIdType`, `MissingRequestId`). Recorded behaviour TRSR-A2: the
parser accepts non-canonical texts that `Display` (lines 189–197) never writes: `+5`, `007`,
`+1/+2`, `1/02`; `1/2/3` fails (the request id `2/3` is not a number); `/5` and `5/` fail with
`Empty`. Placement: top-level (`impl FromStr` of a `pub` type; no target calls it). -/
theorem
    _root_.Theorems.local.EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str (s : Str) :
    EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str s ⦃
      (result : core.result.Result EventId EventIdParseError) =>
      match result with
      | .Ok e => eventIdOf s.val = .ok (e.http_request_id.map (·.val), e.index.val)
      | .Err (.InvalidIndex err) => eventIdOf s.val = .error err.kind
      | .Err _ => False ⦄ :=
  rmcp.transport.streamable_http_server.session.local.EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str_spec
    s

/--
info: 'Theorems.local.EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.local.EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str

/-- **Spec theorem for `<SessionConfig as Default>::default`** (TR09)

The documented defaults: channel capacity 16, keep-alive `Some(300 s)`, SSE retry `Some(3 s)`,
completed-cache TTL 60 s, `init_timeout` `Some(60 s)` (upstream lines 1258–1268 with the
constants of lines 1250–1256; the doc comments of lines 1220–1248: "Default is 16", "Defaults to 5
minutes", "Default is 3 seconds", "Default is 60 seconds" twice). No premise. Placement: top-level
(`impl Default` of a `pub` type). -/
theorem
    _root_.Theorems.local.SessionConfig.Insts.CoreDefaultDefault.default :
    SessionConfig.Insts.CoreDefaultDefault.default ⦃ (result : SessionConfig) =>
      result =
        { channel_capacity := 16#usize, keep_alive := some (seconds 300#u64),
          sse_retry := some (seconds 3#u64), completed_cache_ttl := seconds 60#u64,
          init_timeout := some (seconds 60#u64) } ⦄ :=
  rmcp.transport.streamable_http_server.session.local.SessionConfig.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.local.SessionConfig.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.local.SessionConfig.Insts.CoreDefaultDefault.default

end rmcp.transport.streamable_http_server.session.local
