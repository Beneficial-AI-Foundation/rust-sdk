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
# Public API of `crates/rmcp/src/transport/common/server_side_http.rs` (TR03–TR07)

The 7 top-level statements: TR03 `session_id` (line 16), TR04 `ServerSseMessage::new` (line 95)
with its equation `ServerSseMessage.new_eq`, TR05 `ServerSseMessage::from_message` (line 104), TR06
`ServerSseMessage::priming` (line 115) with `ServerSseMessage.priming_eq`, and TR07
`ServerSseMessage::retry` (line 124); line numbers are upstream `7caec76`. TR03 is `patch-23` (hunk
U1), TR04–TR07 `ORIGINAL`. Definitions used: `Defs.TransportServer.isSessionIdText`
(`formal/specs/Defs/TransportServer.lean`).

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| TR03 | `session_id` | The text of a hyphenated lowercase version-4 UUID (`isSessionIdText`): 36 bytes, `-` at positions 8, 13, 18, 23, `4` at 14, one of `8`–`b` at 19, lowercase hexadecimal digits elsewhere; nothing about which id. `patch-23`. | exception: random source |
| TR04 | `ServerSseMessage::new` | `{event_id: Some(s), message: Some(Arc(message)), retry: None}` for the conversion `s` of `event_id`. | caller code |
| TR04 | every outcome | `new` is the conversion of `event_id` followed by that message (a failing conversion fails the same way). | none |
| TR05 | `ServerSseMessage::from_message` | `{event_id: None, message: Some(Arc(message)), retry: None}`. | none |
| TR06 | `ServerSseMessage::priming` | `{event_id: Some(s), message: None, retry: Some(retry)}` for the conversion `s` of `event_id`. | caller code |
| TR06 | every outcome | `priming` is the conversion of `event_id` followed by that event. | none |
| TR07 | `ServerSseMessage::retry` | `{event_id: None, message: None, retry: Some(retry)}`. | none |

Each row says that the call does not panic and that its result satisfies the guarantee; an "every
outcome" row is an equation that holds whatever the conversion does. Assumption **caller code**
(TR04, TR06): the `Into<String>` conversion of `event_id` returns the string named. TR03 has no
premise; the model's single random value is a stated exception, not a premise (the operating
system's random source is assumed not to fail).

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), `overflow-checks=true`, `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`;
until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).

## Not covered

Not translated, so no statement: the `SessionId` type alias (line 14) and the constant
`DEFAULT_AUTO_PING_INTERVAL` (line 20); the `BoxResponse` alias and `accepted_response` (lines
22–29); the timer `TokioTimer` with its `Future` and `sse_stream::Timer` impls (lines 30–58);
`CancelOnDropStream` with its `Stream` impl (lines 60–77); the derived `Debug`, `Clone` and
`Default` of `ServerSseMessage` (line 79); `sse_stream_response` (from line 133),
`internal_error_response` (from line 181), `session_id_required_response` (from line 200) and
`expect_json` (from line 207); and the tests (from line 270). Not covered either: allocation
failure, and the random value of `session_id` beyond the shape of its text (TR03).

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
open Defs.TransportServer (isSessionIdText)

namespace rmcp.transport.common.server_side_http

/-- **Spec theorem for `rmcp::transport::common::server_side_http::session_id`** (TR03)

The call never fails and the session id is the text of a hyphenated lowercase version-4 UUID: 36
bytes, `-` at positions 8, 13, 18, 23, the version digit `4` at position 14, a variant digit
`8`–`b` at position 19, lowercase hexadecimal digits elsewhere
(`Defs.TransportServer.isSessionIdText`; upstream lines 16–18,
`uuid::Uuid::new_v4().to_string().into()`; patched lines 16–19, hunk U1, `prim::new_v4_string`,
patched lines 25–27). A fact true of every value of the random bits (review
rule "`transport/` values"); nothing is said about which id, and no statement relates two ids (the
model has one random value, `ExtModel.uuidRandomBits`; Rust draws fresh bits per call). Stated
exception, not a premise: Rust panics if the operating system's random source fails; the model
never fails. No premise. Placement: top-level (`pub fn`, no target calls it). -/
theorem _root_.Theorems.server_side_http.session_id :
    session_id ⦃ (result : alloc.rcs.arc.Arc Str) =>
      isSessionIdText result.data.val ⦄ :=
  rmcp.transport.common.server_side_http.session_id_spec

/--
info: 'Theorems.server_side_http.session_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server_side_http.session_id

/-- **Spec theorem for `rmcp::transport::common::server_side_http::ServerSseMessage::new`** (TR04)

Generic in the event-id type `T0` with its `Into<String>` instance (caller code): for a conversion
of `event_id` that returns `s` (premise `h_into`), the message with `event_id = Some(s)`, the
message in an `Arc` and no retry hint (upstream lines 95–101; patched 105–111). Every other outcome
of the conversion is covered by `ServerSseMessage.new_eq`. Placement: top-level. -/
theorem
    _root_.Theorems.server_side_http.ServerSseMessage.new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (event_id : T0)
    (message : model.JsonRpcMessage model.ServerRequest model.ServerResult
      model.ServerNotification)
    (s : String) (h_into : coreconvertIntoT0StringInst.into event_id = ok s) :
    ServerSseMessage.new coreconvertIntoT0StringInst event_id message ⦃
      (result : ServerSseMessage) =>
      result = { event_id := some s, message := some { data := message }, retry := none } ⦄ :=
  rmcp.transport.common.server_side_http.ServerSseMessage.new_spec
    coreconvertIntoT0StringInst event_id message s h_into

/--
info: 'Theorems.server_side_http.ServerSseMessage.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server_side_http.ServerSseMessage.new

/-- **TR04 for every outcome of the conversion**: `new` is the conversion of `event_id` followed by
the message of `ServerSseMessage.new_spec` (lines 95–101), so a failing or diverging conversion
fails or diverges the same way. No premise. Placement: top-level. -/
theorem
    _root_.Theorems.server_side_http.ServerSseMessage.new_eq {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (event_id : T0)
    (message : model.JsonRpcMessage model.ServerRequest model.ServerResult
      model.ServerNotification) :
    ServerSseMessage.new coreconvertIntoT0StringInst event_id message =
      (do
        let s ← coreconvertIntoT0StringInst.into event_id
        ok ({ event_id := some s, message := some { data := message }, retry := none } :
          ServerSseMessage)) :=
  rmcp.transport.common.server_side_http.ServerSseMessage.new_eq
    coreconvertIntoT0StringInst event_id message

/--
info: 'Theorems.server_side_http.ServerSseMessage.new_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server_side_http.ServerSseMessage.new_eq

/-- **Spec theorem for `rmcp::transport::common::server_side_http::ServerSseMessage::from_message`**
(TR05)

The message in an `Arc`, with no event id and no retry hint (upstream lines 104–110; patched
114–120). No premise. Placement: top-level. -/
theorem _root_.Theorems.server_side_http.ServerSseMessage.from_message
    (message : model.JsonRpcMessage model.ServerRequest model.ServerResult
      model.ServerNotification) :
    ServerSseMessage.from_message message ⦃ (result : ServerSseMessage) =>
      result = { event_id := none, message := some { data := message }, retry := none } ⦄ :=
  rmcp.transport.common.server_side_http.ServerSseMessage.from_message_spec message

/--
info: 'Theorems.server_side_http.ServerSseMessage.from_message' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server_side_http.ServerSseMessage.from_message

/-- **Spec theorem for `rmcp::transport::common::server_side_http::ServerSseMessage::priming`**
(TR06)

For a conversion of `event_id` that returns `s` (premise `h_into`), the priming event: `event_id =
Some(s)`, no message, the retry hint `retry` unchanged (upstream lines 115–121; patched 125–131;
SEP-1699). Every other outcome of the conversion: `ServerSseMessage.priming_eq`. Placement:
top-level. -/
theorem
    _root_.Theorems.server_side_http.ServerSseMessage.priming {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (event_id : T0)
    (retry : core.time.Duration) (s : String)
    (h_into : coreconvertIntoT0StringInst.into event_id = ok s) :
    ServerSseMessage.priming coreconvertIntoT0StringInst event_id retry ⦃
      (result : ServerSseMessage) =>
      result = { event_id := some s, message := none, retry := some retry } ⦄ :=
  rmcp.transport.common.server_side_http.ServerSseMessage.priming_spec
    coreconvertIntoT0StringInst event_id retry s h_into

/--
info: 'Theorems.server_side_http.ServerSseMessage.priming' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server_side_http.ServerSseMessage.priming

/-- **TR06 for every outcome of the conversion** (lines 115–121). No premise. Placement:
top-level. -/
theorem
    _root_.Theorems.server_side_http.ServerSseMessage.priming_eq {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (event_id : T0)
    (retry : core.time.Duration) :
    ServerSseMessage.priming coreconvertIntoT0StringInst event_id retry =
      (do
        let s ← coreconvertIntoT0StringInst.into event_id
        ok ({ event_id := some s, message := none, retry := some retry } : ServerSseMessage)) :=
  rmcp.transport.common.server_side_http.ServerSseMessage.priming_eq
    coreconvertIntoT0StringInst event_id retry

/--
info: 'Theorems.server_side_http.ServerSseMessage.priming_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server_side_http.ServerSseMessage.priming_eq

/-- **Spec theorem for `rmcp::transport::common::server_side_http::ServerSseMessage::retry`**
(TR07)

The retry hint alone: no event id (so the client's last event id is unchanged), no message, the
hint `retry` unchanged (upstream lines 124–130; patched 134–140). No premise. Placement:
top-level. -/
theorem _root_.Theorems.server_side_http.ServerSseMessage.impl.retry (retry : core.time.Duration) :
    ServerSseMessage.impl.retry retry ⦃ (result : ServerSseMessage) =>
      result = { event_id := none, message := none, retry := some retry } ⦄ :=
  rmcp.transport.common.server_side_http.ServerSseMessage.impl.retry_spec retry

/--
info: 'Theorems.server_side_http.ServerSseMessage.impl.retry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server_side_http.ServerSseMessage.impl.retry

end rmcp.transport.common.server_side_http
