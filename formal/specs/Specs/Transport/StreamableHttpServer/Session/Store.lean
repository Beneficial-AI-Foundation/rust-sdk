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
# Public API of `crates/rmcp/src/transport/streamable_http_server/session/store.rs` (TR10)

The top-level statement TR10 `SessionState::new` (line 73, `ORIGINAL`; upstream `7caec76`).

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| TR10 | `SessionState::new` | The state holding the given `InitializeRequestParams` unchanged. | none |

Each row says that the call does not panic and that its result satisfies the guarantee.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), `overflow-checks=true`, `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`;
until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).

## Not covered

Not translated, so no statement: the type aliases `EventId`, `StreamId`, `EventStream` and
`EventStoreError` (lines 10–19); the `EventStore` trait (from line 28) and its `Debug` impl (line
54); the derived `Debug`, `Clone`, `Serialize` and `Deserialize` of `SessionState` (line 66);
`SessionStoreError` (line 79); and the `SessionStore` trait (from line 115). Not covered either:
allocation failure.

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

namespace rmcp.transport.streamable_http_server.session.store

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::session::store::SessionState::new`** (TR10)

The state holding the given `InitializeRequestParams` unchanged (upstream lines 73–75). No premise.
Placement: top-level. -/
theorem _root_.Theorems.store.SessionState.new (initialize_params : model.InitializeRequestParams) :
    SessionState.new initialize_params ⦃ (result : SessionState) =>
      result = { initialize_params } ⦄ :=
  rmcp.transport.streamable_http_server.session.store.SessionState.new_spec initialize_params

/--
info: 'Theorems.store.SessionState.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.store.SessionState.new

end rmcp.transport.streamable_http_server.session.store
