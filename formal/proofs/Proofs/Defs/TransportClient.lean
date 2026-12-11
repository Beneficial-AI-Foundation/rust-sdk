/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal

@[expose] public section

/-!
# Definitions for the internal client statements of `streamable_http_client.rs` (TR38, TR43)

Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`, drafter B) on 2026-12-10 for the
specification stage of the `transport/` cycle (round 1 and its fixes; moved here from the draft in
the round-2 fixes, lead decision under human decision TRD14, accepted (TRD17)). Imported from the
`Proofs` root since the sign-off. Spec owner: Hoang Le Truong. Signed off by the spec owner on
2026-12-10 (TRD16). Used only by internal statements (proved in
`formal/proofs/Proofs/Transport/TransportClient.lean` and restated in
`formal/proofs/Proofs/Internal/Transport/StreamableHttpClient.lean`; TR38 `json_rpc_body_preview`,
`pub(crate)`, and TR43 `negotiate_version_headers`, private), hence a `Proofs` module (human
decision 2026-11-24). The namespace is `Defs.TransportClient`, that of the top-level
`formal/specs/Defs/TransportClient.lean` (TR30, TR31; Meta/Task/Handler precedent), so the
statements name these definitions as `Defs.TransportClient.…` wherever they live.

Written from `crates/rmcp/src/transport/streamable_http_client.rs` (upstream `7caec76`) and
`alloc/src/string.rs` of `rust-src` of `nightly-2026-11-25`; `lossyText` reuses the models
`ExtModel.strOfBytes?` and `ExtModel.utf8LossyChars` (human decision TRD4).
-/

open Aeneas Aeneas.Std

namespace Defs.TransportClient

/-- **The text of `String::from_utf8_lossy(body)`** (`alloc/src/string.rs` lines 632–658, human
decision TRD4): the decoded text for valid UTF-8 (`ExtModel.strOfBytes?`), otherwise the decoded
valid sequences with one U+FFFD per maximal invalid subpart (`ExtModel.utf8LossyChars`). -/
def lossyText (body : List U8) : String :=
  match ExtModel.strOfBytes? body with
  | some s => s
  | none => String.ofList (ExtModel.utf8LossyChars body)

/-- **The longest prefix of the chars `cs` whose UTF-8 encoding has at most `n` bytes.** -/
def utf8Prefix (n : Nat) : List Char → List Char
  | [] => []
  | c :: cs => if c.utf8Size ≤ n then c :: utf8Prefix (n - c.utf8Size) cs else []

/-- **The preview of a non-empty body** (TR38 `json_rpc_body_preview`, `streamable_http_client.rs`
lines 275–288): the lossy text (line 279) if it has at most `JSON_RPC_BODY_PREVIEW_LEN = 256`
bytes (lines 272, 280–282), otherwise its longest prefix of whole chars with at most 256 bytes
(lines 283–287: the largest char boundary `end ≤ 256`, then `lossy[..end]`); the first case is
the second for a text of at most 256 bytes. The 256 bytes count the lossy text, not the body
(TRSR-B6). -/
def bodyPreview (body : List U8) : String :=
  String.ofList (utf8Prefix 256 (lossyText body).toList)

/-- **The protocol version of an initialization response** (TR43, `streamable_http_client.rs` lines
124–127): the `protocol_version` of a `Response` whose result is an `InitializeResult`, `none` for
every other message. -/
def initializeVersion? : rmcp.model.JsonRpcMessage rmcp.model.ServerRequest
    rmcp.model.ServerResult rmcp.model.ServerNotification → Option rmcp.model.ProtocolVersion
  | .Response r =>
    match r.result with
    | .InitializeResult ir => some ir.protocol_version
    | _ => none
  | _ => none

end Defs.TransportClient
