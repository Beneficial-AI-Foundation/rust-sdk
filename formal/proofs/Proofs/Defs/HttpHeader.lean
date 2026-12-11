/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Defs.Bytes
public import Proofs.Defs.AuthMetadata
public import Proofs.Defs.Text

@[expose] public section

/-!
# Definitions for the internal `http_header.rs` statements (TR01, TR02) and shared header facts

Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-10 for the specification stage
of the `transport/` cycle (drafter A, round 1 and its fixes; moved here in the round-2 fixes (lead
decision under human decision TRD14, accepted (TRD17)), where its header facts were unified with
drafter B's header definitions (human decision TRD14)). Spec owner: Hoang Le Truong. Signed off by
the spec owner on 2026-12-10 (TRD16). Imported from the `Proofs` root since the sign-off. Used only
by internal statements (TR01, TR02, and through `Defs.Tower` TR13, TR14, proved in
`formal/proofs/Proofs/Transport/TransportServer.lean`; TR43, proved in
`formal/proofs/Proofs/Transport/TransportClient.lean`; restated in
`formal/proofs/Proofs/Internal/Transport/Common/HttpHeader.lean`,
`formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean` and
`formal/proofs/Proofs/Internal/Transport/StreamableHttpClient.lean`), hence a `Proofs` module (human
decision 2026-11-24).

Rust source: `crates/rmcp/src/transport/common/http_header.rs` at upstream `7caec76` (line numbers
below refer to it unless marked "patched") and `http-1.6.0` (the crate version of `PINNED_DEPS` in
`scripts/aeneas-translate.sh`). Written from these sources, not copied from the trusted models.
The two header facts shared by the server and the client statements, the byte test of
`HeaderValue` (`isValidHeaderByte`, named after `http`'s `is_valid_ascii`) and the lowercase key of
`MCP-Protocol-Version` (`protocolVersionKey`), are defined once here.
-/

open Aeneas Aeneas.Std

namespace Defs.HttpHeader

open Defs.Text

/-! ## Shared header facts (TR13, TR14, TR43) -/

/-- **A byte that `http` accepts in a header value**, `is_valid_ascii`
(`http-1.6.0/src/header/value.rs` lines 543–545: `b >= 32 && b < 127 || b == b'\t'`): visible ASCII,
space or tab. It is the byte test of both `HeaderValue::to_str` (lines 248–261, documented at line
235 as "Yields a `&str` slice if the `HeaderValue` only contains visible ASCII chars") and
`HeaderValue::from_str` (lines 105–111, through `try_from_generic`). It accepts the tab (9), so it
is not "visible ASCII" in the strict sense. -/
def isValidHeaderByte (b : U8) : Bool :=
  decide ((32 ≤ b.val ∧ b.val < 127) ∨ b.val = 9)

/-- **The name `MCP-Protocol-Version` as `http` stores it**, lowercased: the text of
`HEADER_MCP_PROTOCOL_VERSION` (`http_header.rs` line 3) as a header-map key (a `&str` key is parsed
case-insensitively into the lowercase name), and the literal of
`HeaderName::from_static("mcp-protocol-version")` (`streamable_http_client.rs` line 130). -/
def protocolVersionKey : List U8 := utf8Bytes "mcp-protocol-version"

/-! ## Reserved custom headers (TR01) -/

/-- **The reserved header names** in the order of `RESERVED_HEADERS` (`http_header.rs` lines
20–25: `"accept"`, `HEADER_SESSION_ID`, `HEADER_MCP_PROTOCOL_VERSION`, `HEADER_LAST_EVENT_ID`,
whose texts are on lines 1–3). -/
def reservedHeaderNames : List String :=
  ["accept", "Mcp-Session-Id", "MCP-Protocol-Version", "Last-Event-Id"]

/-- **The one reserved name that is allowed through**, `HEADER_MCP_PROTOCOL_VERSION`
(`http_header.rs` line 3; the exception of lines 36–41, "the worker injects it post-init",
line 29). -/
def protocolVersionHeaderName : String := "MCP-Protocol-Version"

/-- **A custom header name that `validate_custom_header` rejects**: its text equals one of
`reservedHeaderNames` up to ASCII case (lines 32–35) and is not `MCP-Protocol-Version` up to ASCII
case (lines 36–41). So exactly `accept`, `mcp-session-id` and `last-event-id` in any ASCII case. -/
def isRejectedCustomHeader (l : List U8) : Bool :=
  reservedHeaderNames.any (fun r => eqIgnoreAsciiCase l (utf8Bytes r)) &&
    !eqIgnoreAsciiCase l (utf8Bytes protocolVersionHeaderName)

/-! ## The `scope` parameter of `WWW-Authenticate` (TR02) -/

/-- **The key searched for**, `"scope="` (`http_header.rs` line 52). -/
def scopeKey : List Char := "scope=".toList

/-- **Where the key starts**: the first character index `i` from which the header, with ASCII
letters lowercased (`str::to_ascii_lowercase`, line 51, `alloc/src/str.rs` lines 905–910: the
bytes through `<[u8]>::to_ascii_lowercase`, which maps exactly `A`–`Z`, as `Char.toLower` does),
starts with `scope=`, `none` if there is none (`str::find` with a `&str` pattern, line 54;
`core/src/str/mod.rs` lines 1516–1518, the first match from the left). The match is a plain
substring match, so it may lie inside another parameter's name or value (recorded behaviour
TRSR-A3). -/
def scopeKeyIndex (cs : List Char) : Option Nat :=
  (List.range (cs.length + 1)).find? (fun i => scopeKey.isPrefixOf ((cs.drop i).map Char.toLower))

/-- **A character that ends an unquoted scope value**: `,`, `;` or `White_Space`
(`Defs.AuthMetadata.isUnicodeWhitespace`, `char::is_whitespace`, `core/src/char/methods.rs`
lines 1086–1092) (the closure of line 64). -/
def isScopeEnd (c : Char) : Bool :=
  c == ',' || c == ';' || Defs.AuthMetadata.isUnicodeWhitespace c

/-- **The scope that `extract_scope_from_header` returns** for a header text (lines 50–72): after
the first `scope=` (any ASCII case, `scopeKeyIndex`), the value is read from the original header
(case kept, line 56). A value starting with `"` (`str::strip_prefix`, line 58,
`core/src/str/mod.rs` line 2478) is the text up to the next `"` (`str::find` with a `char`, line
59), with no escape handling, `none` if there is no closing `"` (lines 58–61); otherwise the text
up to the first `,`, `;` or white space or the end, `none` if that is empty (lines 62–68). `none`
if there is no `scope=` (line 72). -/
def extractScope (header : String) : Option String :=
  let cs := header.toList
  match scopeKeyIndex cs with
  | none => none
  | some i =>
    match cs.drop (i + scopeKey.length) with
    | '"' :: rest => (rest.findIdx? (· == '"')).map (fun j => String.ofList (rest.take j))
    | v =>
      let e := (v.findIdx? isScopeEnd).getD v.length
      if 0 < e then some (String.ofList (v.take e)) else none

end Defs.HttpHeader
