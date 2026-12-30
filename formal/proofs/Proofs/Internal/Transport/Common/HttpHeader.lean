/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Proofs.Transport.TransportServer

@[expose] public section

/-!
# Internal spec file for `crates/rmcp/src/transport/common/http_header.rs` (TR01, TR02)

Guarantees about crate-internal functions (`pub(crate)`), kept out of `formal/specs/`, which holds
only the public API (human decision 2026-11-24): TR01 `validate_custom_header` (`patch-23`, hunk
H1) and TR02 `extract_scope_from_header` (`patch-23`, hunk H2) with its failure companion
`extract_scope_from_header_fail`. Definitions used: `Defs.HttpHeader`
(`formal/proofs/Proofs/Defs/HttpHeader.lean`) and `Defs.Text`
(`formal/proofs/Proofs/Defs/Text.lean`). Index of all guarantees: `formal/specs/README.md`.

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| TR01 | `validate_custom_header` | `Err(name)` exactly for `accept`, `mcp-session-id`, `last-event-id` up to ASCII case, else `Ok(())`; `MCP-Protocol-Version` and the SEP-2243 names pass (TRSR-A5). `patch-23`. | none |
| TR02 | `extract_scope_from_header` | `extractScope`: after the first `scope=` anywhere, any ASCII case (TRSR-A3, bug H78), a quoted value up to the next `"` (`None` without one), not unescaped (TRSR-A4, bug H79), else an unquoted value up to `,`, `;` or white space, `None` if empty or absent. `patch-23`. | (U) |
| TR02 | `…` (`_fail`) | Off UTF-8: `undef` (Lean only). | not (U) |

Each row says that the call does not panic and that its result satisfies the guarantee; a `_fail`
row states the outcome when the premise fails. Assumption **(U)**: `ExtModel.IsUtf8` of the `&str`
argument (rule (ii)(a)).

Classification (TRD20): TRSR-A3 is the bug H78, TRSR-A4 the bug H79, and TRSR-A5 (whose
cross-reference TR01's docstring calls "unclassified") a recorded behaviour, not a bug, as is
TRSR-B7 (`formal/docs/FINDINGS.md`); the theorem docstrings were not changed for the classification
(apart from the TRD21 rewordings stated below).

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), `overflow-checks=true`, `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`;
until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).

Each statement was signed off by the spec owner (Hoang Le Truong) on 2026-12-10 (TRD16); the
definitions it names were accepted (TRD17). The statements are byte-identical to the signed-off
drafts (checked mechanically, comments stripped and whitespace normalised). The theorem docstrings
are identical to the signed-off ones except the rewordings forced by the token ban of
`scripts/lean-guard.sh`, accepted by the spec owner (TRD21): in TR01 the bare MCP method name, a
banned token, became "initialization request" or "initialization response" (five places). Each
statement is restated as a theorem `Theorems.<module>.<function>` (`_spec` dropped; `_fail` and
`_eq` companions keep their names), proved by the spec theorem in
`formal/proofs/Proofs/Transport/TransportServer.lean` and followed by the assumptions its proof
depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace
of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged, and appear
in Rust source order (TRD23). In the theorem docstrings, "above" and "below" refer to
`formal/proofs/Proofs/Transport/TransportServer.lean`.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Text Defs.HttpHeader Defs.TransportServer Defs.Tower

namespace rmcp.transport.common.http_header

/-- **Spec theorem for `rmcp::transport::common::http_header::validate_custom_header`** (TR01)

`Err(name)` exactly when the name is `accept`, `mcp-session-id` or `last-event-id` up to ASCII case
(`Defs.HttpHeader.isRejectedCustomHeader`), with the name's text as the error string;
otherwise `Ok(())` (upstream lines 31–45: the `any` over `RESERVED_HEADERS`, lines 20–25, with
`eq_ignore_ascii_case`, lines 32–35; the exception for `MCP-Protocol-Version`, lines 36–41; patched
lines 31–55, hunk H1: the same four names as a local array, the `to_string` in
`prim::header_name_string`, patched lines 91–93). The error string is the `String` whose UTF-8
bytes are the name's text (`HeaderName`'s `Display`). No premise: a rejected name equals an ASCII
name up to ASCII case, so its bytes are ASCII and the `String` exists (the model of `to_owned`
fails only off UTF-8).

Recorded behaviour TRSR-A5: only these three names are rejected; `MCP-Protocol-Version` is reserved
but allowed through (documented, line 29), and the SEP-2243 headers of the same file
(`Mcp-Method`, `Mcp-Name`, the prefix `Mcp-Param-`, lines 8–10) are not reserved, so a custom
header may carry them. Cross-reference (found by reading untranslated code, unclassified; see
TRSR-B7 at TR43): because `MCP-Protocol-Version` passes this check (`apply_custom_headers`,
`common/reqwest/streamable_http_client.rs` lines 62–71, calls this function), a user-set custom
`MCP-Protocol-Version` header is sent unchanged on the initialization requests the worker posts with
the custom headers (`streamable_http_client.rs`): a startup initialization request (lines
1231–1240), the first initialization request after another startup request (the fallback, lines
1620–1652) and the re-initialization after a session-expired 404 (lines 1398–1405, 1145); a later
initialization request from the handler is posted like any request, with the headers computed by
`request_version_headers` (lines 1704–1709, 79–90). After an initialization response the client
passes its custom headers as the `base` of `negotiate_version_headers` (TR43; lines 1158, 1291,
1679–1682), which replaces that entry only when the server's version text is a valid header value
(lines 129–131); otherwise the user's value is kept and sent until a request whose `_meta` carries
a version with a valid header text replaces it (lines 79–90, 1698–1718). On the non-legacy startup
the headers come from `request_version_headers` instead (lines 1239–1248, 1290–1294). Placement:
internal (`pub(crate)`). -/
theorem _root_.Theorems.http_header.validate_custom_header («name» : http.header.name.HeaderName) :
    validate_custom_header «name» ⦃ (result : core.result.Result Unit String) =>
      result = if isRejectedCustomHeader «name».text.val then .Err (textOf «name».text.val)
        else .Ok () ⦄ :=
  rmcp.transport.common.http_header.validate_custom_header_spec «name»

/--
info: 'Theorems.http_header.validate_custom_header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.http_header.validate_custom_header

/-- **Spec theorem for `rmcp::transport::common::http_header::extract_scope_from_header`** (TR02)

For a UTF-8 header (every Rust `&str`), the result is `Defs.HttpHeader.extractScope` of its
text (upstream lines 50–73; patched 60–82, hunk H2, the `str` pattern calls in `prim`, patched lines
95–109): after the first `scope=` in any ASCII case, a quoted value up to the next `"` (no escape
handling; `none` without a closing quote), else an unquoted value up to the first `,`, `;` or
white space (`none` if empty); `none` without `scope=`. Premise (U): `ExtModel.IsUtf8 header.val`
(rule (ii)(a), a `&str` argument; needed: `to_ascii_lowercase` and `to_owned` fail `undef` off
UTF-8, `extract_scope_from_header_fail`).

Recorded behaviour TRSR-A3: the key is found as a plain substring of the lowercased header, the
first occurrence anywhere, so `xscope=a` or `foo_scope=a` before the real parameter yields `a`
(`Bearer xscope=evil, scope=read` gives `evil`), and `realm="see scope=a"` before it yields `a"`,
the realm's closing quote being part of the unquoted value, which runs to the comma (`Bearer
realm="no scope=x", scope="read"` gives `x"`); a first `scope=` with an empty unquoted value gives
`none` even if a later one has a value.
Recorded behaviour TRSR-A4: a quoted value is returned without unescaping (`scope="a\"b"` gives
`a\`), `scope=""` gives `some ""` while an empty unquoted value gives `none`; the value keeps its
case while the key is matched case-insensitively. Placement: internal (`pub(crate)`). -/
theorem
    _root_.Theorems.http_header.extract_scope_from_header
    (header : Str) (h_utf8 : ExtModel.IsUtf8 header.val) :
    extract_scope_from_header header ⦃ (result : Option String) =>
      result = extractScope (textOf header.val) ⦄ :=
  rmcp.transport.common.http_header.extract_scope_from_header_spec header h_utf8

/--
info: 'Theorems.http_header.extract_scope_from_header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.http_header.extract_scope_from_header

/-- **TR02, failure off UTF-8**: for bytes that are not UTF-8 (no Rust `&str`), the call fails
`undef` at `to_ascii_lowercase` (line 51); so premise (U) of `extract_scope_from_header_spec` is
exact. A witnessing input: the byte `0xFF` (witness below). Placement: internal. -/
theorem
    _root_.Theorems.http_header.extract_scope_from_header_fail
    (header : Str) (h : ¬ ExtModel.IsUtf8 header.val) :
    extract_scope_from_header header = fail .undef :=
  rmcp.transport.common.http_header.extract_scope_from_header_fail header h

/--
info: 'Theorems.http_header.extract_scope_from_header_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.http_header.extract_scope_from_header_fail

end rmcp.transport.common.http_header
