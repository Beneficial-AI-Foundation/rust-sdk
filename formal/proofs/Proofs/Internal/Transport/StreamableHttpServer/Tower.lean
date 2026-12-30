/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Proofs.Transport.Tower
public import Proofs.Transport.TowerChecks
public import Proofs.Transport.TowerProtocol
public import Proofs.Transport.TransportServer
public import Proofs.Transport.TransportClient

@[expose] public section

/-!
# Internal spec file for crates/rmcp/src/transport/streamable_http_server/tower.rs

Guarantees about private functions of `tower.rs`, kept out of `formal/specs/`, which holds only the
public API (human decision 2026-11-24): T07 and T08 (`ORIGINAL`, untouched by patches 01 and 23;
line numbers refer to upstream `7caec76`), from the `transport/` cycle TR11–TR14, TR19 and TR20–TR26
in two sections below (patch-23 targets cite upstream and patched lines, the latter those of the
copy with translation patches 01–23; patch 27 moves those after line 266), from the cycle of the
`Host` and `Origin` checks, HV01–HV05 with the companions C1–C6 in a third section (`patch-27`;
decision HVD8) and, from the cycle of the protocol-header checks, PH01–PH11 with the companions
PHC1–PHC6 in a fourth section (`patch-27`; decision PHD24). T07 and T08 are used by
`origin_is_allowed` (TR26); the `StreamableHttpService` is not translated. Index of all guarantees:
`formal/specs/README.md`.

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| TR12 | `split_unquoted` | The pieces of `splitUnquoted`: split at the delimiter outside double quotes, `\` escaping inside them, at least one piece. `patch-23`. | (U), (F) patch-induced |
| TR12 | `…` (`_fail`) | Beyond (F), from `2^59` pieces: some failure. | not (F) |
| TR12a | `split_unquoted_ranges` (patch-only) | The byte ranges of those pieces (`splitUnquotedRanges`). `patch-23`. | (U), (N) |
| TR12a | `…` (`_fail`) | Off UTF-8: some failure. | not (U) |
| TR12b | `unquoted_step` (patch-only) | The quoting step `unquotedStep` of the original closure. `patch-23`. | none |
| TR13 | `accepted_media_types` | The essences `acceptedMediaTypes` of the `Accept` values that are valid header text, in order: empty and non-`type/subtype` essences kept, a value with another byte skipped, an entry with an unacceptable `q` dropped (TRSR-A7). `patch-23`. | (F) `AcceptFits`, clause (1) patch-induced |
| TR13 | `…` (`_fail`) | Beyond clause (1), from `2^59` kept essences, with at most `usize::MAX` values: some failure. | not (F) |
| TR13a | `push_accepted_essences` (patch-only) | `essences` followed by the ranges of the value's kept essences (`acceptedRanges`). `patch-23`. | (U), (N) |
| TR13b | `accepted_essence_range` (patch-only) | The entry's essence range shifted by `start`, `None` with an unacceptable parameter (`essenceRange`). `patch-23`. | (U), (R), (N) |
| TR13c | `parameter_is_acceptable` (patch-only) | Never fails; for UTF-8, `true` without `=`, `false` exactly for a trimmed name `q`/`Q` with a zero weight. `patch-23`. | none |
| TR11 | `quality_is_acceptable` | `false` exactly for `0`, `0.`, `0.0`, `0.00`, `0.000`; any other text acceptable (TRSR-A6). `patch-23`. | none |
| TR14 | `validate_protocol_version_header` | `Ok(())` without the header, or when its first value is valid header text and `allow_unknown` or a known version byte for byte; else `Err` of a 400 with the default head (no `Content-Type`) and the opaque body of the encoding message or of the unsupported-version message with the value echoed (TRSR-A8; TRSR-A9, bug H80). `patch-23`. | (F) |
| TR14 | `…` (`_fail`) | A rejection body over `isize::MAX` bytes: `panic`. | not (F) |
| TR19 | `jsonrpc_http_status` | 200 for a request, response or notification; for an error 400 for -32022, -32021, -32020, 400 for -32602 with malformed `_meta`, 404 for -32601, 200 otherwise (TRSR-A10). `ORIGINAL`. | none |
| HV02 | `forbidden_response` | The response `forbidden` of the converted message. `patch-27`. | caller code; exception (I) |
| HV02 | `…` (`_fail`) | A failing conversion fails the call. `patch-27`. | the failing case |
| TR20 | `normalize_host` | `normalizeHost`: every leading and trailing `[`, then `]`, removed, ASCII `A`–`Z` lowercased (TRSR-B8). `patch-23`. | (U) |
| TR20 | `…` (`_fail`) | Off UTF-8: `undef` (Lean only). | not (U) |
| TR21 | `normalize_authority` | Host `normalizeHost`, port unchanged. `patch-23` (through TR20). | (U) |
| TR21 | `…` (`_fail`) | Off UTF-8: `undef` (Lean only). | not (U) |
| TR22 | `parse_allowed_authority` | `allowedAuthority`: `None` if empty after `trim`; the normalized host and port of `Authority::try_from` if it parses; else the whole trimmed entry as a host without port (TRSR-B9); with the parse of the exact `Authority` model (HVD3; opaque when signed off; bug H82, TRD22, TRD25: in http 1.6.0 an entry whose port is not a `u16`, out of range, empty or not decimal, such as `localhost:99999`, parses with no port). `patch-23`. | (U) |
| TR23 | `host_is_allowed` | `hostIsAllowed`: `true` for an empty list (TRSR-B10), else some entry with the host's string and no port or its port; an entry with a port never admits a host without one (TRSR-B13), an entry without port admits every port (bug H82), a host with a trailing dot is refused by an entry without it (TRD22). `patch-23`. | fits |
| TR24 | `parse_origin_value` | `originValue?`: `None` if empty after `trim`, `Null` for `null` in any ASCII case, else the lowercased scheme, normalized host and port of a URI with scheme and authority, `None` otherwise; path, query and user information ignored (TRSR-B11); for every outcome of the opaque `Uri` parser (bug H82: an entry such as `http://localhost:99999` parses with no port; TRD25). `patch-23`. | none |
| T07 | `default_port` | `"http"`: `Some(80)`; `"https"`: `Some(443)`; else `None` | none |
| T08 | `AllowedPort::matches` | `Any`, `Unspecified`: `true`; `Exact(p)`: (a) | none |
| TR25 | `parse_allowed_origin` | `allowedOrigin?`: an entry ending in `:*` gives port `Any` for a rest without port (trimmed twice, TRSR-B12), `None` otherwise; else `Null`, a tuple with port `Exact` or `Unspecified`, or `None`. Bug H82 for an entry whose port is not a `u16` (TRD25). `patch-23`. | none |
| TR26 | `origin_is_allowed` | `originIsAllowed`: some entry admits the origin (T08 for the port); an empty list admits nothing (TRSR-B14). Bug H82 for an entry whose port is not a `u16` (TRD25). `patch-23`. | fits |
| HV01 | `bad_request_response` | The response `badRequest` of the message. `patch-27`. | (U) |
| HV01 | `…` (`_fail`) | Off UTF-8: `undef` (Lean only). `patch-27`. | not (U) |
| HV03 | `parse_host_header` | `requestHost`: the normalized host, or the 400 of the first failing check. `patch-27`. | none |
| HV05 | `validate_dns_rebinding_headers` | `requestRejection`: `Ok` or the response of the first failing check. `patch-27`. | fits (hosts, origins) |
| HV04 | `validate_origin_header` | `originRejection`: `Ok` or the 403 of the first failing check. `patch-27`. | fits (origins) |
| C1 | HV05 `validate_dns_rebinding_headers_eq_ok_iff` | When a request passes. `patch-27`. | as HV05 |
| C2 | HV04 `validate_origin_header_spec_of_enforced_nil` | An enforced empty list refuses every present `Origin`. `patch-27`. | the case |
| C3 | HV04 `validate_origin_header_spec_of_firstHeaderValue_eq_none` | An absent `Origin` passes. `patch-27`. | the case |
| C4 | HV06, HV05 `validate_dns_rebinding_headers_spec_of_default` | What the default configuration lets pass. `patch-27`. | none |
| C5 | HV11, HV04 `validate_origin_header_spec_of_disable_allowed_origins` | After `disable_allowed_origins` no request is refused for its `Origin`. `patch-27`. | none |
| C6 | HV06, HV08, HV05 `validate_dns_rebinding_headers_spec_of_default_disable_allowed_hosts` | The default configuration after `disable_allowed_hosts` lets every request with a usable host pass. `patch-27`. | none |
| PH09 | `message_has_per_request_protocol_version` | `hasMetaVersion`: a request whose stored `_meta` holds a JSON string under the version key. `patch-27`. | (K) |
| PH08 | `is_legacy_request` | `legacyRequestAnswer`: TR14 with PH09 as `allow_unknown`, PH01 for the handshake request, PH02, then the lifecycle. `patch-27`. | (F), (K), (V), (H) |
| PH10 | `method_not_allowed_response` | `methodNotAllowed`: 405, `allow: POST`, the text "Method Not Allowed". `patch-27`. | none |
| PH05 | `invalid_request_jsonrpc_response` | `jsonRpcBadRequest` of the error -32600 with the id and the converted message. `patch-27`. | caller code; exception (I) |
| PH05 | `…` (`_fail`) | A failing conversion fails the call. `patch-27`. | the failing case |
| PH06 | `invalid_params_jsonrpc_response` | As PH05 with -32602. `patch-27`. | as PH05 |
| PH06 | `…` (`_fail`) | As PH05. `patch-27`. | the failing case |
| PH01 | `validate_header_matches_init_body` | `handshakeHeaderRefusal`: `Ok` without the header or with a text equal to the body version; else -32600. `patch-27`. | (U) |
| PH01 | `…` (`_fail`) | Off UTF-8 and a mismatch: `undef` (Lean only). `patch-27`. | not (U) |
| PH02 | `validate_request_protocol_version_meta` | `metaVersionRefusal`: exempt kinds, the missing keys (-32602), the missing header or the mismatch (-32020). `patch-27`. | (K), (V) |
| PH03 | `validate_required_protocol_header` | `requiredHeaderRefusal`: with the flag, a request other than the handshake without the header gets -32020. `patch-27`. | none |
| PH04 | `validate_required_protocol_meta` | `requiredMetaRefusal`: with the flag, a request other than the handshake and `server/discover` without a `_meta` version gets -32602. `patch-27`. | (K) |
| PH07 | `header_mismatch_jsonrpc_response` | As PH05 with -32020. `patch-27`. | as PH05 |
| PH07 | `…` (`_fail`) | As PH05. `patch-27`. | the failing case |
| PH11 | `validate_standard_headers` | `standardHeadersAnswer`: the gate, the handshake branch exact, the tail relative to the opaque tool-name reader and outcome. `patch-27`. | caller code above the gate on the tail with a tool name; exceptions (I), (P) |
| PH11 | `…` (`_fail`) | The schema closure's failure on the tail fails the call. `patch-27`. | the failing case |
| PHC1 | PH01 `validate_header_matches_init_body_eq_ok_iff` | `Ok` exactly without the header or with a text value equal to the body version. `patch-27`. | none |
| PHC2 | PH03 `validate_required_protocol_header_spec_of_not_required` | Flag off: `Ok`. `patch-27`. | the case |
| PHC3 | PH04 `validate_required_protocol_meta_spec_of_not_required` | Flag off: `Ok`. `patch-27`. | the case |
| PHC4 | PH11 `validate_standard_headers_spec_of_not_required` | Below the gate: `Ok`, the closure never called (O10). `patch-27`. | the case |
| PHC5 | PH08 `is_legacy_request_spec_of_handshake` | Every admitted handshake request is legacy (O13). `patch-27`. | (F), (K), (H) |
| PHC6 | PH11 `validate_standard_headers_eq` | The equation: the closure call shown, for every closure outcome. `patch-27`. | none |

Each row says that the call does not panic and that its result satisfies the guarantee; a `_fail`
row states the outcome when the premise fails. Assumptions of the TR rows: **(U)** `ExtModel.IsUtf8`
of a `&str` argument (rule (ii)(a)); **(F)** a final collection fits (TR12 the `Vec<&str>` of the
pieces; TR13 `AcceptFits`; TR14 the rejection body in `isize::MAX` bytes), the premise of TR12 and
clause (1) of `AcceptFits` induced by patch 23 (TRD12); **(N)** element counts within `usize::MAX`;
**(R)** TR13b, `start ≤ end ≤ value.len()` at char boundaries; **fits** (TR23, TR26) each allowlist
`String` fits a slice (`Defs.Skill.UsizeFits`). Rows in Rust source order. For T07 and T08: schemes
are compared byte for byte (case-sensitive). (a) `true` iff the explicit port, or else T07's
default port of the scheme, is `p`. Used by: `origin_is_allowed` (TR26), the `Origin` check of the
DNS-rebinding protection of `StreamableHttpService` (`allowed_origins` of
`StreamableHttpServerConfig`).

T07 and T08 are statements of the origin-port policy of the DNS-rebinding protection (plan Section
16.2), each restated as a theorem `Theorems.tower.<function>` (with `AllowedPort.` for the method)
proved by the spec theorem in `Proofs/Transport/Tower.lean` and followed by the assumptions its
proof depends on, checked by `#print axioms` under `#guard_msgs`. The statements were signed off by
the spec owner on 2026-11-24 (S24/S25 spec cycle, `STATUS.md` at 9047c72); their signed-off
statements are the ones in this project file.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (widened for
Phase 2, plan Section 15, human decision H1), with `overflow-checks=true` and
`debug-assertions=true` (plan Section 1), so arithmetic overflow panics, which Aeneas models as
failure. Aeneas `nightly-2026.12.24-e70d34e` (until 2026-12-29 `nightly-2026.12.08-0a8562f`, until
2026-12-11 `nightly-2026.11.28-b434e6e`, until 2026-11-29 `nightly-2026.11.24-fb44cb4`, until
2026-11-24 `nightly-2026.08.20-5d08da4`).

Definitions used by T07 and T08: `Defs.Tower`, in module `Proofs.Defs.Tower`
(`formal/proofs/Proofs/Defs/Tower.lean`; the Lean names are unchanged): `defaultPort`, `http`,
`https`. The definitions of the TR sections are named in each section.

External models used by T07 and T08 (S26, `trusted/Rmcp/FunsExternal.lean`): the model of
`<str as PartialEq>::eq` (byte-list equality) and the bytes of the Aeneas `toStr` literals
(`ExtModel.utf8`); T08 also the models of `core.option.Option.or_else` and of `PartialEq` on
`Option<u16>`. The models reached by the TR statements are listed in the module docstrings of
`Proofs/Transport/Transport{Server,Client}.lean` and in `formal/docs/TRUSTED_BASE.md`.

Native-code assumptions: none since the Aeneas upgrade of 2026-11-24, whose `toStr` checks the
length of a literal in the kernel (`trusted/native-axioms.lock` is empty). Until then T07 and T08
reached the two `toStr` assumptions of the scheme literals `"http"` and `"https"` of
`default_port` (lines 1148–1149), the accepted class of plan Section 18 (human decision H2).
Both `#print axioms` lists below changed in that upgrade (native-code assumptions dropped),
re-signed by the spec owner in the batch of 2026-11-24.

Translated since 2026-12-17 (patch 27): HV01–HV11, the two response builders, `parse_host_header`,
`validate_origin_header`, `validate_dns_rebinding_headers`, and the `Default` and five setters of
`StreamableHttpServerConfig`. HV01–HV05 are stated below, HV06–HV11 in
`formal/specs/Specs/Transport/StreamableHttpServer/Tower.lean`. Not translated: every other item of
`tower.rs`, in particular the `StreamableHttpService`, its handlers and the other setters.
Statements here, in Rust source order (TRD23): TR12, TR12a, TR12b, TR13, TR13a, TR13b, TR13c, TR11,
TR14, TR19 (patched lines 64–946), then TR20–TR24, T07 (upstream line 1146, patched 1307), T08
(upstream 1164, patched 1325), TR25, TR26 (patched lines 1225–1372; these patched lines are of the
copy with patches 01–23); then, in a section of their own, HV02, HV01, HV03, HV05, HV04 (upstream
lines 1061–1388, patched 1466–1789 in the copy with patches 01–27) and their companions C1–C6, whose
premises are explained in the module docstring of `formal/proofs/Proofs/Transport/TowerChecks.lean`.
Translated since 2026-12-19 (PH hunks of patch 27): PH01–PH11, the protocol-header checks
`message_has_per_request_protocol_version`, `is_legacy_request`, `method_not_allowed_response`, the
three JSON-RPC error responses, `validate_header_matches_init_body`,
`validate_request_protocol_version_meta`, `validate_required_protocol_header`,
`validate_required_protocol_meta` and `validate_standard_headers`, all private. They are stated in a
fourth section, in Rust source order (upstream lines 469–1059), with their companions PHC1–PHC6,
whose premises, exceptions and recorded behaviours are explained in the module docstring of
`formal/proofs/Proofs/Transport/TowerProtocol.lean`.
-/

open Aeneas Aeneas.Std Result

/-! ## TR11–TR14, TR19: the `Accept` and `MCP-Protocol-Version` checks and the status mapping

Private functions of `tower.rs`, in Rust source order (patched lines): TR12 `split_unquoted` (64),
TR12a `split_unquoted_ranges` (68) and TR12b `unquoted_step` (90), patch-created; TR13
`accepted_media_types` (112) with TR13a `push_accepted_essences` (125), TR13b
`accepted_essence_range` (141) and TR13c `parameter_is_acceptable` (158); TR11
`quality_is_acceptable` (171); TR14 `validate_protocol_version_header` (594); TR19
`jsonrpc_http_status` (946). Definitions used: `Defs.Tower` of
`formal/proofs/Proofs/Defs/TowerHttp.lean`, `Defs.HttpHeader`, `Defs.Text`. The `open`s of the
signed-off draft are scoped to this section.

Classification (TRD20): TRSR-A9 is the bug H80; TRSR-A6, TRSR-A7, TRSR-A8 and TRSR-A10 are recorded
behaviours, not bugs (`formal/docs/FINDINGS.md`); the theorem docstrings keep their signed-off
wording.

Each statement was signed off by the spec owner (Hoang Le Truong) on 2026-12-10 (TRD16); the
definitions it names were accepted (TRD17). The statements are byte-identical to the signed-off
drafts (checked mechanically, comments stripped and whitespace normalised). The theorem docstrings
are reproduced unchanged. Each statement is restated as a theorem `Theorems.<module>.<function>`
(`_spec` dropped; `_fail` and `_eq` companions keep their names), proved by the spec theorem in
`formal/proofs/Proofs/Transport/TransportServer.lean` and followed by the assumptions its proof
depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace
of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged, and appear
in Rust source order (TRD23). In the theorem docstrings, "above" and "below" refer to
`formal/proofs/Proofs/Transport/TransportServer.lean`. -/

section

open Defs (utf8Bytes)
open Defs.Text Defs.HttpHeader Defs.TransportServer Defs.Tower

namespace rmcp.transport.streamable_http_server.tower

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::split_unquoted`** (TR12)

For a UTF-8 value, the items are the pieces of `Defs.Tower.splitUnquoted`: the value split
at every `delimiter` outside double quotes (a backslash inside quotes escapes the next character),
the delimiters removed, always at least one piece, a trailing delimiter giving a trailing empty
piece (upstream lines 59–74, `str::split` with the stateful closure; patched lines 64–66, hunk S1:
the slices of the ranges of TR12a, `prim::slices`, patched lines 200–205, returned as a `Vec`
iterator). Items compared by their bytes (no caller observes their addresses).

Premises: (U) `ExtModel.IsUtf8 value.val` (a `&str` argument, rule (ii)(a); needed: `prim::char_at`
fails off UTF-8); (F) the `Vec<&str>` of the pieces, 16 bytes each, fits in `isize::MAX` bytes
(`ExtModel.collectVec` in `prim::slices`). (F) is a premise induced by patch 23 (human decision
TRD12), unreachable in
practice: it fails only from `2^59` pieces, which needs at least `2^59 − 1` bytes of input (one
delimiter per extra piece), while a `&str` on x86_64 has fewer than `2^57` bytes (virtual addresses
of at most 57 bits); upstream's lazy `split` has no such panic (memory convention above).
`split_unquoted` is called only by the tests (patched line 63); it is the reference for TR12a.
Placement: internal (private). -/
theorem _root_.Theorems.tower.split_unquoted (value : Str) (delimiter : Char)
    (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_fit : 16 * (splitUnquoted delimiter (textOf value.val)).length ≤ ExtModel.maxStringBytes) :
    split_unquoted value delimiter ⦃ (result : alloc.vec.into_iter.IntoIter Str) =>
      (result : alloc.vec.Vec Str).val.map (·.val) =
        (splitUnquoted delimiter (textOf value.val)).map utf8Bytes ⦄ :=
  rmcp.transport.streamable_http_server.tower.split_unquoted_spec value delimiter h_utf8 h_fit

/--
info: 'Theorems.tower.split_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.split_unquoted

/-- **TR12, failure beyond the size bound**: when the pieces would need more than `isize::MAX`
bytes as a `Vec<&str>` (16 bytes per `&str`, so from `2^59` pieces), the call fails: the model of
the patched copy's collection in `prim::slices` (patched lines 200–205, `ExtModel.collectVec`)
panics; so (F) of `split_unquoted_spec` is needed. The premise is induced by patch 23 (TRD12) and
unreachable in practice (at least `2^59 − 1` bytes of input; a `&str` on x86_64 has fewer than
`2^57`). Upstream's lazy `split` (`tower.rs` lines 59–74 at `7caec76`) has no such panic; the
patched Rust panics earlier, every time, at the push that takes the `Vec` of ranges of TR12a to
`2^58 + 1` elements (`alloc/src/raw_vec/mod.rs` line 544; memory convention above). A witnessing
input: the value of `2^59 − 1` commas with the delimiter `,` (`2^59` empty pieces, `16 · 2^59 =
2^63` bytes); it is a Lean `Str` only (at most `usize::MAX` bytes), not a Rust one.

The premise `h_over` alone suffices, the weakest set: (U) follows from it (bytes that are not UTF-8
have the text `""`, one piece, and `16 ≤ isize::MAX`), and no count premise is needed, since a
`Vec` of ranges with more than `usize::MAX` elements makes the Aeneas `Vec::push` of TR12a fail
first (`maximumSizeExceeded`, `Aeneas/Std/Alloc/Vec.lean` lines 166–173), which is also a failure.
The failure is the panic of `ExtModel.collectVec` (`fail .panic`) whenever the pieces number at most
`usize::MAX` (every Rust `&str`, at most `isize::MAX` bytes); the conclusion is stated for every
failure so that no such premise is added. Placement: internal. -/
theorem _root_.Theorems.tower.split_unquoted_fail (value : Str) (delimiter : Char)
    (h_over : ExtModel.maxStringBytes < 16 * (splitUnquoted delimiter (textOf value.val)).length) :
    ∃ e, split_unquoted value delimiter = fail e :=
  rmcp.transport.streamable_http_server.tower.split_unquoted_fail value delimiter h_over

/--
info: 'Theorems.tower.split_unquoted_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.split_unquoted_fail

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::split_unquoted_ranges`**
(TR12a, patch-created)

For a UTF-8 value, the byte ranges of the pieces of `splitUnquoted` in order
(`Defs.Tower.splitUnquotedRanges`; patched lines 68–88: the `while` loop over the chars
with `prim::char_at`, patched lines 191–197, and `unquoted_step`). Premises: (U) as TR12; (N) the
number of pieces is at most `usize::MAX` (the Aeneas `Vec::push`; every Rust `&str` meets it, having
at most `isize::MAX` bytes). Placement: internal (private, patch-created). -/
theorem
    _root_.Theorems.tower.split_unquoted_ranges (value : Str) (delimiter : Char)
    (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_count : (splitUnquoted delimiter (textOf value.val)).length ≤ Usize.max) :
    split_unquoted_ranges value delimiter ⦃ (result : alloc.vec.Vec (Usize × Usize)) =>
      result.val.map (fun r => (r.1.val, r.2.val)) =
        splitUnquotedRanges delimiter (textOf value.val) ⦄ :=
  rmcp.transport.streamable_http_server.tower.split_unquoted_ranges_spec
    value delimiter h_utf8 h_count

/--
info: 'Theorems.tower.split_unquoted_ranges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.split_unquoted_ranges

/-- **TR12a, failure off UTF-8**: for bytes that are not UTF-8 the call fails (`prim::char_at`
panics at an index that is not a char boundary or fails `undef` where no char is encoded), so (U)
is needed. A witnessing input: the byte `0xFF` (witness below). Placement: internal. -/
theorem _root_.Theorems.tower.split_unquoted_ranges_fail (value : Str) (delimiter : Char)
    (h : ¬ ExtModel.IsUtf8 value.val) :
    ∃ e, split_unquoted_ranges value delimiter = fail e :=
  rmcp.transport.streamable_http_server.tower.split_unquoted_ranges_fail value delimiter h

/--
info: 'Theorems.tower.split_unquoted_ranges_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.split_unquoted_ranges_fail

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::unquoted_step`** (TR12b,
patch-created)

The quoting step of the original closure (`Defs.Tower.unquotedStep`; upstream lines
60–73; patched lines 90–105): `(quoted, escaped, split)` after one character. No premise.
Placement: internal (private, patch-created). -/
theorem _root_.Theorems.tower.unquoted_step (quoted escaped : Bool) (character delimiter : Char) :
    unquoted_step quoted escaped character delimiter ⦃ (result : Bool × Bool × Bool) =>
      result = unquotedStep quoted escaped character delimiter ⦄ :=
  rmcp.transport.streamable_http_server.tower.unquoted_step_spec quoted escaped character delimiter

/--
info: 'Theorems.tower.unquoted_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.unquoted_step

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::accepted_media_types`**
(TR13)

The items are the essences `Defs.Tower.acceptedMediaTypes` of the `Accept` values that are
valid header text (every byte `isValidHeaderByte`: visible ASCII, space or tab; `acceptTexts`, in
`get_all` order): each value split at `,` outside quotes, each
entry split at `;` outside quotes, the trimmed first part kept when every further part is an
acceptable parameter (`parameterIsAcceptable`: no `=`, or a name other than `q`/`Q` after trimming,
or a trimmed `q` value other than `0`, `0.`, `0.0`, `0.00`, `0.000`) (upstream lines 76–95; patched
lines 112–123, hunk S2, with TR13a–TR13c and `prim::accept_count`, `prim::accept_value`,
`prim::essence_slices`, patched lines 207–230). Items compared by their bytes. No UTF-8 premise:
`to_str` passes only valid header text, which is ASCII.

Premise (F) `Defs.Tower.AcceptFits headers`: the `Vec<&str>` of the essences fits in
`isize::MAX` bytes, every `Accept` text has fewer than `usize::MAX` bytes and there are at most
`usize::MAX` `Accept` values. Its first clause is induced by patch 23 and unreachable in practice
(human decision TRD12; at least `2^59` kept essences; upstream's lazy chain has no such panic,
memory convention above).

Recorded behaviour TRSR-A7: an empty entry is kept as the empty essence (`a,,b` and `a,` give an
empty item), the essence is neither lowercased nor checked to be `type/subtype` (`text/html foo`
is an item), a parameter without `=` is acceptable, a `q` parameter is recognised after trimming and
in either case (`Q=0` excludes), every `q` parameter of an entry must be acceptable, and an
`Accept` value with a byte outside `isValidHeaderByte` (a control byte other than tab, DEL, or a
byte ≥ 0x80, obs-text) is skipped entirely. Placement:
internal (private). -/
theorem _root_.Theorems.tower.accepted_media_types
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (h_fit : AcceptFits headers) :
    accepted_media_types headers ⦃ (result : alloc.vec.into_iter.IntoIter Str) =>
      (result : alloc.vec.Vec Str).val.map (·.val) =
        (acceptedMediaTypes (acceptTexts headers)).map utf8Bytes ⦄ :=
  rmcp.transport.streamable_http_server.tower.accepted_media_types_spec headers h_fit

/--
info: 'Theorems.tower.accepted_media_types' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.accepted_media_types

/-- **TR13, failure beyond the size bound**: when the essences would need more than `isize::MAX`
bytes as a `Vec<&str>` (from `2^59` kept essences), the call fails: the model of the patched copy's
collection in `prim::essence_slices` (patched lines 219–230, `ExtModel.collectVec`) panics; so the
first clause of (F) is needed. That clause is induced by patch 23 and unreachable in practice
(human decision TRD12); upstream (`tower.rs` lines 59–95 at `7caec76`) collects nothing. The
patched Rust panics earlier, every time: before `prim::essence_slices` runs, a `Vec<(usize, usize)>`
of TR12a (of one value's entries, called at patched line 130, or of one entry's parameters, called
at patched line 143) or the `Vec<(usize, usize, usize)>` of TR13a (patched line 135) reaches
`2^58 + 1` elements, and the push that takes it there requests `16 · 2^59` or `24 · 2^59` bytes,
more than `isize::MAX`: the first for one value of `2^59 − 1` commas, the last for `2^59` empty
values (memory convention above, `AcceptFits`). The conclusion is any failure, not `fail .panic`:
with more than `usize::MAX` kept essences (possible only in Lean) the Aeneas `Vec::push` of TR13a
fails first with `maximumSizeExceeded` (`Aeneas/Std/Alloc/Vec.lean` lines 166–173).

Premises: `h_over` and `h_count`, the count clause (3) of (F). `h_count` is needed: with `2^64`
`Accept` values `prim::accept_count` gives `ExtModel.usize 2^64 = 0`, the loop runs zero times and
the call returns an empty iterator. No length premise is needed (the clause (2) of (F)): every step
of TR12a, TR13a and TR13b on a text of `usize::MAX` bytes either computes what it computes on a
shorter text (all its offsets are at most the text's length) or fails at an Aeneas `Vec::push`,
which is also a failure. A witnessing input: one `Accept` value of `2^59 − 1` commas (`2^59` empty
kept essences), a Lean value only. Placement: internal. -/
theorem _root_.Theorems.tower.accepted_media_types_fail
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (h_count :
      (headers.entries.filter (fun e => decide (e.1.text.val = utf8Bytes "accept"))).length ≤
        Usize.max)
    (h_over : ExtModel.maxStringBytes < 16 * (acceptedMediaTypes (acceptTexts headers)).length) :
    ∃ e, accepted_media_types headers = fail e :=
  rmcp.transport.streamable_http_server.tower.accepted_media_types_fail headers h_count h_over

/--
info: 'Theorems.tower.accepted_media_types_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.accepted_media_types_fail

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::push_accepted_essences`**
(TR13a, patch-created)

For a UTF-8 value, `essences` followed by `(value_index, start, end)` for the byte range of each
kept essence of the value, in order (`Defs.Tower.acceptedRanges`; patched lines 125–139).
Premises: (U) `ExtModel.IsUtf8 value.val` (a `&str` argument); (N) the value has fewer than
`usize::MAX` bytes and the result has at most `usize::MAX` triples (the Aeneas `Vec::push`).
Placement: internal (private, patch-created). -/
theorem
    _root_.Theorems.tower.push_accepted_essences (essences : alloc.vec.Vec (Usize × Usize × Usize))
    (value_index : Usize) (value : Str) (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_len : value.val.length < Usize.max)
    (h_count : essences.val.length + (acceptedRanges (textOf value.val)).length ≤ Usize.max) :
    push_accepted_essences essences value_index value ⦃
      (result : alloc.vec.Vec (Usize × Usize × Usize)) =>
      result.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) =
        essences.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) ++
          (acceptedRanges (textOf value.val)).map (fun r => (value_index.val, r.1, r.2)) ⦄ :=
  rmcp.transport.streamable_http_server.tower.push_accepted_essences_spec
    essences value_index value h_utf8 h_len h_count

/--
info: 'Theorems.tower.push_accepted_essences' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.push_accepted_essences

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::accepted_essence_range`**
(TR13b, patch-created)

For a UTF-8 value and char boundaries `start ≤ end` (the range of one entry), the byte range of the
entry's essence shifted by `start`, `none` if the entry has an unacceptable parameter
(`Defs.Tower.essenceRange`; patched lines 141–156). Premises: (U) as TR13a; (R) `start ≤
end ≤ value.len()` and both are char boundaries (`&value[start..end]`, patched line 142, panics
otherwise); (N) the entry has fewer than `usize::MAX` bytes (the Aeneas `Vec::push`). Placement:
internal (private, patch-created). -/
theorem
    _root_.Theorems.tower.accepted_essence_range (value : Str) (start «end» : Usize)
    (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_range : start.val ≤ «end».val ∧ «end».val ≤ value.val.length)
    (h_boundary : isCharBoundary value.val start.val ∧ isCharBoundary value.val «end».val)
    (h_len : «end».val - start.val < Usize.max) :
    accepted_essence_range value start «end» ⦃ (result : Option (Usize × Usize)) =>
      result.map (fun r => (r.1.val, r.2.val)) =
        (essenceRange (sliceText value.val start.val «end».val)).map
          (fun r => (start.val + r.1, start.val + r.2)) ⦄ :=
  rmcp.transport.streamable_http_server.tower.accepted_essence_range_spec
    value start «end» h_utf8 h_range h_boundary h_len

/--
info: 'Theorems.tower.accepted_essence_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.accepted_essence_range

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::parameter_is_acceptable`**
(TR13c, patch-created)

The call never fails; for a UTF-8 parameter the result is
`Defs.Tower.parameterIsAcceptable` of its text: `true` without `=`, otherwise `false`
exactly when the trimmed name before the first `=` is `q` or `Q` and the trimmed value is
`0`, `0.`, `0.0`, `0.00` or `0.000` (upstream lines 87–92, the `all` closure; patched lines 158–163,
`prim::split_once` and `prim::trim`). No premise; nothing is claimed about the value for bytes
that are not UTF-8. The UTF-8 condition is an implication inside the postcondition, not a premise,
on purpose: the statement then says that the call terminates without panicking on every `Str`,
UTF-8 or not (the `prim` models used here are defined on all bytes), which is stronger than the
same statement with a premise `ExtModel.IsUtf8 parameter.val`, and it gives the value exactly where
a Rust `&str` can occur. Placement: internal (private, patch-created). -/
theorem _root_.Theorems.tower.parameter_is_acceptable (parameter : Str) :
    parameter_is_acceptable parameter ⦃ (result : Bool) =>
      ExtModel.IsUtf8 parameter.val → result = parameterIsAcceptable (textOf parameter.val) ⦄ :=
  rmcp.transport.streamable_http_server.tower.parameter_is_acceptable_spec parameter

/--
info: 'Theorems.tower.parameter_is_acceptable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.parameter_is_acceptable

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::quality_is_acceptable`**
(TR11)

`false` exactly for the weights `0`, `0.`, `0.0`, `0.00`, `0.000`
(`Defs.Tower.qualityIsAcceptable`; upstream lines 101–107; patched 171–177, hunk Q1:
`prim::split_once`, patched lines 240–242, and `!(whole == "0")`). No premise (the bytes are
compared as bytes).

Recorded behaviour TRSR-A6: every other text is acceptable, also a malformed or out-of-range weight
(`0.0000`, `00`, `+0`, `-0`, `0e0`, `.0`, `2`, `abc`), as the comment of lines 97–100 intends ("a
weight that fails that grammar is ignored"). Placement: internal (private; called by TR13c). -/
theorem _root_.Theorems.tower.quality_is_acceptable (quality : Str) :
    quality_is_acceptable quality ⦃ (result : Bool) =>
      result = qualityIsAcceptable quality.val ⦄ :=
  rmcp.transport.streamable_http_server.tower.quality_is_acceptable_spec quality

/--
info: 'Theorems.tower.quality_is_acceptable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.quality_is_acceptable

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::validate_protocol_version_header`** (TR14)

`Ok(())` when there is no `MCP-Protocol-Version` header, or its first value is valid header text
(every byte `isValidHeaderByte`: visible ASCII, space or tab) and
either `allow_unknown` is set or it is one of the five known versions byte for byte; otherwise
`Err` of a `400 Bad Request` response with the default head otherwise (`HTTP/1.1`, no header, in
particular no `Content-Type`; `Defs.Tower.badRequestHead`) and the opaque body
`ExtModel.textBody` of the text "Bad Request: Invalid MCP-Protocol-Version header encoding" for a
value that is not valid header text, or of "Bad Request: Unsupported MCP-Protocol-Version: "
followed by the value for an unknown one (`Defs.Tower.protocolVersionRejection`; upstream lines
434–467; patched 594–624, hunks V1–V3: `prim::get_header`, `prim::static_text_body`,
`prim::text_body`, `prim::unsupported_version_message`, patched lines 252–266). The body is named
only as the value returned (no-content rule, TRD2). The `expect("valid response")` never panics.

Premise (F): a rejection body fits in a Rust `String` (`isize::MAX` bytes; the `format!` of the
unsupported-version text, `ExtModel.growString`); only an unknown version of nearly `isize::MAX`
bytes misses it (`validate_protocol_version_header_fail`).

Recorded behaviour TRSR-A8: a value with a byte outside `isValidHeaderByte` (a control byte other
than tab, DEL, or a byte ≥ 0x80) is rejected even when `allow_unknown` is set (the encoding check
comes first, lines 439–449); only the first value of the header is inspected (a second
`MCP-Protocol-Version` header is ignored); the comparison is exact (no trimming, case-sensitive),
and an empty value is unknown. Recorded behaviour TRSR-A9: the `400` responses carry no
`Content-Type`, and the unsupported-version body echoes the client's header text (any valid header
text, such as HTML markup, also with tabs) verbatim. Placement: internal (private). -/
theorem
    _root_.Theorems.tower.validate_protocol_version_header
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (allow_unknown : Bool)
    (h_fit : ∀ body, protocolVersionRejection headers allow_unknown = some body →
      body.length ≤ ExtModel.maxStringBytes) :
    validate_protocol_version_header headers allow_unknown ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = match protocolVersionRejection headers allow_unknown with
        | none => .Ok ()
        | some body =>
          .Err ({ head := badRequestHead, bodyValue := ExtModel.textBody body } :
            http.response.Response
              (http_body_util.combinators.box_body.BoxBody bytes.bytes.Bytes Never)) ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_protocol_version_header_spec
    headers allow_unknown h_fit

/--
info: 'Theorems.tower.validate_protocol_version_header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_protocol_version_header

/-- **TR14, failure beyond the size bound**: if the rejection body would exceed `isize::MAX` bytes,
the call panics (the "capacity overflow" of the `format!`, `ExtModel.growString`), so (F) is exact.
The bound is shared with Rust (upstream's `format!`, `tower.rs` lines 457–459, has it). A
witnessing input: `allow_unknown = false` and one `MCP-Protocol-Version` value of `2^63 − 47`
bytes `a` (the prefix `unsupportedVersionPrefix` has 47 bytes, so the body has `2^63` bytes), a
Lean value only. Placement: internal. -/
theorem
    _root_.Theorems.tower.validate_protocol_version_header_fail
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (allow_unknown : Bool)
    (body : List U8) (h_body : protocolVersionRejection headers allow_unknown = some body)
    (h_over : ExtModel.maxStringBytes < body.length) :
    validate_protocol_version_header headers allow_unknown = fail .panic :=
  rmcp.transport.streamable_http_server.tower.validate_protocol_version_header_fail
    headers allow_unknown body h_body h_over

/--
info: 'Theorems.tower.validate_protocol_version_header_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_protocol_version_header_fail

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::jsonrpc_http_status`**
(TR19)

The call never fails. The status is 200 for a request, a response or a notification (lines
793–795); for an error, `Defs.Tower.statusOfErrorCode` of its code: 400 for
`UNSUPPORTED_PROTOCOL_VERSION` (-32022), `MISSING_REQUIRED_CLIENT_CAPABILITY` (-32021) and
`HEADER_MISMATCH` (-32020), 400 for `INVALID_PARAMS` (-32602) when `request_meta_malformed`, 404
for `METHOD_NOT_FOUND` (-32601), 200 otherwise (upstream lines 789–805; patched 946–962). No
premise.

Recorded behaviour TRSR-A10: every other JSON-RPC error, such as `INVALID_REQUEST`, `PARSE_ERROR`,
`INTERNAL_ERROR` or `INVALID_PARAMS` with well-formed `_meta`, is sent with status 200, and legacy
requests bypass this mapper (comment of line 796). Placement: internal (private). -/
theorem
    _root_.Theorems.tower.jsonrpc_http_status
    (message : model.JsonRpcMessage model.ServerRequest model.ServerResult
      model.ServerNotification)
    (request_meta_malformed : Bool) :
    jsonrpc_http_status message request_meta_malformed ⦃ (result : http.status.StatusCode) =>
      result.code.val = match message with
        | .Error e => statusOfErrorCode (e.error.code : I32).val request_meta_malformed
        | _ => 200 ⦄ :=
  rmcp.transport.streamable_http_server.tower.jsonrpc_http_status_spec
    message request_meta_malformed

/--
info: 'Theorems.tower.jsonrpc_http_status' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.jsonrpc_http_status

end rmcp.transport.streamable_http_server.tower

end

/-! ## TR20–TR26, T07, T08: the `Host` and `Origin` allowlists

Private functions of `tower.rs`, in Rust source order (patched lines): TR20 `normalize_host` (1225),
TR21 `normalize_authority` (1236), TR22 `parse_allowed_authority` (1243), TR23 `host_is_allowed`
(1257) and TR24 `parse_origin_value` (1287), all `patch-23` (hunks A1–A3, O1–O3); then T07
`default_port` (1307) and T08 `AllowedPort::matches` (1325), both `ORIGINAL` and reached by TR26;
then TR25 `parse_allowed_origin` (1344) and TR26 `origin_is_allowed` (1372), `patch-23`. Definitions
used by TR20–TR26: the allowlist definitions (namespace `Defs.Tower`) of
`formal/proofs/Proofs/Defs/TowerAllowlist.lean`. Provenance of T07 and T08: the module docstring.
Classification (TRD20, TRD22, TRD25): TR22 and TR23, and TR24–TR26 for `allowed_origins`, carry the
bug H82: an allowlist entry whose port is not a `u16` (out of range, empty or not decimal) admits
that host or origin on every port; TRSR-B8–TRSR-B14 and the refusal of a `Host` with a trailing dot
by an entry without the dot are recorded behaviours, not bugs (`formal/docs/FINDINGS.md`); the
theorem docstrings were not changed for the classification (the TRD21 and HVD5 rewordings stated
below have other reasons).

Provenance of TR20–TR26:

Each statement was signed off by the spec owner (Hoang Le Truong) on 2026-12-10 (TRD16); the
definitions it names were accepted (TRD17). The statements are byte-identical to the signed-off
drafts (checked mechanically, comments stripped and whitespace normalised). The theorem docstrings
are identical to the signed-off ones except the rewordings forced by the token ban of
`scripts/lean-guard.sh`, accepted by the spec owner (TRD21: in TR23 the negated verb, "does not"
with a banned token, became "never admits") and, for TR21–TR26, the rewordings for the exact
`Authority` model and for the callers that patch 27 translates, accepted by the spec owner (HVD5).
Each statement is restated as a theorem `Theorems.<module>.<function>` (`_spec` dropped; `_fail` and
`_eq` companions keep their names), proved by the spec theorem in
`formal/proofs/Proofs/Transport/TransportClient.lean` and followed by the assumptions its proof
depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace
of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged, and appear
in Rust source order (TRD23). In the theorem docstrings, "above" and "below" refer to
`formal/proofs/Proofs/Transport/TransportClient.lean`. -/

namespace rmcp.transport.streamable_http_server.tower

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::normalize_host`** (TR20)

For a UTF-8 `host` with text `s`, the result is `Defs.Tower.normalizeHost s`: `s` without its
leading and trailing `[`, then without its leading and trailing `]`, with ASCII `A`–`Z`
lowercased (upstream `tower.rs` lines 1068–1072; patched lines 1225–1228, hunk A1:
`prim::trim_matches(prim::trim_matches(host, '['), ']').to_ascii_lowercase()`). Premise: the UTF-8
premise (rule (ii)(a), the `&str` argument); `normalize_host_fail` shows it exact. The proof needs
the lemma that trimming the one-byte encodings `[`, `]` keeps UTF-8 (TRD11). Internal (private;
called by TR21 and TR24). -/
theorem _root_.Theorems.tower.normalize_host (host : Str) (h_utf8 : ExtModel.IsUtf8 host.val) :
    normalize_host host ⦃ (result : String) =>
      ∀ s : String, host.val = Defs.utf8Bytes s → result = Defs.Tower.normalizeHost s ⦄ :=
  rmcp.transport.streamable_http_server.tower.normalize_host_spec host h_utf8

/--
info: 'Theorems.tower.normalize_host' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.normalize_host

/-- **Failure companion of `normalize_host`** (TR20): off UTF-8 the model of
`to_ascii_lowercase` fails `undef` (trimming ASCII bytes and lowercasing ASCII letters keep the
bytes invalid). No Rust `&str` is in this case (Lean only). A witnessing input: the byte `0xFF`
(witness below). -/
theorem
    _root_.Theorems.tower.normalize_host_fail (host : Str) (h_utf8 : ¬ ExtModel.IsUtf8 host.val) :
    normalize_host host = fail .undef :=
  rmcp.transport.streamable_http_server.tower.normalize_host_fail host h_utf8

/--
info: 'Theorems.tower.normalize_host_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.normalize_host_fail

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::normalize_authority`**
(TR21)

For a UTF-8 `host` with text `s`, the authority with host `normalizeHost s` and the given port
unchanged (upstream lines 1080–1085; patched 1236–1241, reaching the patched TR20). Premise: the
UTF-8 premise; `normalize_authority_fail` shows it exact. Internal (private; called by TR22 and by
`parse_host_header`, HV03). -/
theorem _root_.Theorems.tower.normalize_authority (host : Str) (port : Option U16)
    (h_utf8 : ExtModel.IsUtf8 host.val) :
    normalize_authority host port ⦃ (result : NormalizedAuthority) =>
      ∀ s : String, host.val = Defs.utf8Bytes s →
        result = { host := Defs.Tower.normalizeHost s, port } ⦄ :=
  rmcp.transport.streamable_http_server.tower.normalize_authority_spec host port h_utf8

/--
info: 'Theorems.tower.normalize_authority' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.normalize_authority

/-- **Failure companion of `normalize_authority`** (TR21): `fail undef` off UTF-8, as TR20
(Lean only). A witnessing input: the byte `0xFF` with any port (witness below). -/
theorem _root_.Theorems.tower.normalize_authority_fail (host : Str) (port : Option U16)
    (h_utf8 : ¬ ExtModel.IsUtf8 host.val) :
    normalize_authority host port = fail .undef :=
  rmcp.transport.streamable_http_server.tower.normalize_authority_fail host port h_utf8

/--
info: 'Theorems.tower.normalize_authority_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.normalize_authority_fail

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::parse_allowed_authority`**
(TR22)

For a UTF-8 entry with text `s`, the result is `Defs.Tower.allowedAuthority s` (upstream lines
1087–1098; patched 1243–1255, hunk A2): `None` for an entry that is empty after `trim`; the
normalized host and the port of `Authority::try_from` of the trimmed entry if it parses; else the
whole trimmed entry as a normalized host without port (TRSR-B9). The parse, the host and the port
are those of the exact models `authorityTryFrom`, `authorityHost`, `authorityPortU16` of `http`
1.6.0 (HVD3); when the statement was signed off they were opaque and it held for every outcome
(TRD3, TRD9). For this result the exact `Authority` model is now trusted; before, only this was
assumed of the parser: it returns without a panic, and its answer depends on its argument alone.
Premise: the UTF-8 premise (rule (ii)(a)); it is needed on the fallback path, where the trimmed
entry is lowercased. The proof needs that `trim` keeps UTF-8 (`trimWhitespace_utf8Bytes`,
`Proofs.External.Auth`) and TR21. Internal (private; called by TR23). -/
theorem
    _root_.Theorems.tower.parse_allowed_authority
    (allowed : Str) (h_utf8 : ExtModel.IsUtf8 allowed.val) :
    parse_allowed_authority allowed ⦃ (result : Option NormalizedAuthority) =>
      ∀ s : String, allowed.val = Defs.utf8Bytes s →
        result = Defs.Tower.allowedAuthority s ⦄ :=
  rmcp.transport.streamable_http_server.tower.parse_allowed_authority_spec allowed h_utf8

/--
info: 'Theorems.tower.parse_allowed_authority' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.parse_allowed_authority

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::host_is_allowed`** (TR23)

The result is `Defs.Tower.hostIsAllowed host allowed_hosts`: `true` for an empty list (TRSR-B10);
otherwise `true` exactly when some entry, parsed by TR22 (`allowedAuthority`), has the host's host
string and either no port or the host's port, so an entry with a port never admits a host without
one (TRSR-B13) (upstream lines 1100–1115; patched 1257–1275, hunk A3, the `filter_map(..).any(..)`
folded into one `any`). Every entry is parsed by the exact model of `Authority::try_from` (HVD3;
opaque when the statement was signed off, and it held for every outcome, TRD9). For this result the
exact `Authority` model is now trusted; before, only this was assumed of the parser: it returns
without a panic, and its answer depends on its argument alone. Premise: every entry fits a slice
(`Defs.Skill.UsizeFits`, the bound of the model of `String::deref`; every Rust `String` meets it);
the entries are Lean `String`s, UTF-8 by type, so no UTF-8 premise is needed (TRD11). Internal
(private; called by `validate_dns_rebinding_headers`, HV05). -/
theorem
    _root_.Theorems.tower.host_is_allowed
    (host : NormalizedAuthority) (allowed_hosts : Slice String)
    (h_fits : ∀ e ∈ allowed_hosts.val, Defs.Skill.UsizeFits e) :
    host_is_allowed host allowed_hosts ⦃ (result : Bool) =>
      result = Defs.Tower.hostIsAllowed host allowed_hosts.val ⦄ :=
  rmcp.transport.streamable_http_server.tower.host_is_allowed_spec host allowed_hosts h_fits

/--
info: 'Theorems.tower.host_is_allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.host_is_allowed

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::parse_origin_value`**
(TR24)

The result is `Defs.Tower.originValue? value.val` (upstream lines 1127–1143; patched 1287–1304, hunk
O1): `None` for a value empty after `trim`; `Null` for `null` in any ASCII case; otherwise `None`
unless `Uri::try_from` succeeds and the URI has a scheme and an authority, and then the tuple of the
ASCII-lowercased scheme, the normalized host and the port (TRSR-B11). Holds for every joint outcome
of the opaque URI functions (TRD3, TRD9); the host and the port of the authority are those of the
exact `Authority` model (HVD3). No premise: `trim` and `eq_ignore_ascii_case` are defined on every
`Str`, and the scheme and host that are lowercased are `SliceString`s, UTF-8 by construction (TRD8).
Internal (private; called by TR25 and by `validate_origin_header`, HV04). -/
theorem _root_.Theorems.tower.parse_origin_value (value : Str) :
    parse_origin_value value ⦃ (result : Option NormalizedOrigin) =>
      result = Defs.Tower.originValue? value.val ⦄ :=
  rmcp.transport.streamable_http_server.tower.parse_origin_value_spec value

/--
info: 'Theorems.tower.parse_origin_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.parse_origin_value

end rmcp.transport.streamable_http_server.tower

/-- T07 `default_port`: `some 80` for exactly `"http"`, `some 443` for exactly `"https"`, `none`
otherwise, by exact, case-sensitive byte equality. -/
theorem Theorems.tower.default_port (scheme : Str) :
    rmcp.transport.streamable_http_server.tower.default_port scheme ⦃ (result : Option U16) =>
      result = Defs.Tower.defaultPort scheme.val ⦄ :=
  rmcp.transport.streamable_http_server.tower.default_port_spec scheme

/--
info: 'Theorems.tower.default_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.default_port

/-- T08 `AllowedPort::matches`: `Any` and `Unspecified` match everything; `Exact p` matches
exactly when the explicit port, or else the scheme's default port, is `p`. -/
theorem Theorems.tower.AllowedPort.matches
    (self : rmcp.transport.streamable_http_server.tower.AllowedPort) (scheme : Str)
    (port : Option U16) :
    rmcp.transport.streamable_http_server.tower.AllowedPort.matches self scheme port ⦃
      (result : Bool) =>
      match self with
      | .Any => result = true
      | .Unspecified => result = true
      | .Exact allowed =>
        (result = true ↔ (port <|> Defs.Tower.defaultPort scheme.val) = some allowed) ⦄ :=
  rmcp.transport.streamable_http_server.tower.AllowedPort.matches_spec self scheme port

/--
info: 'Theorems.tower.AllowedPort.matches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.AllowedPort.matches

namespace rmcp.transport.streamable_http_server.tower

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::parse_allowed_origin`**
(TR25)

The result is `Defs.Tower.allowedOrigin? value.val` (upstream lines 1183–1208; patched 1344–1370,
hunk O2): after `trim`, an entry ending in `:*` gives a tuple with port `Any` when the rest is a
tuple without port, and `None` otherwise (also for `null:*` and for a rest with a port); any other
entry gives `Null` for `null`, a tuple with port `Exact` or `Unspecified`, or `None` (TRSR-B12).
Holds for every joint outcome of the opaque URI functions (TRD9); the host and the port of the
authority are those of the exact `Authority` model (HVD3). No premise. Internal (private; called by
TR26 and `warn_on_portless_allowed_origins`, not translated). -/
theorem _root_.Theorems.tower.parse_allowed_origin (value : Str) :
    parse_allowed_origin value ⦃ (result : Option AllowedOrigin) =>
      result = Defs.Tower.allowedOrigin? value.val ⦄ :=
  rmcp.transport.streamable_http_server.tower.parse_allowed_origin_spec value

/--
info: 'Theorems.tower.parse_allowed_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.parse_allowed_origin

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::origin_is_allowed`**
(TR26)

The result is `Defs.Tower.originIsAllowed origin allowed_origins`: `true` exactly when some entry,
parsed by TR25 (`allowedOrigin?` of its bytes), admits the origin: `null` admits `Null`; a tuple
admits a tuple with equal scheme and host strings and a matching port (T08: `Any`, `Unspecified`
every port; `Exact p` the origin's port or else its scheme's default port); an empty list admits
nothing (TRSR-B14; the caller `validate_origin_header`, upstream lines 1357–1363, accepts every
request for an empty list unless `config.validate_empty_origin_allowlist` is set) (upstream lines
1210–1230; patched 1372–1395, hunk O3). Holds for every joint outcome of the opaque URI functions on
the entries (TRD9); the host and the port of their authorities are those of the exact `Authority`
model (HVD3). Premise: every entry fits a slice (`Defs.Skill.UsizeFits`); no UTF-8 premise (the
entries are Lean `String`s, TRD11). Internal (private; called by `validate_origin_header`, HV04). -/
theorem
    _root_.Theorems.tower.origin_is_allowed
    (origin : NormalizedOrigin) (allowed_origins : Slice String)
    (h_fits : ∀ e ∈ allowed_origins.val, Defs.Skill.UsizeFits e) :
    origin_is_allowed origin allowed_origins ⦃ (result : Bool) =>
      result = Defs.Tower.originIsAllowed origin allowed_origins.val ⦄ :=
  rmcp.transport.streamable_http_server.tower.origin_is_allowed_spec origin allowed_origins h_fits

/--
info: 'Theorems.tower.origin_is_allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.origin_is_allowed

end rmcp.transport.streamable_http_server.tower

/-! ## HV01–HV05: the `Host` and `Origin` checks, with the companions C1–C6

Private functions of `tower.rs`, in Rust source order (upstream lines; patched lines of the copy
with translation patches 01–27): HV02 `forbidden_response` (1061–1066; patched 1466–1472), HV01
`bad_request_response` (1303–1311; 1717–1726), HV03 `parse_host_header` (1313–1338; 1728–1748), HV05
`validate_dns_rebinding_headers` (1340–1355; 1750–1763) and HV04 `validate_origin_header`
(1357–1388; 1765–1789). In this section a bare line number is a line of `tower.rs` at upstream
`7caec76`. Linkage: `patch-27` for all five: the statements are about the copy with translation
patch 27, not about the unmodified source. Definitions used: `Defs.Tower` of
`formal/proofs/Proofs/Defs/TowerChecks.lean`, `TowerAllowlist.lean` and `TowerHttp.lean`. The
translated configuration is that of the module docstring, with Charon 0.1.343 (until 2026-12-29
Charon 0.1.338) and translation patches 01–27.

Not covered (HVD1): the async `handle`, which calls HV05 first; allocation failure and capacity
overflow (`formal/docs/TRUSTED_BASE.md`, "Allocation failure"). O1–O13 in the docstrings are the
observations of `formal/trusted/evidence/README.md`, "Observations for the owner (patch 27)"; a key
to them, what the results are relative to, and the premises with their witnesses are in the module
docstring of `formal/proofs/Proofs/Transport/TowerChecks.lean`.

The 13 statements were signed off by the spec owner (Hoang Le Truong) on 2026-12-18 with their
theorem docstrings (decision HVD8; the draft `formal/specs/Drafts/HttpChecks.lean` at `406918c`,
removed at incorporation), which are reproduced unchanged; so was the use of the exception (I) in
HV02. Each is restated as `Theorems.tower.<function>` (`_spec` dropped, the `_fail` companions and
C1–C6 under their full names), proved by the spec theorem in
`formal/proofs/Proofs/Transport/TowerChecks.lean` and followed by the assumptions its proof depends
on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace of the
function (`theorem _root_.Theorems.…`), so that the statement text is unchanged (checked
mechanically). -/

section

open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)
open Defs.Tower

namespace rmcp.transport.streamable_http_server.tower

/-! ### HV02: `forbidden_response` (lines 1061–1066; patched 1466–1472) -/

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::forbidden_response`** (HV02)

The response `forbidden` of the converted message: status 403, `HTTP/1.1`, no header, in particular
no `content-type` (O10), no extension, and the body of the message's bytes (opaque, named only as
the value returned). The `expect("valid response")` (line 1065) never panics.

Premise: caller code (`h_into`: `message.into()` returns `text`; `forbidden_response_fail` is the
failing case; a conversion that does not return is not stated); in HV04 and HV05 the argument is a
`&str` literal, whose conversion returns it. Exception (I), not a premise: a conversion with side
effects outside its argument, or whose result depends on anything else. Linkage `patch-27` (hunk B2;
`prim::text_body` from patch 23). Placement: internal (private). -/
theorem _root_.Theorems.tower.forbidden_response {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (message : T0) (text : String)
    (h_into : coreconvertIntoT0StringInst.into message = ok text) :
    forbidden_response coreconvertIntoT0StringInst message ⦃ (result : ErrorResponse) =>
      result = forbidden (utf8Bytes text) ⦄ :=
  rmcp.transport.streamable_http_server.tower.forbidden_response_spec coreconvertIntoT0StringInst
    message text h_into

/--
info: 'Theorems.tower.forbidden_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.forbidden_response

/-- **Failure companion of `forbidden_response`** (HV02): a failure of the caller's `message.into()`
(line 1064) is the failure of the call. Placement: internal. -/
theorem _root_.Theorems.tower.forbidden_response_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (message : T0) (e : Error)
    (h_into : coreconvertIntoT0StringInst.into message = fail e) :
    forbidden_response coreconvertIntoT0StringInst message = fail e :=
  rmcp.transport.streamable_http_server.tower.forbidden_response_fail coreconvertIntoT0StringInst
    message e h_into

/--
info: 'Theorems.tower.forbidden_response_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.forbidden_response_fail

/-! ### HV01: `bad_request_response` (lines 1303–1311; patched 1717–1726) -/

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::bad_request_response`**
(HV01)

The response `badRequest` of the message: status 400, `HTTP/1.1`, the one header `content-type:
text/plain; charset=utf-8` (O10), no extension, and the body of the message's bytes (opaque, named
only as the value returned). The `expect` (line 1310) never panics.

Premise (U): the message is UTF-8 (every `&str` is); `bad_request_response_fail` shows it exact.
Stated exception `MaxSizeReached` (HVD2): `Builder::header` is modelled without it; it cannot occur
for one header on an empty map. Linkage `patch-27` (hunk B1; `prim::text_body` from patch 23).
Placement: internal (private). -/
theorem _root_.Theorems.tower.bad_request_response
    (message : Str) (h_utf8 : ExtModel.IsUtf8 message.val) :
    bad_request_response message ⦃ (result : ErrorResponse) =>
      result = badRequest message.val ⦄ :=
  rmcp.transport.streamable_http_server.tower.bad_request_response_spec message h_utf8

/--
info: 'Theorems.tower.bad_request_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.bad_request_response

/-- **Failure companion of `bad_request_response`** (HV01): off UTF-8 the model of `str::to_owned`
(line 1304, `to_string`; patched 1719) fails with `undef`. Lean only: no Rust `&str` is such a
value. Placement: internal. -/
theorem _root_.Theorems.tower.bad_request_response_fail
    (message : Str) (h_utf8 : ¬ ExtModel.IsUtf8 message.val) :
    bad_request_response message = fail .undef :=
  rmcp.transport.streamable_http_server.tower.bad_request_response_fail message h_utf8

/--
info: 'Theorems.tower.bad_request_response_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.bad_request_response_fail

/-! ### HV03: `parse_host_header` (lines 1313–1338; patched 1728–1748) -/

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
theorem _root_.Theorems.tower.parse_host_header (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    parse_host_header uri headers ⦃
      (result : core.result.Result NormalizedAuthority ErrorResponse) =>
      result =
        match requestHost uri headers with
        | .ok host => .Ok host
        | .error r => .Err r.response ⦄ :=
  rmcp.transport.streamable_http_server.tower.parse_host_header_spec uri headers

/--
info: 'Theorems.tower.parse_host_header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.parse_host_header

/-! ### HV05: `validate_dns_rebinding_headers` (lines 1340–1355; patched 1750–1763) -/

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
theorem _root_.Theorems.tower.validate_dns_rebinding_headers (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_hosts : ∀ e ∈ config.allowed_hosts.val, UsizeFits e)
    (h_origins : ∀ e ∈ config.allowed_origins.val, UsizeFits e) :
    validate_dns_rebinding_headers uri headers config ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = checkResult (requestRejection uri headers config) ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_dns_rebinding_headers_spec uri headers config
    h_hosts h_origins

/--
info: 'Theorems.tower.validate_dns_rebinding_headers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_dns_rebinding_headers

/-! ### HV04: `validate_origin_header` (lines 1357–1388; patched 1765–1789) -/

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
theorem _root_.Theorems.tower.validate_origin_header
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_origins : ∀ e ∈ config.allowed_origins.val, UsizeFits e) :
    validate_origin_header headers config ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = checkResult (originRejection headers config) ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_origin_header_spec headers config h_origins

/--
info: 'Theorems.tower.validate_origin_header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_origin_header

/-! ### Companions (C1–C6)

Apart from the eleven targets; all internal, all six kept by the spec owner (decision HVD8). C1
follows from HV05 alone and C2 from HV04. C3 follows from HV04 except that it needs no size premise.
C4 follows from HV06 and HV05 with a computation of the exact `Authority` model on the three default
entries; C5 from HV11 and HV04; C6 from HV06, HV08 and HV05. -/

/-- **C1: when a request passes** (from HV05). The answer is `Ok(())` exactly when the request has a
host (`requestHost`) that passes the `Host` allowlist and, if the `Origin` is checked, its first
value, if there is one, is header text and denotes an origin that passes the `Origin` allowlist.
Premises and relativity as HV05. Linkage `patch-27`, as HV05. -/
theorem _root_.Theorems.tower.validate_dns_rebinding_headers_eq_ok_iff (uri : http.uri.Uri)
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
            originIsAllowed origin config.allowed_origins.val = true) :=
  rmcp.transport.streamable_http_server.tower.validate_dns_rebinding_headers_eq_ok_iff uri headers
    config h_hosts h_origins

/--
info: 'Theorems.tower.validate_dns_rebinding_headers_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_dns_rebinding_headers_eq_ok_iff

/-- **C2: an enforced empty list refuses every present `Origin`** (from HV04): with the flag set
(HV10) and no entry, this check refuses a request with an `Origin` header, `null` included, with a
403 whose text depends on the value only (lines 1361–1386). The documented purpose of
`enforce_origin_validation` (lines 268–269). No size premise: there is no entry. Linkage `patch-27`,
as HV04. -/
theorem _root_.Theorems.tower.validate_origin_header_spec_of_enforced_nil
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
        else .originEncoding)) ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_origin_header_spec_of_enforced_nil headers
    config v h_flag h_nil h_origin

/--
info: 'Theorems.tower.validate_origin_header_spec_of_enforced_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_origin_header_spec_of_enforced_nil

/-- **C3: an absent `Origin` always passes this check**, for every configuration, also with the flag
set (lines 1364–1366, O4; the field's documentation, line 257: "missing-`Origin` requests still
pass"). No size premise: no entry is read. Linkage `patch-27`, as HV04. -/
theorem _root_.Theorems.tower.validate_origin_header_spec_of_firstHeaderValue_eq_none
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_origin : firstHeaderValue headers (utf8Bytes "origin") = none) :
    validate_origin_header headers config ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_origin_header_spec_of_firstHeaderValue_eq_none
    headers config h_origin

/--
info: 'Theorems.tower.validate_origin_header_spec_of_firstHeaderValue_eq_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_origin_header_spec_of_firstHeaderValue_eq_none

/-- **C4: what the default configuration lets pass** (HV06, then HV05): exactly the requests whose
host is `localhost`, `127.0.0.1` or `::1`, as text after normalization, on every port (O6, O7, O8)
and with every `Origin` (O4); another host gets the 403 of the `Host` allowlist, a request without a
usable host its 400. No premise; for the host from the URI, relative as HV03. Linkage `patch-27`, as
HV05. -/
theorem _root_.Theorems.tower.validate_dns_rebinding_headers_spec_of_default (uri : http.uri.Uri)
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
          else .Err Rejection.hostNotAllowed.response ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_dns_rebinding_headers_spec_of_default uri
    headers

/--
info: 'Theorems.tower.validate_dns_rebinding_headers_spec_of_default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_dns_rebinding_headers_spec_of_default

/-- **C5: after `disable_allowed_origins` no request is refused for its `Origin`** (HV11, then
HV04), whatever the configuration before, also after `enforce_origin_validation` (lines 380–384
and 1361–1363; O4). No size premise: no entry is left. Linkage `patch-27`, as HV04. -/
theorem _root_.Theorems.tower.validate_origin_header_spec_of_disable_allowed_origins
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) :
    (do
      let config' ← StreamableHttpServerConfig.disable_allowed_origins config
      validate_origin_header headers config') ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_origin_header_spec_of_disable_allowed_origins
    headers config

/--
info: 'Theorems.tower.validate_origin_header_spec_of_disable_allowed_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_origin_header_spec_of_disable_allowed_origins

/-- **C6: the default configuration after `disable_allowed_hosts`** (HV06, then HV08 and HV05):
every request with a usable host passes, with every `Origin`; a request without one still gets its
400 (lines 363–366 and 1340–1363; O3 with O4, a departure from the MCP specification, see HV06). No
premise; for the host from the URI, relative as HV03. Linkage `patch-27`, as HV05. -/
theorem _root_.Theorems.tower.validate_dns_rebinding_headers_spec_of_default_disable_allowed_hosts
    (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    (do
      let config ← StreamableHttpServerConfig.Insts.CoreDefaultDefault.default
      let config' ← StreamableHttpServerConfig.disable_allowed_hosts config
      validate_dns_rebinding_headers uri headers config') ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result =
        match requestHost uri headers with
        | .error r => .Err r.response
        | .ok _ => .Ok () ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_dns_rebinding_headers_spec_of_default_disable_allowed_hosts
    uri headers

/--
info: 'Theorems.tower.validate_dns_rebinding_headers_spec_of_default_disable_allowed_hosts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_dns_rebinding_headers_spec_of_default_disable_allowed_hosts

end rmcp.transport.streamable_http_server.tower

end

/-! ## PH01–PH11: the protocol-header checks, with the companions PHC1–PHC6

Private functions of `tower.rs`, in Rust source order (upstream lines; patched lines of the copy
with translation patches 01–27): PH09 `message_has_per_request_protocol_version` (469–476; patched
837–844), PH08 `is_legacy_request` (531–588; 899–948), PH10 `method_not_allowed_response` (590–596;
968–975), PH05 `invalid_request_jsonrpc_response` (613–624; 992–1003), PH06
`invalid_params_jsonrpc_response` (626–637; 1005–1016), PH01 `validate_header_matches_init_body`
(640–669; 1029–1056), PH02 `validate_request_protocol_version_meta` (671–720; 1058–1109), PH03
`validate_required_protocol_header` (728–752; 1117–1143), PH04 `validate_required_protocol_meta`
(761–785; 1152–1177), PH07 `header_mismatch_jsonrpc_response` (968–979; 1360–1371) and PH11
`validate_standard_headers` (990–1059; 1438–1464). In this section a bare line number is a line of
`tower.rs` at upstream `7caec76`. Linkage: `patch-27` for all eleven: the statements are about the
copy with translation patch 27, not about the unmodified source. Definitions used: `Defs.Tower` of
`formal/proofs/Proofs/Defs/TowerProtocol.lean`, `TowerChecks.lean` and `TowerHttp.lean`. The
translated configuration is that of the module docstring, with Charon 0.1.343 (until 2026-12-29
Charon 0.1.338) and translation patches 01–27.

Not covered (PHD1): the async handlers that call these checks, and
`mcp_headers::validate_request_headers` behind the opaque outcome of PH11; allocation failure and
capacity overflow (`formal/docs/TRUSTED_BASE.md`, "Allocation failure"). O1–O22 in the docstrings
are the observations of `formal/trusted/evidence/README.md`, "Observations for the owner (PH hunks
of patch 27)"; a key to them, what the results are relative to, and the premises with their
witnesses are in the module docstring of `formal/proofs/Proofs/Transport/TowerProtocol.lean`.

Classification (PHD13, PHD28): O1 is the bug H97, O9 with O10 the bug H98 and O12 the bug H99 (low
severity); the other observations are recorded behaviours (`formal/docs/FINDINGS.md`); the theorem
docstrings keep their signed-off wording.

The 22 statements were signed off by the spec owner (Hoang Le Truong) on 2026-12-20 with their
theorem docstrings (decision PHD24; the draft `formal/specs/Drafts/ProtocolHeaders.lean` at
`a9cb224`, removed at incorporation), which are reproduced unchanged. Each is restated as
`Theorems.tower.<function>` (`_spec` dropped, the `_fail` companions and PHC1–PHC6 under their full
names), proved by the spec theorem in `formal/proofs/Proofs/Transport/TowerProtocol.lean` and
followed by the assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`.
The restatements stay in the namespace of the function (`theorem _root_.Theorems.…`), so that the
statement text is unchanged (checked mechanically). -/

section

open Defs (utf8Bytes)
open Defs.Meta (JsonObject)
open Defs.Tower

namespace rmcp.transport.streamable_http_server.tower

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
theorem _root_.Theorems.tower.message_has_per_request_protocol_version (message : ClientMessage)
    (h_keys : MetaKeysFit message) :
    message_has_per_request_protocol_version message ⦃ (result : Bool) =>
      result = hasMetaVersion message ⦄ :=
  rmcp.transport.streamable_http_server.tower.message_has_per_request_protocol_version_spec message
    h_keys

/--
info: 'Theorems.tower.message_has_per_request_protocol_version' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.message_has_per_request_protocol_version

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
theorem _root_.Theorems.tower.is_legacy_request (message : Option ClientMessage)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (h_fit : ∀ body, protocolVersionRejection headers (message.any hasMetaVersion) = some body →
      body.length ≤ ExtModel.maxStringBytes)
    (h_keys : ∀ m, message = some m → MetaKeysFit m)
    (h_version : ∀ m, message = some m → MetaVersionFits m)
    (h_handshake : ∀ m, message = some m → HandshakeVersionFits m) :
    is_legacy_request message headers ⦃ (result : core.result.Result Bool ErrorResponse) =>
      result = legacyRequestAnswer message headers ⦄ :=
  rmcp.transport.streamable_http_server.tower.is_legacy_request_spec message headers h_fit h_keys
    h_version h_handshake

/--
info: 'Theorems.tower.is_legacy_request' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.is_legacy_request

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
theorem _root_.Theorems.tower.method_not_allowed_response :
    method_not_allowed_response ⦃ (result : ErrorResponse) => result = methodNotAllowed ⦄ :=
  rmcp.transport.streamable_http_server.tower.method_not_allowed_response_spec

/--
info: 'Theorems.tower.method_not_allowed_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.method_not_allowed_response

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
theorem _root_.Theorems.tower.invalid_request_jsonrpc_response {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (msg : alloc.borrow.Cow Str String)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = ok msg) :
    invalid_request_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message ⦃
      (result : ErrorResponse) =>
      result = jsonRpcBadRequest (jsonRpcError (-32600)#i32 id msg) ⦄ :=
  rmcp.transport.streamable_http_server.tower.invalid_request_jsonrpc_response_spec
    coreconvertIntoT0CowStaticStrStringInst id message msg h_into

/--
info: 'Theorems.tower.invalid_request_jsonrpc_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.invalid_request_jsonrpc_response

/-- **Failure companion of `invalid_request_jsonrpc_response`** (PH05): a failure of the caller's
`message.into()` (inside `ErrorData::new`, `model.rs` line 679) is the failure of the call.
Placement: internal. -/
theorem _root_.Theorems.tower.invalid_request_jsonrpc_response_fail {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (e : Error)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = fail e) :
    invalid_request_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message =
      fail e :=
  rmcp.transport.streamable_http_server.tower.invalid_request_jsonrpc_response_fail
    coreconvertIntoT0CowStaticStrStringInst id message e h_into

/--
info: 'Theorems.tower.invalid_request_jsonrpc_response_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.invalid_request_jsonrpc_response_fail

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::invalid_params_jsonrpc_response`** (PH06)

As PH05 with the code -32602 (`INVALID_PARAMS`): the 400 response `jsonRpcBadRequest` of the error
with that code, the id and the converted message. Premise, exceptions and the failing case as PH05.
Linkage `patch-27` (hunk J). Placement: internal (private; called by PH02, PH04). -/
theorem _root_.Theorems.tower.invalid_params_jsonrpc_response {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (msg : alloc.borrow.Cow Str String)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = ok msg) :
    invalid_params_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message ⦃
      (result : ErrorResponse) =>
      result = jsonRpcBadRequest (jsonRpcError (-32602)#i32 id msg) ⦄ :=
  rmcp.transport.streamable_http_server.tower.invalid_params_jsonrpc_response_spec
    coreconvertIntoT0CowStaticStrStringInst id message msg h_into

/--
info: 'Theorems.tower.invalid_params_jsonrpc_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.invalid_params_jsonrpc_response

/-- **Failure companion of `invalid_params_jsonrpc_response`** (PH06): as PH05. Placement:
internal. -/
theorem _root_.Theorems.tower.invalid_params_jsonrpc_response_fail {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (e : Error)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = fail e) :
    invalid_params_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message =
      fail e :=
  rmcp.transport.streamable_http_server.tower.invalid_params_jsonrpc_response_fail
    coreconvertIntoT0CowStaticStrStringInst id message e h_into

/--
info: 'Theorems.tower.invalid_params_jsonrpc_response_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.invalid_params_jsonrpc_response_fail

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
theorem _root_.Theorems.tower.validate_header_matches_init_body
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (body_version : Str)
    (request_id : Option model.NumberOrString) (h_utf8 : ExtModel.IsUtf8 body_version.val) :
    validate_header_matches_init_body headers body_version request_id ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result =
        protocolCheckResult (handshakeHeaderRefusal headers body_version.val request_id) ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_header_matches_init_body_spec headers
    body_version request_id h_utf8

/--
info: 'Theorems.tower.validate_header_matches_init_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_header_matches_init_body

/-- **Failure companion of `validate_header_matches_init_body`** (PH01): off UTF-8, a header text
that differs from the body version makes the model of `str::to_owned` (patched
`prim::init_mismatch_message`, line 416) fail with `undef`. Lean only: no Rust `&str` is such a
value. Placement: internal. -/
theorem _root_.Theorems.tower.validate_header_matches_init_body_fail
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (body_version : Str)
    (request_id : Option model.NumberOrString) (v : http.header.value.HeaderValue)
    (h_first : firstHeaderValue headers Defs.HttpHeader.protocolVersionKey = some v)
    (h_text : isHeaderText v = true) (h_ne : v.inner.data.val ≠ body_version.val)
    (h_utf8 : ¬ ExtModel.IsUtf8 body_version.val) :
    validate_header_matches_init_body headers body_version request_id = fail .undef :=
  rmcp.transport.streamable_http_server.tower.validate_header_matches_init_body_fail headers
    body_version request_id v h_first h_text h_ne h_utf8

/--
info: 'Theorems.tower.validate_header_matches_init_body_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_header_matches_init_body_fail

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
theorem _root_.Theorems.tower.validate_request_protocol_version_meta
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (h_keys : MetaKeysFit message) (h_version : MetaVersionFits message) :
    validate_request_protocol_version_meta headers message ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = protocolCheckResult (metaVersionRefusal headers message) ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_request_protocol_version_meta_spec headers
    message h_keys h_version

/--
info: 'Theorems.tower.validate_request_protocol_version_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_request_protocol_version_meta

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
theorem _root_.Theorems.tower.validate_required_protocol_header
    (config : StreamableHttpServerConfig)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage) :
    validate_required_protocol_header config headers message ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = protocolCheckResult (requiredHeaderRefusal config headers message) ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_required_protocol_header_spec config headers
    message

/--
info: 'Theorems.tower.validate_required_protocol_header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_required_protocol_header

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
theorem _root_.Theorems.tower.validate_required_protocol_meta (config : StreamableHttpServerConfig)
    (message : ClientMessage) (h_keys : MetaKeysFit message) :
    validate_required_protocol_meta config message ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = protocolCheckResult (requiredMetaRefusal config message) ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_required_protocol_meta_spec config message
    h_keys

/--
info: 'Theorems.tower.validate_required_protocol_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_required_protocol_meta

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::tower::header_mismatch_jsonrpc_response`** (PH07)

As PH05 with the code -32020 (`HEADER_MISMATCH`): the 400 response `jsonRpcBadRequest` of the
error with that code, the id and the converted message. Premise, exceptions and the failing case as
PH05. Linkage `patch-27` (hunk J). Placement: internal (private; called by PH02, PH03, PH11). -/
theorem _root_.Theorems.tower.header_mismatch_jsonrpc_response {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (msg : alloc.borrow.Cow Str String)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = ok msg) :
    header_mismatch_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message ⦃
      (result : ErrorResponse) =>
      result = jsonRpcBadRequest (jsonRpcError (-32020)#i32 id msg) ⦄ :=
  rmcp.transport.streamable_http_server.tower.header_mismatch_jsonrpc_response_spec
    coreconvertIntoT0CowStaticStrStringInst id message msg h_into

/--
info: 'Theorems.tower.header_mismatch_jsonrpc_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.header_mismatch_jsonrpc_response

/-- **Failure companion of `header_mismatch_jsonrpc_response`** (PH07): as PH05. Placement:
internal. -/
theorem _root_.Theorems.tower.header_mismatch_jsonrpc_response_fail {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    (id : Option model.NumberOrString) (message : T0) (e : Error)
    (h_into : coreconvertIntoT0CowStaticStrStringInst.into message = fail e) :
    header_mismatch_jsonrpc_response coreconvertIntoT0CowStaticStrStringInst id message =
      fail e :=
  rmcp.transport.streamable_http_server.tower.header_mismatch_jsonrpc_response_fail
    coreconvertIntoT0CowStaticStrStringInst id message e h_into

/--
info: 'Theorems.tower.header_mismatch_jsonrpc_response_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.header_mismatch_jsonrpc_response_fail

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
theorem _root_.Theorems.tower.validate_standard_headers {T0 : Type}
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
        ((ExtModel.toolsCallName message).bind fun _ => schema.map (·.data)) ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_standard_headers_spec
    coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst headers message tool_schema schema
    h_schema

/--
info: 'Theorems.tower.validate_standard_headers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_standard_headers

/-- **Failure companion of `validate_standard_headers`** (PH11): above the gate, on the tail, with
a tool name, a failure of the closure's call on that name is the failure of the call (hunk T,
`prim::body_headers_check`). Placement: internal.

Witnesses of the premises: `h_gate`, the header `2026-07-28`; `h_tail`, a notification or a
request other than the handshake request; `h_call`, a closure that panics. `h_name` has no Lean
witness, as `ExtModel.toolsCallName` is opaque; in Rust a `tools/call` request or notification
whose `params.name` is text meets it (lines 1047–1054; `ph_standard_headers`). A case premise
allowed by the PHD20 clause of the rule "Protocol-header values" (`formal/docs/TRUSTED_BASE.md`).
-/
theorem _root_.Theorems.tower.validate_standard_headers_fail {T0 : Type}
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
      headers message tool_schema = fail e :=
  rmcp.transport.streamable_http_server.tower.validate_standard_headers_fail
    coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst headers message tool_schema
    toolName e h_gate h_tail h_name h_call

/--
info: 'Theorems.tower.validate_standard_headers_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_standard_headers_fail

/-- **PHC1: when PH01 passes**: `Ok(())` exactly when there is no `MCP-Protocol-Version` header or
its first value is header text equal to the body version byte for byte (lines 645–668). The doc
comment's "Absent header is allowed" (line 639). No premise; proved from the model: an absent first
value passes and a value that is not header text is refused before the body version is read (lines
645–653), a text one passes exactly when it equals the body version (line 654; off UTF-8 a mismatch
fails, `validate_header_matches_init_body_fail`, which is not `Ok` either).
Linkage `patch-27`, as PH01. -/
theorem _root_.Theorems.tower.validate_header_matches_init_body_eq_ok_iff
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (body_version : Str)
    (request_id : Option model.NumberOrString) :
    validate_header_matches_init_body headers body_version request_id = ok (.Ok ()) ↔
      ∀ v, firstHeaderValue headers Defs.HttpHeader.protocolVersionKey = some v →
        isHeaderText v = true ∧ v.inner.data.val = body_version.val :=
  rmcp.transport.streamable_http_server.tower.validate_header_matches_init_body_eq_ok_iff headers
    body_version request_id

/--
info: 'Theorems.tower.validate_header_matches_init_body_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_header_matches_init_body_eq_ok_iff

/-- **PHC2: PH03 does nothing with the flag off** (lines 733–735; the default configuration, HV06):
`Ok(())` for every header map and message. Linkage `patch-27`, as PH03. -/
theorem _root_.Theorems.tower.validate_required_protocol_header_spec_of_not_required
    (config : StreamableHttpServerConfig)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (h_flag : config.stateless_protocol_metadata_required = false) :
    validate_required_protocol_header config headers message ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_required_protocol_header_spec_of_not_required
    config headers message h_flag

/--
info: 'Theorems.tower.validate_required_protocol_header_spec_of_not_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_required_protocol_header_spec_of_not_required

/-- **PHC3: PH04 does nothing with the flag off** (lines 765–767): `Ok(())` for every message; no
premise, as no `_meta` is read. Linkage `patch-27`, as PH04. -/
theorem _root_.Theorems.tower.validate_required_protocol_meta_spec_of_not_required
    (config : StreamableHttpServerConfig)
    (message : ClientMessage) (h_flag : config.stateless_protocol_metadata_required = false) :
    validate_required_protocol_meta config message ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_required_protocol_meta_spec_of_not_required
    config message h_flag

/--
info: 'Theorems.tower.validate_required_protocol_meta_spec_of_not_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_required_protocol_meta_spec_of_not_required

/-- **PHC4: PH11 checks nothing below the gate** (lines 995–1001; O10, with O9 and O1): unless the
first `MCP-Protocol-Version` value is header text from 2026-07-28 on as text, `Ok(())` for every
message and every closure, which is not called (no premise about it). (O9: only the first value
is read.) Follows from PH11 (its premise is vacuous here); kept as the direct statement of O10.
Linkage `patch-27`, as PH11. -/
theorem _root_.Theorems.tower.validate_standard_headers_spec_of_not_required {T0 : Type}
    (coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst :
      core.ops.function.Fn T0 Str (Option (alloc.rcs.arc.Arc JsonObject)))
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (tool_schema : T0) (h_gate : standardHeadersRequired headers = false) :
    validate_standard_headers coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst
      headers message tool_schema ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ :=
  rmcp.transport.streamable_http_server.tower.validate_standard_headers_spec_of_not_required
    coreopsfunctionFnT0TupleShared0StrOptionArcMapStringValueInst headers message tool_schema h_gate

/--
info: 'Theorems.tower.validate_standard_headers_spec_of_not_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_standard_headers_spec_of_not_required

/-- **PHC5: every admitted handshake request is legacy** (from PH08; lines 554–560; O13): for a
handshake request, an `Ok` answer is `Ok(true)`, whatever its body, `_meta` or header version.
Premises (F), (K) and (H) as PH08; (V) is not needed, as PH02 passes the handshake request at its
first check (lines 675–680) and the lifecycle is not reached. Linkage `patch-27`, as PH08. -/
theorem _root_.Theorems.tower.is_legacy_request_spec_of_handshake
    (jrr : model.JsonRpcRequest model.ClientRequest)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (h_handshake_request : isHandshakeRequest jrr.request = true)
    (h_fit : ∀ body,
      protocolVersionRejection headers (hasMetaVersion (.Request jrr)) = some body →
        body.length ≤ ExtModel.maxStringBytes)
    (h_keys : MetaKeysFit (.Request jrr)) (h_handshake : HandshakeVersionFits (.Request jrr)) :
    is_legacy_request (some (.Request jrr)) headers ⦃
      (result : core.result.Result Bool ErrorResponse) => ∀ b, result = .Ok b → b = true ⦄ :=
  rmcp.transport.streamable_http_server.tower.is_legacy_request_spec_of_handshake jrr headers
    h_handshake_request h_fit h_keys h_handshake

/--
info: 'Theorems.tower.is_legacy_request_spec_of_handshake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.is_legacy_request_spec_of_handshake

/-- **PHC6: the equation of `validate_standard_headers`** (PH11, lines 990–1059; patched 1438–1464
with `prim::body_headers_check`, hunk T): below the gate or off the tail, `ok` of the answer for no
schema; above the gate on the tail, `ok` of the answer for no schema without a tool name, else the
closure's call on that name followed by the answer for the schema it returns. No premise: it covers
every outcome of the closure (`ok`, `fail`, a call that does not return). Exceptions as PH11.
Linkage `patch-27`, as PH11. -/
theorem _root_.Theorems.tower.validate_standard_headers_eq {T0 : Type}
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
      else ok (standardHeadersAnswer headers message none) :=
  rmcp.transport.streamable_http_server.tower.validate_standard_headers_eq inst headers message
    tool_schema

/--
info: 'Theorems.tower.validate_standard_headers_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.validate_standard_headers_eq

end rmcp.transport.streamable_http_server.tower

end
