/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Proofs.Transport.Tower
public import Proofs.Transport.TransportServer
public import Proofs.Transport.TransportClient

@[expose] public section

/-!
# Internal spec file for crates/rmcp/src/transport/streamable_http_server/tower.rs

Guarantees about private functions of `tower.rs`, kept out of `formal/specs/`, which holds only the
public API (human decision 2026-11-24): T07 and T08 (`ORIGINAL`, untouched by patches 01 and 23;
line numbers refer to upstream `7caec76`) and, from the `transport/` cycle, TR11–TR14, TR19 and
TR20–TR26 in two sections below (patch-23 targets cite upstream and patched lines, the latter those
of the copy with translation patches 01–23; patch 27 moves those after line 266). Used by:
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
failure. Aeneas `nightly-2026.12.08-0a8562f` (until 2026-12-11 `nightly-2026.11.28-b434e6e`, until
2026-11-29 `nightly-2026.11.24-fb44cb4`, until 2026-11-24 `nightly-2026.08.20-5d08da4`).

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

Translated since 2026-12-17 (patch 27), without a statement yet: HV01–HV11, the two response
builders, `parse_host_header`, `validate_origin_header`, `validate_dns_rebinding_headers`, and the
`Default` and five setters of `StreamableHttpServerConfig`. Not translated: every other item of
`tower.rs`, in particular the `StreamableHttpService`, its handlers and the other setters.
Statements here, in Rust source order (TRD23): TR12, TR12a, TR12b, TR13, TR13a, TR13b, TR13c, TR11,
TR14, TR19 (patched lines 64–946), then TR20–TR24, T07 (upstream line 1146, patched 1307), T08
(upstream 1164, patched 1325), TR25, TR26 (patched lines 1225–1372). -/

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
