/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Defs
import Proofs.Defs.TowerAllowlist
import Proofs.Defs.TowerHttp

/-!
# Draft statements for the HTTP `Host` and `Origin` checks (HV01–HV11)

Drafted by AI (Claude Code `mcp-spec`, model `claude-opus-5-5`) on 2026-12-17, specification stage
of the HTTP checks cycle, fix round after review round 2. **spec: DRAFT.** Spec owner: Hoang Le
Truong. None of these statements is signed off; each needs two independent `mcp-review` runs and the
spec owner's sign-off. The prover of a statement must not be its drafter. Signed off under them:
translation patch 27, its models and the exact `Authority` model (HVD6), and the review rules for
`transport/` values and for `newCancellationToken` (HVD5).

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

C1–C6 are optional, for the owner's choice; AL1 and AL2 are laws of the `Authority` model.

**Targets** (human decision HVD1; translation patch 27, signed off, HVD6) of
`crates/rmcp/src/transport/streamable_http_server/tower.rs`. Linkage: `patch-27` for all eleven:
the statements are about the copy with translation patch 27, not about the unmodified source.

**Line citations.** A bare line number is a line of `tower.rs` at upstream `7caec76`. "Patched"
lines are those of the copy with patches 01–27, which are the `Source:` lines of `Rmcp/Funs.lean`.
HV06–HV11: in the marked block before HV06, which also gives the translated configuration. HV02
1061–1066, patched 1319–1325; HV01 1303–1311, patched 1570–1579; HV03 1313–1338, patched 1581–1601;
HV05 1340–1355, patched 1603–1616; HV04 1357–1388, patched 1618–1642.

**What the results are relative to** (each limit is stated in the docstring named): the exact
`Authority` model (definitions section; HV03), the opaque authority of the request URI (HV03), the
opaque `Uri` parser (HV04), the opaque response body (HV01, HV02) and the opaque new token (HV06).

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
* **AL1, AL2** (`h`): see their docstrings.

**Exceptions, not premises** (`docs/TRUSTED_BASE.md` and the keys of `formal/specs/README.md`), each
stated in the docstrings named: the `tracing` events and `MaxSizeReached` (HV03–HV05; HV01);
**(I)** HV02, HV07, HV09 and **(P)** HV07, HV09. Both are new uses of these keys, for the owner's
decision. Also not covered: allocation failure and capacity overflow (memory convention) and the
drop of a replaced list.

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

**Placement** (rule of `formal/CONTRIBUTING.md`, "Spec files"). Top-level, to
`formal/specs/Specs/Transport/StreamableHttpServer/Tower.lean` (new; its module docstring is the
marked block before HV06): HV06–HV11, public, called by no other target. Internal, to
`formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`: HV01–HV05, private, with
C1–C6. Definitions: the section below, used only by internal statements, goes to
`formal/proofs/Proofs/Defs/TowerChecks.lean` (new; human decision 2026-11-24). Laws of the external
models: AL1 and AL2, to `formal/proofs/Proofs/External/Http.lean` (new; `formal/CONTRIBUTING.md`,
"Proofs"), restated in `formal/proofs/Proofs/Internal/External.lean`. Restatements:
`Theorems.tower.<function>` for HV01–HV05; `Theorems.tower.StreamableHttpServerConfig.<function>`
for HV07–HV11; `Theorems.tower.StreamableHttpServerConfig.Insts.CoreDefaultDefault.default` for
HV06; `Theorems.tower.<name>` with the full name for C1–C6; `Theorems.External.Http.<name>` for
AL1 and AL2.

This file is a draft: it lives in `formal/specs/Drafts/`, belongs to no library and is never built
by `lake build`; each proof is a placeholder, allowed only here. A statement
`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and that its result
satisfies `P`. The statements are in Rust source order. -/

open Aeneas Aeneas.Std Result
open rmcp

/-! ## Definitions (to `Proofs/Defs/TowerChecks.lean`)

Reused, not copied: `Defs.utf8Bytes`; from `Defs.Tower`: `hostIsAllowed`, `originValue?`,
`originIsAllowed`, `normalizeHost` (`Proofs.Defs.TowerAllowlist`), `firstHeaderValue` and
`badRequestHead` (`Proofs.Defs.TowerHttp`); `Defs.HttpHeader.isValidHeaderByte`;
`Defs.CodecState.IterYields`, `Defs.TransportServer.seconds` and `Defs.Skill.UsizeFits`.

Trusted names that these definitions rest on:
* the exact models `ExtModel.authorityTryFrom`, `authorityHost` and `authorityPortU16` of `http`
  1.6.0 (HVD3, HVD6): "is an authority" means that the model accepts the text, and its agreement
  with the crate rests on the cited source and the differential check, not on a theorem.
  `authorityHost` is total: on a text that the parser refuses, where Rust's `host` can panic, it is
  an ordinary value (no accepted text is such a text, AL2);
* the opaque `ExtModel.uriAuthority` and `ExtModel.textBody`, used only unopened; `originValue?` and
  `originIsAllowed` bring in the opaque `uriTryFrom` and `uriSchemeStr` (TRD3) and the model
  `trimWhitespace` of `str::trim` (TRD15). -/

namespace Defs.Tower

open Defs (utf8Bytes)
open Defs.HttpHeader (isValidHeaderByte)
open rmcp.transport.streamable_http_server.tower

/-- **The 400 response with the body text `body`** (HV01 `bad_request_response`, lines 1303–1311):
the head of `Defs.Tower.badRequestHead` (status 400, `HTTP/1.1`, no extension) with the one header
`content-type: text/plain; charset=utf-8` (line 1308; not marked sensitive), and the opaque body of
the bytes `body`. Rust returns a `BoxResponse`, which `ErrorResponse` (line 199) wraps; in Lean the
two are one type. -/
noncomputable def badRequest (body : List U8) : ErrorResponse :=
  { head :=
      { badRequestHead with
        headers :=
          { entries :=
              [({ text := toStr "content-type" },
                { inner := { data := toStr "text/plain; charset=utf-8" },
                  sensitive := false })] } },
    bodyValue := ExtModel.textBody body }

/-- **The 403 response with the body text `body`** (HV02 `forbidden_response`, lines 1061–1066):
status 403 (`StatusCode::FORBIDDEN`, `http-1.6.0/src/status.rs` line 408), otherwise the defaults of
`Response::builder()` (as `Defs.Tower.badRequestHead`): `HTTP/1.1`, no header, in particular no
`content-type` (O10), no extension; and the opaque body of the bytes `body`. The type: as for
`badRequest`. -/
noncomputable def forbidden (body : List U8) : ErrorResponse :=
  { head :=
      { status := { code := 403#u16, code_range := by decide }, version := .Http11,
        headers := { entries := [] }, extensions := { map := none } },
    bodyValue := ExtModel.textBody body }

/-- **Why a request is refused**, in the order of the checks (lines 1313–1388). -/
inductive Rejection where
  /-- The first `Host` value is not header text (line 1320). -/
  | hostEncoding
  /-- The first `Host` value is not an authority (line 1328). -/
  | hostInvalid
  /-- There is no `Host` and the request URI has no authority (line 1335). -/
  | hostMissing
  /-- The host does not pass the `Host` allowlist (line 1351). -/
  | hostNotAllowed
  /-- The first `Origin` value is not header text (line 1372). -/
  | originEncoding
  /-- The first `Origin` value denotes no origin (line 1378). -/
  | originInvalid
  /-- The origin does not pass the `Origin` allowlist (line 1385). -/
  | originNotAllowed
  deriving DecidableEq

/-- **The response of a refusal**: 400 for the first three, 403 for the others, with the exact body
text (lines 1320, 1328, 1335, 1351, 1372, 1378, 1385). No body repeats the header's value. -/
noncomputable def Rejection.response : Rejection → ErrorResponse
  | .hostEncoding => badRequest (utf8Bytes "Bad Request: Invalid Host header encoding")
  | .hostInvalid => badRequest (utf8Bytes "Bad Request: Invalid Host header")
  | .hostMissing => badRequest (utf8Bytes "Bad Request: missing Host header")
  | .hostNotAllowed => forbidden (utf8Bytes "Forbidden: Host header is not allowed")
  | .originEncoding => forbidden (utf8Bytes "Forbidden: Invalid Origin header encoding")
  | .originInvalid => forbidden (utf8Bytes "Forbidden: Invalid Origin header")
  | .originNotAllowed => forbidden (utf8Bytes "Forbidden: Origin header is not allowed")

/-- **The answer of a check**: `Ok(())` without a refusal, else `Err` of its response (the
`HttpResult<()>` of lines 1344 and 1360). -/
noncomputable def checkResult : Option Rejection → core.result.Result Unit ErrorResponse
  | none => .Ok ()
  | some r => .Err r.response

/-- **Header text**: every byte of the value is visible ASCII, space or tab
(`HeaderValue::to_str`, `http-1.6.0/src/header/value.rs` lines 248–261; lines 1316 and 1368). So a
value in valid UTF-8 outside ASCII is not header text (O12). -/
def isHeaderText (v : http.header.value.HeaderValue) : Bool :=
  v.inner.data.val.all isValidHeaderByte

/-- **The host and port of an authority**, the host normalized as the allowlist's
(`normalize_authority(authority.host(), authority.port_u16())`, lines 1329 and 1337): user
information is not kept (O9). -/
def authorityHostPort (a : http.uri.authority.Authority) : NormalizedAuthority :=
  { host := normalizeHost (ExtModel.authorityHost a).val, port := ExtModel.authorityPortU16 a }

/-- **The host of a request** (HV03 `parse_host_header`, lines 1313–1338), or why there is none: the
first `Host` value (O1) if there is one, which must be header text and then an authority, not
trimmed; only without a `Host` value (O2) the authority of the request URI
(`ExtModel.uriAuthority`, opaque: a result for each outcome). -/
def requestHost (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    Except Rejection NormalizedAuthority :=
  match firstHeaderValue headers (utf8Bytes "host") with
  | some v =>
    if isHeaderText v then
      match ExtModel.authorityTryFrom v.inner.data.val with
      | .Ok a => .ok (authorityHostPort a)
      | .Err _ => .error .hostInvalid
    else .error .hostEncoding
  | none =>
    match ExtModel.uriAuthority uri with
    | some a => .ok (authorityHostPort a)
    | none => .error .hostMissing

/-- **The `Origin` is checked**: the allowlist is not empty, or `enforce_origin_validation` was
called (line 1361). False for the default configuration (O4). -/
def originIsChecked (config : StreamableHttpServerConfig) : Bool :=
  config.validate_empty_origin_allowlist || !config.allowed_origins.val.isEmpty

/-- **Why a request is refused for its `Origin`**, once it is checked against the allowlist
`entries` (lines 1364–1387): never without an `Origin` value (line 1365, O4); otherwise the first
value (O1) must be header text, denote an origin (`originValue?`, TR24, relative to the opaque `Uri`
parser) and pass the allowlist (`originIsAllowed`, TR26). -/
def checkedOriginRejection (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (entries : List String) : Option Rejection :=
  match firstHeaderValue headers (utf8Bytes "origin") with
  | none => none
  | some v =>
    if isHeaderText v then
      match originValue? v.inner.data.val with
      | some origin => if originIsAllowed origin entries then none else some .originNotAllowed
      | none => some .originInvalid
    else some .originEncoding

/-- **Why `validate_origin_header` refuses a request** (HV04, lines 1357–1388), `none` if it
passes: nothing is refused unless the `Origin` is checked (`originIsChecked`). -/
def originRejection (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) : Option Rejection :=
  if originIsChecked config then checkedOriginRejection headers config.allowed_origins.val else none

/-- **Why a request is refused** (HV05 `validate_dns_rebinding_headers`, lines 1340–1355), `none` if
it passes: it has no host (`requestHost`, line 1345); else the host does not pass the allowlist
(`hostIsAllowed`, TR23, line 1346); else its `Origin` is refused (`originRejection`, line 1353). -/
def requestRejection (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) : Option Rejection :=
  match requestHost uri headers with
  | .error r => some r
  | .ok host =>
    if hostIsAllowed host config.allowed_hosts.val then originRejection headers config
    else some .hostNotAllowed

end Defs.Tower

open Defs (utf8Bytes)
open Defs.CodecState (IterYields)
open Defs.Skill (UsizeFits)
open Defs.Tower
open Defs.TransportServer (seconds)

namespace rmcp.transport.streamable_http_server.tower

/-! ### BEGIN: module docstring of the future public file

(`formal/specs/Specs/Transport/StreamableHttpServer/Tower.lean`; its summary table is the HV06–HV11
rows of the table above; the sign-off record is added at incorporation, and C4 is named only if it
is kept.)

# Public API of `crates/rmcp/src/transport/streamable_http_server/tower.rs` (HV06–HV11)

The default configuration of the Streamable HTTP server and the five setters of its `Host` and
`Origin` checks. Each row says that the call does not panic and that its result satisfies the
guarantee; the `_fail` companions of HV07 and HV09 state failing cases. What the two allowlists and
the enforcement flag decide is stated by `Theorems.tower.validate_dns_rebinding_headers` (HV05,
private function, in `formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`;
there also its two parts, `Theorems.tower.parse_host_header` (HV03) and
`Theorems.tower.validate_origin_header` (HV04), and, for the default configuration,
`Theorems.tower.validate_dns_rebinding_headers_spec_of_default`, C4). "Is checked", "passes" and "is
refused" below mean the result of that function, not the answer of the service.

**Behaviours recorded**: O1–O13 are the observations of the translation stage
(`formal/trusted/evidence/README.md`, "Observations for the owner (patch 27)"); the statements
describe them as they are.

**How the entries are read**: `allowed_hosts` as TR22 and TR23 state, `allowed_origins` as TR25 and
TR26 (`formal/specs/README.md`), bug H82 included (`formal/docs/FINDINGS.md`): an entry whose port
is not a `u16` admits its host or origin on every port.

**Not covered** (HVD1): the async `handle`, which calls that function first and, on `Err`, returns
its response (lines 1960–1964; read from the source, not proved), the 405 responses, the protocol
header checks other than `validate_protocol_version_header` (TR14), the other setters and every
other item of `tower.rs` that `formal/specs/README.md` does not list. Not covered either: allocation
failure and capacity overflow (`formal/docs/TRUSTED_BASE.md`, "Allocation failure") and the drop of
a replaced list. **Not claimed**: that every request is checked, or that DNS rebinding is prevented.

**Linkage**: `patch-27` for all six: the statements are about the copy with translation patch 27.
Its hunk D changes the type of the field `session_store` there; hunks S1 and S2 rewrite HV07 and
HV09; the other bodies are upstream's.

**Definitions used**: `Defs.CodecState.IterYields` (HV07, HV09), `Defs.TransportServer.seconds`
(HV06). HV06 also names the opaque trusted constant `ExtModel.newCancellationToken`.

**Line citations.** A bare line number is a line of `tower.rs` at upstream `7caec76`; "patched"
lines are those of the copy with patches 01–27. HV06 impl 336–352, `fn` 337–351, patched `fn`
587–601; HV07 355–361, patched 607–617; HV08 363–366, patched 619–622; HV09 367–373, patched
624–634; HV10 375–378, patched 636–639; HV11 380–384, patched 641–645.

**Translated configuration** (the statements hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), with `overflow-checks=true` and `debug-assertions=true`; Charon 0.1.338, Aeneas
`nightly-2026.12.08-0a8562f`; the copy with translation patches 01–27.

### END: module docstring of the future public file -/

/-! ## HV06: `Default for StreamableHttpServerConfig` (lines 336–352; patched `fn` 587–601) -/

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
  sorry

/-! ## HV07: `StreamableHttpServerConfig::with_allowed_hosts` (lines 355–361; patched 607–617) -/

/-- **Spec theorem for `StreamableHttpServerConfig::with_allowed_hosts`** (HV07)

The configuration with `allowed_hosts` replaced by the entries of the argument, each converted by
the caller's `into()`, in iteration order, repetitions and blank entries kept (line 359; patched
611–615, hunk S1: `into_iter`, then `next`, `into` and `push` per entry until `None`). Every other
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
  sorry

/-- **HV07, failing `into_iter`**: a failure of the caller's `allowed_hosts.into_iter()`, which is
called first (line 359; patched 612), is the failure of the call. The Rust-level condition is not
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
  sorry

/-- **HV07, failing `into`**: if the iterator yields `pre`, then `x`, then `post`, the entries of
`pre`, at most `usize::MAX` of them (`h_len`), convert and the conversion of `x` fails with `e`, the
call fails with `e`: the entries are converted in order, each before the next is requested (patched
612–614). The iterator premise covers the whole list, also the entries after `x`, which Rust never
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
  sorry

/-- **HV07, too many entries (Lean only)**: after exactly `Usize.max` converted entries, one more
that converts makes the push fail with `maximumSizeExceeded` (the bound of the Lean `Vec::push`;
patched 613). The iterator premise covers the whole list, also the entries after `x`. No Rust run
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
  sorry

/-! ## HV08: `StreamableHttpServerConfig::disable_allowed_hosts` (lines 363–366; patched 619–622) -/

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
  sorry

/-! ## HV09: `StreamableHttpServerConfig::with_allowed_origins` (lines 367–373; patched 624–634) -/

/-- **Spec theorem for `StreamableHttpServerConfig::with_allowed_origins`** (HV09)

As HV07 for `allowed_origins` (line 371; patched 628–632, hunk S2): the list is replaced by the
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
  sorry

/-- **HV09, failing `into_iter`**: as `with_allowed_hosts_fail_into_iter` (line 371; patched 629).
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
  sorry

/-- **HV09, failing `into`**: as `with_allowed_hosts_fail_into` (patched 629–631), the exceptions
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
  sorry

/-- **HV09, too many entries (Lean only)**: as `with_allowed_hosts_fail_size` (patched 630), the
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
  sorry

/-! ## HV10: `StreamableHttpServerConfig::enforce_origin_validation` (lines 375–378; patched
636–639) -/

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
  sorry

/-! ## HV11: `StreamableHttpServerConfig::disable_allowed_origins` (lines 380–384; patched
641–645) -/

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
  sorry

/-! ## HV02: `forbidden_response` (lines 1061–1066; patched 1319–1325) -/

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
  sorry

/-- **Failure companion of `forbidden_response`** (HV02): a failure of the caller's `message.into()`
(line 1064) is the failure of the call. Placement: internal. -/
theorem forbidden_response_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (message : T0) (e : Error)
    (h_into : coreconvertIntoT0StringInst.into message = fail e) :
    forbidden_response coreconvertIntoT0StringInst message = fail e := by
  sorry

/-! ## HV01: `bad_request_response` (lines 1303–1311; patched 1570–1579) -/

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
  sorry

/-- **Failure companion of `bad_request_response`** (HV01): off UTF-8 the model of `str::to_owned`
(line 1304, `to_string`; patched 1572) fails with `undef`. Lean only: no Rust `&str` is such a
value. Placement: internal. -/
theorem bad_request_response_fail (message : Str) (h_utf8 : ¬ ExtModel.IsUtf8 message.val) :
    bad_request_response message = fail .undef := by
  sorry

/-! ## HV03: `parse_host_header` (lines 1313–1338; patched 1581–1601) -/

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
  sorry

/-! ## HV05: `validate_dns_rebinding_headers` (lines 1340–1355; patched 1603–1616) -/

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
  sorry

/-! ## HV04: `validate_origin_header` (lines 1357–1388; patched 1618–1642) -/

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
  sorry

/-! ## Optional companions (C1–C6)

Proposed for the owner's choice, apart from the eleven targets; all internal, and no other docstring
depends on them. C1 follows from HV05 alone and C2 from HV04. C3 follows from HV04 except that it
needs no size premise. C4 follows from HV06 and HV05 with a computation of the exact `Authority`
model on the three default entries; C5 from HV11 and HV04; C6 from HV06, HV08 and HV05. -/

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
  sorry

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
  sorry

/-- **C3: an absent `Origin` always passes this check**, for every configuration, also with the flag
set (lines 1364–1366, O4; the field's documentation, line 257: "missing-`Origin` requests still
pass"). No size premise: no entry is read. Linkage `patch-27`, as HV04. -/
theorem validate_origin_header_spec_of_firstHeaderValue_eq_none
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_origin : firstHeaderValue headers (utf8Bytes "origin") = none) :
    validate_origin_header headers config ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end rmcp.transport.streamable_http_server.tower

/-! ## Laws of the exact `Authority` model (AL1, AL2)

Facts about the trusted model itself (`formal/trusted/Rmcp/FunsExternal.lean`, HVD3), not about a
function of rmcp and not about the `http` crate. They answer the two points of
`formal/trusted/evidence/README.md`, "Exact `Authority` (decision HVD3)", that were argued from the
source only. They are about texts given to `Authority::try_from`; neither says anything about the
opaque `ExtModel.uriAuthority`. -/

namespace Proofs.External.Http

/-- **AL1: `Authority::try_from` on a Rust `&str`** (`http-1.6.0/src/uri/authority.rs` lines
370–388 and 450–470): for a text within the slice bound, the error of the check of its bytes
(`ExtModel.authorityCheck`, `parse_non_empty`); `InvalidUriChar` if the authority ends before the
text does (lines 458–460); else the authority with that text, unchanged. So the two further `Err`
branches of `ExtModel.authorityTryFrom` (bytes that are not UTF-8, or too long) are reached by no
Rust `&str`. Premise `h`: at most `usize::MAX` bytes, which every Rust `&str` meets; it bounds the
text of the result. Witness: `localhost`. Placement: model law. -/
theorem authorityTryFrom_utf8 (s : String) (h : s.utf8ByteSize ≤ Usize.max) :
    ExtModel.authorityTryFrom (ExtModel.utf8 s) =
      match ExtModel.authorityCheck (ExtModel.utf8 s) with
      | .error e => .Err { kind := e }
      | .ok stop =>
        if stop ≠ (ExtModel.utf8 s).length then .Err { kind := .InvalidUriChar }
        else .Ok { text := s, utf8ByteSize_le := h } := by
  sorry

/-- **AL2: an accepted text has a host** (`http-1.6.0/src/uri/authority.rs` lines 428–446): in a
text that `Authority::try_from` accepts, something follows the last `@` (the whole text without an
`@`), and if that starts with `[` it contains a `]`. These are the two facts on which the index of
line 434 and the `expect` of lines 435–437 depend. So, the model of `try_from` being exact (HVD3),
`fn host` panics on no accepted text: its other two `expect`s (lines 432, 444) never fail, and `]`
is one byte (line 439). Premise `h`: the text is accepted. Witness: `localhost`. Placement: model
law. -/
theorem afterLast_ne_nil_and_mem_of_authorityTryFrom_eq_ok (s : List U8)
    (a : http.uri.authority.Authority) (h : ExtModel.authorityTryFrom s = .Ok a) :
    ExtModel.afterLast '@' a.text.toList ≠ [] ∧
      ((ExtModel.afterLast '@' a.text.toList).head? = some '[' →
        ']' ∈ ExtModel.afterLast '@' a.text.toList) := by
  sorry

end Proofs.External.Http
