/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal
public import Defs.Bytes
public import Proofs.Defs.HttpHeader
public import Proofs.Defs.TowerAllowlist
public import Proofs.Defs.TowerHttp

@[expose] public section

/-!
# Definitions for the internal `Host` and `Origin` check statements (HV01–HV05, C1–C6)

The 12 definitions of the statements about `bad_request_response` (HV01), `forbidden_response`
(HV02), `parse_host_header` (HV03), `validate_origin_header` (HV04) and
`validate_dns_rebinding_headers` (HV05) of
`crates/rmcp/src/transport/streamable_http_server/tower.rs` and their companions C1–C6. Drafted by
AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-17; signed off by the spec owner (Hoang Le
Truong) on 2026-12-18 with the statements (decision HVD8) as the definitions section of the draft
`formal/specs/Drafts/HttpChecks.lean` at `406918c`, from which the definitions and their docstrings
are copied byte for byte (checked mechanically). Used only by internal statements, proved in
`formal/proofs/Proofs/Transport/TowerChecks.lean` and restated in
`formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`, hence a `Proofs` module
(human decision 2026-11-24). The namespace is `Defs.Tower`, that of `Proofs.Defs.Tower` (T07, T08),
`Proofs.Defs.TowerHttp` (TR11–TR14, TR19) and `Proofs.Defs.TowerAllowlist` (TR20–TR26). A bare line
number is a line of `tower.rs` at upstream `7caec76`; O1–O13 are the observations of
`formal/trusted/evidence/README.md`, "Observations for the owner (patch 27)".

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

open Aeneas Aeneas.Std Result
open rmcp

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
