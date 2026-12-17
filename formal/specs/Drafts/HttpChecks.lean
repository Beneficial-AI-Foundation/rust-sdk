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
of the HTTP checks cycle, round 1. **spec: DRAFT.** Spec owner: Hoang Le Truong. None of these
statements is signed off; each needs two independent `mcp-review` runs and the spec owner's
sign-off. The prover of a statement must not be its drafter. Translation patch 27 and its models
are in review themselves (HVD2, HVD3).

| ID | Function | Statement | Guarantee | Premises |
|---|---|---|---|---|
| HV06 | `Default::default` | `StreamableHttpServerConfig.Insts.CoreDefaultDefault.default_spec` | every field of the default configuration | none |
| HV07 | `with_allowed_hosts` | `StreamableHttpServerConfig.with_allowed_hosts_spec` | `allowed_hosts` is the list of the converted entries, in order; nothing else changes | caller code, list size; exceptions (I), (P) |
| HV07 | `…` (`_fail_into_iter`, `_fail_into`, `_fail_size`) | three companions | the failure of the caller's code, and the Lean-only list bound | the failing case |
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

Optional companions, proposed separately, at the end of the file (C1–C6).

**The decision of HV05**, in the order of the checks (`requestRejection`; the responses are
`Rejection.response`):

| # | Check that fails first | Status | `content-type` | Body |
|---|---|---|---|---|
| 1 | the first `Host` value has a byte other than visible ASCII, space or tab | 400 | `text/plain; charset=utf-8` | `Bad Request: Invalid Host header encoding` |
| 2 | the first `Host` value is not an authority | 400 | `text/plain; charset=utf-8` | `Bad Request: Invalid Host header` |
| 3 | no `Host`, and the request URI has no authority | 400 | `text/plain; charset=utf-8` | `Bad Request: missing Host header` |
| 4 | the host does not pass the `Host` allowlist | 403 | none | `Forbidden: Host header is not allowed` |
| 5 | the `Origin` is checked and its first value has a byte other than visible ASCII, space or tab | 403 | none | `Forbidden: Invalid Origin header encoding` |
| 6 | … it denotes no origin | 403 | none | `Forbidden: Invalid Origin header` |
| 7 | … the origin does not pass the `Origin` allowlist | 403 | none | `Forbidden: Origin header is not allowed` |
| – | none | – | – | `Ok(())` |

The `Origin` is checked when the allowlist is not empty or the enforcement flag is set
(`originIsChecked`), and passes when the header is absent.

**Targets** (human decision HVD1; translation patch 27, in review, HVD2) of
`crates/rmcp/src/transport/streamable_http_server/tower.rs`. Linkage: `patch-27` for all eleven:
the statements are about the copy with translation patch 27, not about the unmodified source. What
the function does with the answer (the async `handle`, line 1961, which returns the response), the
405 response, the protocol header checks and the other setters are not covered (HVD1).

**Line citations.** A bare line number is a line of `tower.rs` at upstream `7caec76`. "Patched"
lines are those of the copy with patches 01–27, which are the `Source:` lines of `Rmcp/Funs.lean`.
Per target (upstream, then patched): HV06 impl 336–352, `fn` 337–351, patched `fn` 587–601; HV07
355–361, patched 607–617; HV08 363–366, patched 619–622; HV09 367–373, patched 624–634; HV10
375–378, patched 636–639; HV11 380–384, patched 641–645; HV02 1061–1066, patched 1319–1325; HV01
1303–1311, patched 1570–1579; HV03 1313–1338, patched 1581–1601; HV05 1340–1355, patched 1603–1616;
HV04 1357–1388, patched 1618–1642.

**Translated configuration** (the statements hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), with `overflow-checks=true` and `debug-assertions=true`.

**What the results are relative to.** (a) The `Origin` parsing uses the opaque `http::Uri` parser
(`ExtModel.uriTryFrom`, `uriSchemeStr`, `uriAuthority`, TRD3, HVD3): HV04 and HV05 say which answer
follows from each outcome of the parser, for every outcome (TRD9), and do not say which texts parse
as a URI. (b) The authority of the request URI (`:authority` in HTTP/2) is the opaque
`ExtModel.uriAuthority uri`: HV03 and HV05 hold for every value of it; none has a premise or a
conclusion about its text. (c) The `Host` value is parsed by the exact `Authority` model
(`ExtModel.authorityTryFrom`, `authorityHost`, `authorityPortU16`; HVD3, in review), so for it the
statements decide every concrete text. (d) The response head (status, version, headers, extensions)
is exact; the body is the opaque `ExtModel.textBody` of the exact bytes of its text, named only as
the value returned (TRD2). (e) The new token of HV06 is the opaque `ExtModel.newCancellationToken`,
named only as the value returned; nothing is said about two calls.

**Premises.** Each is a bound that every Rust value meets, or describes caller code.
* **fits** (HV04, HV05): every allowlist entry has at most `usize::MAX` bytes
  (`Defs.Skill.UsizeFits`), the premise of TR23 and TR26; every Rust `String` meets it. It cannot be
  dropped: a Lean `String` has no bound, and the model of `String::deref` fails above it. It is
  stronger than needed (an entry that is not read does not matter), which costs no Rust caller
  anything. Witness: the default configuration (HV06); any configuration with both lists empty.
* **(U)** (HV01): the message is UTF-8, which every `&str` is; `_fail` shows that it cannot be
  dropped. Witness: each of the three messages of HV03.
* **caller code** (HV02 `h_into`; HV07, HV09 `h_into_iter`, `h_yields`, `h_into`): the caller's
  conversion and iterator return; the `_fail` companions state the failing cases. They cannot be
  dropped: the result is named through them. Witness: a `Vec<String>` or an array of `&str`.
* **list size** (HV07, HV09 `h_len`): at most `usize::MAX` entries, the bound of the Lean
  `Vec::push`; `_fail_size` shows that it cannot be dropped. Every Rust `Vec` meets it.

HV03, HV06, HV08, HV10 and HV11 have no premise.

**Exceptions, not premises** (inputs or effects where Rust can do more than the statement says;
`docs/TRUSTED_BASE.md` and the keys of `formal/specs/README.md`). **Tracing events**: HV03, HV04 and
HV05 emit one `WARN` event per refusal; the event is not modelled, nor a subscriber that panics or
blocks. **`MaxSizeReached`** (HVD2): `Builder::header` is modelled without this error; HV01 (and
through it HV03, HV05) adds one header to an empty map, where it cannot occur. **(I)** HV02, HV07,
HV09: a caller conversion or iterator with side effects outside its argument or state. **(P)** HV07,
HV09: a caller `Drop` (of the iterator) that panics; for the owner's decision. **Not covered**:
allocation failure and capacity overflow (memory convention); the drop of a replaced list; for HV07
and HV09 upstream's `collect` also calls the iterator's `size_hint`, which the loop of patch 27
(hunks S1, S2) does not: the statements describe upstream under the Rust-level condition of Z09
(human decisions ZD5, ZD5a, ZD5b, ZD5c; `formal/specs/Specs/Model.lean`), the same rewriting as
patch 16, hunk S3.

**Behaviours recorded** (observations O1–O13 of the translation stage,
`formal/trusted/evidence/README.md`, "Observations for the owner (patch 27)"); the statements
describe them as they are: O1 only the first `Host` and the first `Origin` value is read (HV03,
HV04, HV05); O2 a `Host` value decides alone, whatever the URI names, also when it is malformed
(HV03, HV05); O3 an empty `Host` list lets every well-formed host pass (HV05, HV07, HV08); O4 the
default configuration checks no `Origin`, and an absent `Origin` always passes (HV04, HV05, HV06);
O5 `null` is compared with the entry `null` only (HV04, HV05); O6 the rules for ports (HV04, HV05);
O7, O8 names and addresses compared as text (HV04, HV05); O9 user information in a `Host` value is
dropped (HV03, HV05); O10 the two forms of refusal (HV01, HV02, `Rejection.response`); O11 an
`Origin` naming the request's own host is not excused (HV05); O12 the "encoding" refusals cover
valid UTF-8 outside ASCII (HV03, HV04, HV05); O13 the setters accept every text (HV07, HV09). The
allowlist entries are read as TR22 and TR25 state (bug H82 included).

**Placement** (rule of `formal/CONTRIBUTING.md`, "Spec files"). Top-level, to
`formal/specs/Specs/Transport/StreamableHttpServer/Tower.lean` (new): HV06–HV11, public, called by
no other target. Internal, to
`formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`: HV01–HV05, private, with
the optional companions. Definitions: the section below, used only by internal statements, goes to
`formal/proofs/Proofs/Defs/TowerChecks.lean` (new; human decision 2026-11-24). Restatements:
`Theorems.tower.<function>` and `Theorems.tower.StreamableHttpServerConfig.<function>`.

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
`Defs.CodecState.IterYields`, `Defs.TransportServer.seconds` and `Defs.Skill.UsizeFits`. -/

namespace Defs.Tower

open Defs (utf8Bytes)
open Defs.HttpHeader (isValidHeaderByte)
open rmcp.transport.streamable_http_server.tower

/-- **The 400 response with the body text `body`** (HV01 `bad_request_response`, lines 1303–1311):
the head of `Defs.Tower.badRequestHead` (status 400, `HTTP/1.1`, no extension) with the one header
`content-type: text/plain; charset=utf-8` (line 1308; not marked sensitive), and the opaque body of
the bytes `body`. -/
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
`content-type` (O10), no extension; and the opaque body of the bytes `body`. -/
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

/-! ## HV06: `Default for StreamableHttpServerConfig` (lines 336–352; patched `fn` 587–601) -/

/-- **Spec theorem for `<StreamableHttpServerConfig as Default>::default`** (HV06)

Every field of the default configuration (lines 338–350): SSE keep-alive 15 s, SSE retry 3 s, the
legacy session mode on, JSON responses off, a new cancellation token, the `Host` allowlist
`localhost`, `127.0.0.1`, `::1`, an empty `Origin` allowlist with the enforcement flag cleared, no
session store, a request body limit of 4 MiB (`DEFAULT_MAX_REQUEST_BODY_BYTES`, line 54), no
required protocol metadata. No premise.

Recorded: O4: with these values no `Origin` is checked (`originIsChecked` is false). The token is
the opaque `ExtModel.newCancellationToken`, named only as the value returned: nothing is said about
it, nor about the tokens of two calls, which are independent in Rust. Linkage `patch-27` (hunk D:
the type of the field `session_store`). Placement: top-level. -/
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
which lets every host pass (HV05), as `disable_allowed_hosts` (HV08).

Premises: caller code (`h_into_iter`: `allowed_hosts.into_iter()` returns `it`; `h_yields`: `it`
yields `items`, then `None`, `Defs.CodecState.IterYields`; `h_into`: each item converts to the
string at the same position), and the list size (`h_len`, the bound of the Lean `Vec::push`; every
Rust `Vec` meets it); the failing cases are the three `_fail` companions. Exceptions (I) and (P),
not premises. Upstream's `collect` also calls the iterator's `size_hint`: the statement describes
upstream under the Rust-level condition of Z09 (ZD5 to ZD5c), as said in the module docstring.
Linkage `patch-27`. Placement: top-level. -/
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
called first (line 359; patched 612), is the failure of the call. Placement: top-level. -/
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
`pre` convert and the conversion of `x` fails with `e`, the call fails with `e`: the entries are
converted in order, each before the next is requested (patched 612–614). The iterator premise
covers the whole list, also the entries after `x`, which Rust never requests (as for Z09). The
Rust-level condition of HV07 applies. Placement: top-level. -/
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
patched 613). No Rust program gets there: the capacity overflow comes first and is not modelled.
Placement: top-level. -/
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

Recorded: O3: with the empty list every well-formed host passes (HV05); a `Host` value or an
authority of the URI is still required and parsed. The `Origin` settings are untouched: with the
default ones neither check remains (O4). Linkage `patch-27`. Placement: top-level. -/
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
makes the list non-empty, so the `Origin` is checked (`originIsChecked`). O4: an empty argument
switches the check off, unless the flag is set.

Premises, exceptions and the Rust-level condition: as HV07. Linkage `patch-27`. Placement:
top-level. -/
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

/-- **HV09, failing `into_iter`**: as for HV07 (line 371; patched 629). Placement: top-level. -/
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

/-- **HV09, failing `into`**: as for HV07 (patched 629–631). Placement: top-level. -/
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

/-- **HV09, too many entries (Lean only)**: as for HV07 (patched 630). Placement: top-level. -/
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

The `Origin` is then checked whatever the list (`originIsChecked`): with an empty list every present
`Origin` is refused (companion C2), while a request without one still passes (O4). Linkage
`patch-27`. Placement: top-level. -/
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
other field is unchanged. Never fails; no premise. No `Origin` is checked afterwards
(`originIsChecked` is false). Linkage `patch-27`. Placement: top-level. -/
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
failing case); in HV04 and HV05 the argument is a `&str` literal, whose conversion returns it.
Exception (I), not a premise: a conversion with side effects outside its argument. Linkage
`patch-27` (hunk B2). Placement: internal (private). -/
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
text/plain; charset=utf-8`, no extension, and the body of the message's bytes (opaque, named only as
the value returned). The `expect` (line 1310) never panics.

Premise (U): the message is UTF-8 (every `&str` is); `bad_request_response_fail` shows it exact.
Stated exception `MaxSizeReached` (HVD2): `Builder::header` is modelled without it; it cannot occur
for one header on an empty map. Linkage `patch-27` (hunk B1). Placement: internal (private). -/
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
authority of the request URI, or "missing Host header" if it has none (1333–1337).

Relative to: the exact `Authority` model for the `Host` value; the opaque `ExtModel.uriAuthority`
for the URI, for every value of it, with nothing said about its text. No premise.

Recorded: O1: later `Host` values are not read. O2: with a `Host` value the URI is not consulted,
also when the value is refused (companion C6). O9: user information is dropped, and a comma is part
of the name. O12: the encoding refusal covers valid UTF-8 outside ASCII. Exceptions, not premises:
the `tracing` event of each refusal (lines 1318, 1323–1326, 1334) is not modelled; `MaxSizeReached`
as HV01. Linkage `patch-27` (hunk H1). Placement: internal (private). -/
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

The equality characterises both answers; companion C1 spells out when the answer is `Ok(())`.

Relative to: for the `Host` value the exact `Authority` model; for the authority of the request URI
the opaque `ExtModel.uriAuthority`, for every value of it, with nothing said about its text; for the
`Origin` value and the `Origin` entries the opaque `Uri` parser, for every joint outcome (TRD9).

Premises: every allowlist entry fits a slice (`h_hosts`, `h_origins`, as TR23 and TR26; every Rust
`String` does). Witness: the default configuration.

Recorded (module docstring): O1, O2, O3, O4, O5, O6, O7, O8, O9, O10, O11, O12. In particular O4:
with the default configuration checks 5 to 7 do not apply, so every `Origin` passes. O1 and O2: the
value that decides is the first `Host` value, also when a second one, or the URI, names another
host. O3: check 4 never refuses with an empty `Host` list. Exceptions, not premises: the `tracing`
event of each refusal is not modelled; `MaxSizeReached` as HV01. Not covered: what `handle` does
before and after this call (line 1961). Linkage `patch-27` (hunks V1, D). Placement: internal
(private). -/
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

Relative to the opaque `Uri` parser, for the value and for the entries: the statement holds for
every joint outcome (TRD9) and does not say which texts parse.

Premise: every entry of `allowed_origins` fits a slice (`h_origins`, as TR26; every Rust `String`
does). Witness: an empty list, or the entry `null`.

Recorded: O1: later `Origin` values are not read. O4: an absent `Origin` passes, also with the flag
set (companion C3). O5: `null`. O6: ports. O7, O8: comparison as text. O12: the encoding refusal
covers valid UTF-8 outside ASCII. Exception, not a premise: the `tracing` event of each refusal
(lines 1370, 1374–1377, 1381–1384) is not modelled. Linkage `patch-27` (hunks V2, D). Placement:
internal (private). -/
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

Proposed for the owner's choice, apart from the eleven targets; all internal. C1, C5 and C6 follow
from HV03, HV05 or the definitions alone. C2 follows from HV04. C3 follows from HV04 except that it
needs no size premise. C4 follows from HV05 and HV06 with TR23 and a computation of the exact
`Authority` model on the three default entries. -/

/-- **C1: when a request passes** (optional; follows from HV05). The answer is `Ok(())` exactly when
the request has a host (`requestHost`) that passes the `Host` allowlist and, if the `Origin` is
checked, its first value, if there is one, is header text and denotes an origin that passes the
`Origin` allowlist. In particular a request that passes always has an admitted host, whatever the
`Origin` settings. Premises and relativity as HV05. -/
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

/-- **C2: an enforced empty list refuses every present `Origin`** (optional; follows from HV04):
with the flag set (HV10) and no entry, a request with an `Origin` header, `null` included, gets a
403 whose text depends on the value only. The documented purpose of `enforce_origin_validation`
(lines 268–269). No size premise: there is no entry. -/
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

/-- **C3: an absent `Origin` always passes** (optional), for every configuration, also with the flag
set (lines 1364–1366, O4; the field's documentation, line 257: "missing-`Origin` requests still
pass"). No size premise: no entry is read. -/
theorem validate_origin_header_spec_of_absent
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig)
    (h_origin : firstHeaderValue headers (utf8Bytes "origin") = none) :
    validate_origin_header headers config ⦃
      (result : core.result.Result Unit ErrorResponse) => result = .Ok () ⦄ := by
  sorry

/-- **C4: what the default configuration lets pass** (optional; HV06, then HV05): exactly the
requests whose host is `localhost`, `127.0.0.1` or `::1`, as text after normalization, on every port
(O6, O7, O8) and with every `Origin` (O4); another host gets the 403 of the `Host` allowlist, a
request without a usable host its 400. No premise; for the host from the URI, for every value of the
opaque `ExtModel.uriAuthority`. -/
theorem default_validate_dns_rebinding_headers (uri : http.uri.Uri)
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

/-- **C5a: `disable_allowed_hosts` in the decision** (optional; from the definitions, with HV08):
every host passes check 4; a request without a usable host is still refused, and the `Origin` is
decided as before (O3). `with_allowed_hosts` of an empty list (HV07) gives the same
configuration. -/
theorem requestRejection_allowed_hosts_nil (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) :
    requestRejection uri headers { config with allowed_hosts := alloc.vec.Vec.new String } =
      match requestHost uri headers with
      | .error r => some r
      | .ok _ => originRejection headers config := by
  sorry

/-- **C5b: `with_allowed_hosts` in the decision** (optional; from the definitions, with HV07): check
4 uses the new list alone; nothing else changes. -/
theorem requestRejection_allowed_hosts (uri : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) (hosts : alloc.vec.Vec String) :
    requestRejection uri headers { config with allowed_hosts := hosts } =
      match requestHost uri headers with
      | .error r => some r
      | .ok host =>
        if hostIsAllowed host hosts.val then originRejection headers config
        else some .hostNotAllowed := by
  sorry

/-- **C5c: `with_allowed_origins` in the decision** (optional; from the definitions, with HV09): a
list that is not empty switches the `Origin` check on, against that list alone, whatever the
flag. -/
theorem originRejection_allowed_origins_of_ne_nil
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) (origins : alloc.vec.Vec String)
    (h_ne : origins.val ≠ []) :
    originRejection headers { config with allowed_origins := origins } =
      checkedOriginRejection headers origins.val := by
  sorry

/-- **C5d: `enforce_origin_validation` in the decision** (optional; from the definitions, with
HV10): the `Origin` is checked against the list, also an empty one. -/
theorem originRejection_enforced
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) :
    originRejection headers { config with validate_empty_origin_allowlist := true } =
      checkedOriginRejection headers config.allowed_origins.val := by
  sorry

/-- **C5e: `disable_allowed_origins` in the decision** (optional; from the definitions, with HV11):
no request is refused for its `Origin`; the host alone decides (O4). -/
theorem originRejection_disabled
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) :
    originRejection headers
      { config with
        allowed_origins := alloc.vec.Vec.new String
        validate_empty_origin_allowlist := false } = none := by
  sorry

/-- **C6: a `Host` value decides alone** (optional; from the definition, with HV03): when the
request has a `Host` header, its host, or its refusal, is the same for every request URI (O2). It
says nothing about the authority of either URI. -/
theorem requestHost_eq_of_host (uri uri' : http.uri.Uri)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (v : http.header.value.HeaderValue)
    (h_host : firstHeaderValue headers (utf8Bytes "host") = some v) :
    requestHost uri headers = requestHost uri' headers := by
  sorry

end rmcp.transport.streamable_http_server.tower
