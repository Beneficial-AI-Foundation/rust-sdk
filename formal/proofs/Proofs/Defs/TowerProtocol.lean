/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs
public import Proofs.Defs.TowerChecks
public import Proofs.Defs.TowerHttp
public import Proofs.Defs.TransportClient

@[expose] public section

/-!
# Definitions for the internal protocol-header check statements (PH01–PH11, PHC1–PHC6)

The definitions of the statements about the eleven private protocol-header checks of
`crates/rmcp/src/transport/streamable_http_server/tower.rs` (PH01–PH11) and their companions
PHC1–PHC6. Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-19; signed off by
the spec owner (Hoang Le Truong) on 2026-12-20 with the statements (decision PHD24) as the
definitions section of the draft `formal/specs/Drafts/ProtocolHeaders.lean` at `a9cb224`, from
which the definitions and their docstrings are copied byte for byte (checked mechanically). Used
only by internal statements, proved in `formal/proofs/Proofs/Transport/TowerProtocol.lean` and
restated in `formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`, hence a
`Proofs` module (human decision 2026-11-24; PHD19). The namespace is `Defs.Tower`, that of
`Proofs.Defs.TowerChecks`, `Proofs.Defs.TowerHttp` and `Proofs.Defs.TowerAllowlist`. A bare line
number is a line of `tower.rs` at upstream `7caec76`; O1–O22 are the observations of
`formal/trusted/evidence/README.md`, "Observations for the owner (PH hunks of patch 27)".

Reused, not copied: `Defs.utf8Bytes`; `Defs.Text.textOf`; `Defs.TransportClient.lossyText`
(`String::from_utf8_lossy`, TRD4); from `Defs.Tower`: `firstHeaderValue`, `badRequestHead`,
`protocolVersionRejection` (TR14, `Proofs.Defs.TowerHttp`) and `isHeaderText`
(`Proofs.Defs.TowerChecks`); `Defs.HttpHeader.protocolVersionKey`; from `Defs.Meta`: `JsonObject`,
`stringAt`, `missingRequiredKeys`, `draftVersion`, `versionBytes`, `KeysFit`, `StringAtFits`,
`VersionFits` and the key `Defs.Meta.protocolVersionKey`; `Defs.ModelRest.initializeMethod`, the
signed-off spelling of the method name of the handshake request (PHD19). Not reused:
`ExtModel.headerValuesOf`, restated independently as `headerValues` for a lowercase name (the two
agree on `mcp-method`, the only name used).

Trusted names that these definitions rest on: the opaque `ExtModel.extensionsRequestMeta`
(through the exact getter `ExtModel.clientRequestExtensions`, `variant_extension!`),
`ExtModel.jsonRpcErrorBody`, `ExtModel.textBody`, `ExtModel.toolsCallName` and
`ExtModel.standardHeadersOutcome`, all used only unopened; and
`ExtModel.decodeClientCapabilities`, inside `Defs.Meta.missingRequiredKeys`. The models of patch 27
spell the method name as `ExtModel.handshakeMethod` (PHD4); for the prover,
`ExtModel.handshakeMethod = Defs.ModelRest.initializeMethod` holds by `rfl` (the bridge lemma
`Proofs.Transport.TowerProtocol.handshakeMethod_eq_initializeMethod`, PHD19), so the definitions
check the model's spelling against an independent one.
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace Defs.Tower

open Defs (utf8Bytes)
open Defs.Text (textOf)
open Defs.Meta (JsonObject stringAt missingRequiredKeys draftVersion KeysFit StringAtFits
  VersionFits)
open rmcp.transport.streamable_http_server.tower

/-- The messages a client sends, `ClientJsonRpcMessage` (`model.rs` line 4983; the enum
`JsonRpcMessage`, lines 776–785, has no batch variant, O6). -/
abbrev ClientMessage : Type :=
  model.JsonRpcMessage model.ClientRequest model.ClientResult model.ClientNotification

/-! ### Responses (PH05–PH07, PH10) -/

/-- **The JSON-RPC error with the code, the id and the message** (`JsonRpcError::new`, `model.rs`
lines 606–612, of `ErrorData::new(code, message, None)`, lines 672–682, as `invalid_request`,
`invalid_params` and `header_mismatch` build it, lines 718–720, 724–726, 688–690): no `data`. The
message is kept as the `Cow` it is: a literal is `Cow::Borrowed`, a `format!` result
`Cow::Owned`. -/
def jsonRpcError (code : model.ErrorCode) (id : Option model.NumberOrString)
    (message : alloc.borrow.Cow Str String) : model.JsonRpcError :=
  { jsonrpc := (), id, error := { code, message, data := none } }

/-- **The 400 response of a JSON-RPC error** (PH05–PH07, lines 613–624, 626–637, 968–979): the head
of `Defs.Tower.badRequestHead` (status 400, `HTTP/1.1`, no extension) with the one header
`content-type: application/json` (`JSON_MIME_TYPE`, `transport/common/http_header.rs` line 5; the
name `content-type`, `http-1.6.0/src/header/name.rs` line 470; not marked sensitive), and the
opaque body `ExtModel.jsonRpcErrorBody` of the error (PHD8: named only as the value returned). The
body has no `id` member when the id is `None` (O15); the statement does not say so. -/
noncomputable def jsonRpcBadRequest (err : model.JsonRpcError) : ErrorResponse :=
  { head :=
      { badRequestHead with
        headers :=
          { entries :=
              [({ text := toStr "content-type" },
                { inner := { data := toStr "application/json" }, sensitive := false })] } },
    bodyValue := ExtModel.jsonRpcErrorBody err }

/-- **The 405 response** (PH10 `method_not_allowed_response`, lines 590–596): status 405
(`StatusCode::METHOD_NOT_ALLOWED`, `http-1.6.0/src/status.rs` line 414), `HTTP/1.1`, the one header
`allow: POST` (`http::header::ALLOW`, `name.rs` line 329; not marked sensitive), no extension, and
the opaque text body of "Method Not Allowed" (`ExtModel.textBody`, TRD2). `POST` only, also where
`GET` or `DELETE` is supported (O12). -/
noncomputable def methodNotAllowed : ErrorResponse :=
  { head :=
      { status := { code := 405#u16, code_range := by decide }, version := .Http11,
        headers :=
          { entries :=
              [({ text := toStr "allow" },
                { inner := { data := toStr "POST" }, sensitive := false })] },
        extensions := { map := none } },
    bodyValue := ExtModel.textBody (utf8Bytes "Method Not Allowed") }

/-! ### Why a check refuses (PH01–PH04, PH11) -/

/-- **Why a protocol-header check refuses**, with what the error repeats. The ids are those the
checks put into their errors: the caller's `request_id` (PH01), the request's own id (PH02–PH04,
PH11), none for a notification (PH11, O5). -/
inductive ProtocolRefusal where
  /-- PH01: the first `MCP-Protocol-Version` value is not header text (lines 648–653; O3). -/
  | headerNotText (id : Option model.NumberOrString)
  /-- PH01: the header text differs from the body version (lines 654–666). -/
  | handshakeVersionMismatch (id : Option model.NumberOrString) (header body : List U8)
  /-- PH02: no `_meta` version where one is required; the keys still missing (lines 686–700). -/
  | metaMissing (id : model.NumberOrString) (keys : List String)
  /-- PH02: a `_meta` version without a text header (lines 703–709). -/
  | metaNeedsHeader (id : model.NumberOrString)
  /-- PH02: the header text differs from the `_meta` version (lines 710–718). -/
  | metaVersionMismatch (id : model.NumberOrString) (header : List U8) (metaVersion : String)
  /-- PH03: the header is required and absent (lines 744–751). -/
  | headerRequired (id : model.NumberOrString)
  /-- PH04: the `_meta` version is required and absent (lines 777–784). -/
  | metaRequired (id : model.NumberOrString)
  /-- PH11, handshake request: two or more `Mcp-Method` values (lines 1018–1024; O9). -/
  | multipleMethods (id : model.NumberOrString)
  /-- PH11, handshake request: the one `Mcp-Method` value is not the method name (lines
  1025–1033). -/
  | methodMismatch (id : model.NumberOrString) (value : List U8)
  /-- PH11, tail: the reason of `mcp_headers::validate_request_headers` (lines 1055–1057). -/
  | standardHeaders (id : Option model.NumberOrString) (reason : String)

/-- **The JSON-RPC error of a refusal**: code and exact message. -32600 (`INVALID_REQUEST`,
`model.rs` line 641) for PH01, -32602 (`INVALID_PARAMS`, line 643) for the missing keys and PH04,
-32020 (`HEADER_MISMATCH`, line 639) for the others. The texts of lines 651, 663, 695–696, 706, 714,
749, 782, 1021, 1029–1030: a literal as `Cow::Borrowed`, a `format!` as `Cow::Owned` of its text,
the header and body texts inserted unchanged (O7), the `_meta` keys joined with `", "` (`join`,
line 696), the `Mcp-Method` value decoded lossily (`String::from_utf8_lossy`, line 1030, TRD4). The
method name of the handshake request is `Defs.ModelRest.initializeMethod`. -/
def ProtocolRefusal.jsonRpcError : ProtocolRefusal → model.JsonRpcError
  | .headerNotText id =>
    Defs.Tower.jsonRpcError (-32600)#i32 id
      (.Borrowed (toStr "Invalid Request: MCP-Protocol-Version header is not valid UTF-8"))
  | .handshakeVersionMismatch id header body =>
    Defs.Tower.jsonRpcError (-32600)#i32 id
      (.Owned ("Invalid Request: MCP-Protocol-Version header (" ++ textOf header ++
        ") does not match " ++ Defs.ModelRest.initializeMethod ++ " params.protocolVersion (" ++
        textOf body ++ ")"))
  | .metaMissing id keys =>
    Defs.Tower.jsonRpcError (-32602)#i32 (some id)
      (.Owned ("Invalid params: request _meta is missing or has malformed required fields: " ++
        ", ".intercalate keys))
  | .metaNeedsHeader id =>
    Defs.Tower.jsonRpcError (-32020)#i32 (some id)
      (.Borrowed (toStr "request _meta protocolVersion requires MCP-Protocol-Version header"))
  | .metaVersionMismatch id header metaVersion =>
    Defs.Tower.jsonRpcError (-32020)#i32 (some id)
      (.Owned ("MCP-Protocol-Version header (" ++ textOf header ++
        ") does not match request _meta protocolVersion (" ++ metaVersion ++ ")"))
  | .headerRequired id =>
    Defs.Tower.jsonRpcError (-32020)#i32 (some id)
      (.Borrowed (toStr
        "Missing MCP-Protocol-Version header for request requiring per-request protocol metadata"))
  | .metaRequired id =>
    Defs.Tower.jsonRpcError (-32602)#i32 (some id)
      (.Borrowed (toStr "Invalid params: request requires protocolVersion in request _meta"))
  | .multipleMethods id =>
    Defs.Tower.jsonRpcError (-32020)#i32 (some id)
      (.Borrowed (toStr ("multiple Mcp-Method header values supplied; " ++
        Defs.ModelRest.initializeMethod ++ " requires exactly one")))
  | .methodMismatch id value =>
    Defs.Tower.jsonRpcError (-32020)#i32 (some id)
      (.Owned ("Mcp-Method header `" ++ Defs.TransportClient.lossyText value ++
        "` does not match body method `" ++ Defs.ModelRest.initializeMethod ++ "`"))
  | .standardHeaders id reason => Defs.Tower.jsonRpcError (-32020)#i32 id (.Owned reason)

/-- **The response of a refusal**: the 400 `jsonRpcBadRequest` of its error. -/
noncomputable def ProtocolRefusal.response (r : ProtocolRefusal) : ErrorResponse :=
  jsonRpcBadRequest r.jsonRpcError

/-- **The answer of a check**: `Ok(())` without a refusal, else `Err` of its response (the
`HttpResult<()>` of lines 644, 674, 732, 764, 994). -/
noncomputable def protocolCheckResult :
    Option ProtocolRefusal → core.result.Result Unit ErrorResponse
  | none => .Ok ()
  | some r => .Err r.response

/-! ### What the checks read -/

/-- **The handshake request** (`ClientRequest::InitializeRequest(_)`, lines 539, 557, 678, 740, 773,
1005; a `CustomRequest` with that method name is not it). -/
def isHandshakeRequest : model.ClientRequest → Bool
  | .InitializeRequest _ => true
  | _ => false

/-- **The `server/discover` request** (`ClientRequest::DiscoverRequest(_)`, lines 681, 773). -/
def isDiscoverRequest : model.ClientRequest → Bool
  | .DiscoverRequest _ => true
  | _ => false

/-- **The stored `_meta` of a request** (`request.get_meta()`, lines 472, 567, 573, 682, 777; for
the 22 variants `variant_extension!`, `model/meta.rs` lines 139–168): the `RequestMetaObject`
stored in the request's `Extensions` (the opaque `ExtModel.extensionsRequestMeta`, PHD2), else the
empty map (`RequestMetaObject::static_empty()`, `model/meta.rs` lines 433–436). Not the `_meta`
field of the handshake parameters. -/
noncomputable def requestMeta (r : model.ClientRequest) : JsonObject :=
  (ExtModel.extensionsRequestMeta (ExtModel.clientRequestExtensions r)).getD { entries := [] }

/-- **The `_meta` protocol version of a request**: the JSON string stored under
`io.modelcontextprotocol/protocolVersion`, if any (`protocol_version()`, `model/meta.rs` lines
449–451, decodes every JSON string, `""` included, and nothing else; Y14). -/
noncomputable def metaVersion (r : model.ClientRequest) : Option String :=
  stringAt (requestMeta r) Defs.Meta.protocolVersionKey

/-- **The text of the first `MCP-Protocol-Version` value**, if there is one and it is header text
(`headers.get(..).and_then(|value| value.to_str().ok())`, lines 683–685, 578–580, 995–997): a
value that is not header text counts as absent (O2), later values are not read (O9). -/
def protocolVersionText? (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    Option (List U8) :=
  match firstHeaderValue headers Defs.HttpHeader.protocolVersionKey with
  | some v => if isHeaderText v then some v.inner.data.val else none
  | none => none

/-- **A version text from 2026-07-28 on**: not below `"2026-07-28"` in the byte order of `str`
(`version >= ProtocolVersion::V_2026_07_28.as_str()`, line 689; `STANDARD_HEADERS` is that
constant, `model.rs` line 179, line 998). Texts, not versions, are compared (O1): `9`, `3` and
`2026-07-28x` are from 2026-07-28 on, ` 2026-07-28` is not. -/
def atLeastDraftVersion (t : List U8) : Bool :=
  !decide (t < utf8Bytes draftVersion)

/-! ### PH01–PH04, PH09 -/

/-- **Why `validate_header_matches_init_body` refuses** (PH01, lines 640–669), `none` if it
passes: no `MCP-Protocol-Version` value passes (lines 645–647); a first value (O9) that is not
header text is refused whatever the body version (lines 648–653; O3: also valid UTF-8 such as
`é`); a text is compared byte for byte with the body version (line 654; O8), not trimmed. -/
def handshakeHeaderRefusal (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (bodyVersion : List U8) (id : Option model.NumberOrString) : Option ProtocolRefusal :=
  match firstHeaderValue headers Defs.HttpHeader.protocolVersionKey with
  | none => none
  | some v =>
    if isHeaderText v then
      if v.inner.data.val = bodyVersion then none
      else some (.handshakeVersionMismatch id v.inner.data.val bodyVersion)
    else some (.headerNotText id)

/-- **Why `validate_request_protocol_version_meta` refuses** (PH02, lines 671–720), `none` if it
passes: only requests other than the handshake request are checked (lines 675–680; O5). Without a
`_meta` version (line 686): refused with the missing keys of `Defs.Meta.missingRequiredKeys` for
2026-07-28 if the request is `server/discover` (O4) or the header text is from 2026-07-28 on (O1),
else passed. With one: refused without a header text (lines 703–709; O2), else passed exactly when
the header text is the `_meta` version byte for byte (line 710; O8). -/
noncomputable def metaVersionRefusal
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (message : ClientMessage) : Option ProtocolRefusal :=
  match message with
  | .Request jrr =>
    if isHandshakeRequest jrr.request then none
    else
      match metaVersion jrr.request, protocolVersionText? headers with
      | none, header =>
        if isDiscoverRequest jrr.request || header.any atLeastDraftVersion then
          some (.metaMissing jrr.id
            (missingRequiredKeys (requestMeta jrr.request) (utf8Bytes draftVersion)))
        else none
      | some _, none => some (.metaNeedsHeader jrr.id)
      | some s, some t => if t = utf8Bytes s then none else some (.metaVersionMismatch jrr.id t s)
  | _ => none

/-- **Why `validate_required_protocol_header` refuses** (PH03, lines 728–752), `none` if it
passes: only with `stateless_protocol_metadata_required` (lines 733–735), only requests other than
the handshake request (lines 736–743), and only without any `MCP-Protocol-Version` value (line
744, `contains_key`: any value counts, also one that is not text or is empty, O2). -/
def requiredHeaderRefusal (config : StreamableHttpServerConfig)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (message : ClientMessage) : Option ProtocolRefusal :=
  if !config.stateless_protocol_metadata_required then none
  else
    match message with
    | .Request jrr =>
      if isHandshakeRequest jrr.request then none
      else if (firstHeaderValue headers Defs.HttpHeader.protocolVersionKey).isSome then none
      else some (.headerRequired jrr.id)
    | _ => none

/-- **Why `validate_required_protocol_meta` refuses** (PH04, lines 761–785), `none` if it passes:
only with `stateless_protocol_metadata_required` (lines 765–767), only requests other than the
handshake request and `server/discover` (lines 768–776; O4), and only without a `_meta` version
(line 777: any JSON string counts, `""` included; a version that is not a string does not). -/
noncomputable def requiredMetaRefusal (config : StreamableHttpServerConfig)
    (message : ClientMessage) : Option ProtocolRefusal :=
  if !config.stateless_protocol_metadata_required then none
  else
    match message with
    | .Request jrr =>
      if isHandshakeRequest jrr.request || isDiscoverRequest jrr.request then none
      else if (metaVersion jrr.request).isSome then none
      else some (.metaRequired jrr.id)
    | _ => none

/-- **The message carries a per-request protocol version** (PH09, lines 469–476): a request (the
handshake request included, O11) with a `_meta` version; never a notification, a response or an
error. -/
noncomputable def hasMetaVersion : ClientMessage → Bool
  | .Request jrr => (metaVersion jrr.request).isSome
  | _ => false

/-! ### PH08 -/

/-- **The version of a handshake request and its id** (lines 538–544): the bytes of
`init.params.protocol_version.as_str()` (`Defs.Meta.versionBytes`) and the request's id. -/
def handshakeVersion? : ClientMessage → Option (List U8 × model.NumberOrString)
  | .Request jrr =>
    match jrr.request with
    | .InitializeRequest r => some (Defs.Meta.versionBytes r.params.protocol_version, jrr.id)
    | _ => none
  | _ => none

/-- **The lifecycle decision of `is_legacy_request`** after its checks, for a message that is not a
handshake request (lines 562–587): the discover lifecycle (not legacy) if the message is a request
whose stored `_meta` misses none of the keys required for 2026-07-28 (lines 562–570; O16, whatever
its version); otherwise legacy exactly when the version sorts before `2026-07-28` as text (O1;
`uses_legacy_lifecycle`, `service.rs` lines 201–206, with `has_initialize`, `model.rs` lines
230–232, `NO_INITIALIZE` = `V_2026_07_28`, line 183). The version is the request's `_meta` version
(lines 572–575), else the text of the first header value (lines 576–582; decoded as a
`ProtocolVersion`, whose text is the header text; O9), else `2025-03-26` (line 583; O13). -/
noncomputable def legacyLifecycle (message : Option ClientMessage)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) : Bool :=
  let request? : Option model.ClientRequest :=
    match message with
    | some (.Request jrr) => some jrr.request
    | _ => none
  let discover : Bool :=
    match request? with
    | some r => (missingRequiredKeys (requestMeta r) (utf8Bytes draftVersion)).isEmpty
    | none => false
  let version : List U8 :=
    match request?.bind metaVersion with
    | some s => utf8Bytes s
    | none => (protocolVersionText? headers).getD (utf8Bytes "2025-03-26")
  !discover && decide (version < utf8Bytes draftVersion)

/-- **The answer of `is_legacy_request`** (PH08, lines 531–588), in the Rust order of its checks:
1. TR14 (`protocolVersionRejection`, line 536) with `allow_unknown` the answer of PH09
   (`hasMetaVersion`, line 535): its 400 text response (TRSR-A8, TRSR-A9);
2. for a handshake request, PH01 with the body version and the request's id (lines 538–546);
3. for a message, PH02 (line 547);
4. a handshake request is legacy (lines 554–560; O13, whatever its version);
5. otherwise `legacyLifecycle` (lines 562–587).
Without a message only 1 and 5 apply. -/
noncomputable def legacyRequestAnswer (message : Option ClientMessage)
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    core.result.Result Bool ErrorResponse :=
  match protocolVersionRejection headers (message.any hasMetaVersion) with
  | some body => .Err { head := badRequestHead, bodyValue := ExtModel.textBody body }
  | none =>
    match message with
    | none => .Ok (legacyLifecycle none headers)
    | some m =>
      match (handshakeVersion? m).bind
          (fun (v, id) => handshakeHeaderRefusal headers v (some id)) with
      | some r => .Err r.response
      | none =>
        match metaVersionRefusal headers m with
        | some r => .Err r.response
        | none => .Ok ((handshakeVersion? m).isSome || legacyLifecycle (some m) headers)

/-! ### PH11 -/

/-- **The values of the header with the lowercase name `n`**, in `get_all` order
(`HeaderMap::get_all`, `http-1.6.0/src/header/map.rs` lines 940–948: the values of the name, in
insertion order). An independent restatement of the model's `ExtModel.headerValuesOf` for a
lowercase header name, without its `headerNameOf?` (which turns bytes into a header name, `[]` if
they are none); the two agree on `mcp-method`, the only name used here (lines 1014–1018). -/
def headerValues (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (n : List U8) : List http.header.value.HeaderValue :=
  (headers.entries.filter (fun e => decide (e.1.text.val = n))).map Prod.snd

/-- **The gate of `validate_standard_headers`** (PH11, lines 995–1001): the first
`MCP-Protocol-Version` value is header text from 2026-07-28 on (O1). Absent, not text (also valid
UTF-8 such as `2026-07-28é`) or before it: nothing below is checked (O9, O10). -/
def standardHeadersRequired (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    Bool :=
  (protocolVersionText? headers).any atLeastDraftVersion

/-- **Why the handshake branch of `validate_standard_headers` refuses** (PH11, lines 1004–1035),
`none` if it passes: no `Mcp-Method` value passes (lines 1014–1017); two or more are refused, even
identical ones (lines 1018–1024; O9); one value must be the method name byte for byte (line 1025;
O8: not `Initialize`, nor with a space; the sensitive flag is not compared). -/
def handshakeMethodRefusal (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (id : model.NumberOrString) : Option ProtocolRefusal :=
  match headerValues headers (utf8Bytes "mcp-method") with
  | [] => none
  | [v] =>
    if v.inner.data.val = utf8Bytes Defs.ModelRest.initializeMethod then none
    else some (.methodMismatch id v.inner.data.val)
  | _ :: _ :: _ => some (.multipleMethods id)

/-- **The answer of `validate_standard_headers`** (PH11, lines 990–1059) for the schema argument
`schema` of the checks: `Ok(())` below the gate (`standardHeadersRequired`, lines 995–1001; O10);
for a handshake request the handshake branch (`handshakeMethodRefusal`, lines 1004–1035); for
another request (with its id, line 1037; `server/discover` included) and for a notification (no id,
line 1039; O5, O18) the outcome of the opaque `ExtModel.standardHeadersOutcome` (lines 1043–1058):
`Ok(())` for `none`, else -32020 with the reason; a response or an error passes (line 1040). -/
noncomputable def standardHeadersAnswer
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (message : ClientMessage)
    (schema : Option JsonObject) : core.result.Result Unit ErrorResponse :=
  if !standardHeadersRequired headers then .Ok ()
  else
    let tail (id : Option model.NumberOrString) : core.result.Result Unit ErrorResponse :=
      match ExtModel.standardHeadersOutcome headers message schema with
      | none => .Ok ()
      | some reason => .Err (ProtocolRefusal.standardHeaders id reason).response
    match message with
    | .Request jrr =>
      if isHandshakeRequest jrr.request then
        protocolCheckResult (handshakeMethodRefusal headers jrr.id)
      else tail (some jrr.id)
    | .Notification _ => tail none
    | .Response _ => .Ok ()
    | .Error _ => .Ok ()

/-- **The tail of `validate_standard_headers` runs**: the message is a request other than the
handshake request, or a notification (lines 1003–1041). -/
def reachesStandardHeadersTail : ClientMessage → Bool
  | .Request jrr => !isHandshakeRequest jrr.request
  | .Notification _ => true
  | _ => false

/-! ### Premises -/

/-- **(K) The keys of a request's stored `_meta` fit a slice** (`Defs.Meta.KeysFit`, the premise of
Y14 `protocol_version` and Y22 `missing_required_keys`, whose model of `Map::get` borrows the keys
it compares). For a notification, a response or an error nothing is required. Every Rust map meets
it; a size bound on the opaque stored `_meta` of the statement's own request, allowed by PHD16, and
nothing else about that value. -/
def MetaKeysFit (message : ClientMessage) : Prop :=
  ∀ jrr, message = .Request jrr → KeysFit (requestMeta jrr.request)

/-- **(V) A JSON string stored as a request's `_meta` version fits a slice**
(`Defs.Meta.StringAtFits`: the bound of `ProtocolVersion::as_str` on the owned text that
`protocol_version()` returns for a version that is not one of the five known ones, lines 710 and
`model.rs` 230–232). Every Rust `String` meets it; allowed by PHD16 as (K). -/
def MetaVersionFits (message : ClientMessage) : Prop :=
  ∀ jrr, message = .Request jrr →
    StringAtFits (requestMeta jrr.request) Defs.Meta.protocolVersionKey

/-- **(H) The version of a handshake request fits a slice and, if borrowed, is UTF-8**
(`Defs.Meta.VersionFits`, the bound of `as_str` at line 543; UTF-8 for the copy of the body text
into the PH01 message, line 663). Every Rust `ProtocolVersion` meets it. -/
def HandshakeVersionFits (message : ClientMessage) : Prop :=
  ∀ jrr r, message = .Request jrr → jrr.request = .InitializeRequest r →
    VersionFits r.params.protocol_version ∧
      ∀ b, r.params.protocol_version = .Borrowed b → ExtModel.IsUtf8 b.val

end Defs.Tower
