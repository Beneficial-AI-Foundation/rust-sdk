/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Mathlib.Data.List.DropRight
public import Rmcp.Types
public import Rmcp.FunsExternal
public import Defs.Bytes
public import Proofs.Defs.AuthMetadata
public import Proofs.Defs.Text
public import Proofs.Defs.Tower

@[expose] public section

/-!
# Definitions for the internal `Host` and `Origin` allowlist statements (TR20–TR26)

Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`, drafter B) on 2026-12-10 for the
specification stage of the `transport/` cycle (round 1 and its fixes; moved here from the draft in
the round-2 fixes, lead decision under human decision TRD14, accepted (TRD17)). Spec owner: Hoang Le
Truong. Signed off by the spec owner on 2026-12-10 (TRD16); this module docstring and the docstrings
of `allowedAuthority` and `originValue?` were reworded for the exact `Authority` model, accepted by
the spec owner (HVD5); the definitions are unchanged. Imported from the `Proofs` root since the
sign-off. Used only by internal statements (TR20–TR26, all private functions of `tower.rs`, proved
in `formal/proofs/Proofs/Transport/TransportClient.lean` and restated in
`formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`), hence a `Proofs` module
(human decision 2026-11-24). The namespace is `Defs.Tower`, that of `Proofs.Defs.Tower` (T07, T08)
and `Proofs.Defs.TowerHttp` (TR11–TR14, TR19), so the statements name these definitions as
`Defs.Tower.…` wherever the module lives; the separate module keeps the allowlist vocabulary, which
builds on the opaque `Uri` functions and the exact `Authority` functions, apart from the media-type
and header vocabulary of `Proofs.Defs.TowerHttp`.

Written from `tower.rs` (upstream lines 1068–1230; patched lines 1225–1395 of the copy with
translation patches 01–23, which patch 27 moves; hunks A1–A3, O1–O3), `rust-src` of
`nightly-2026-11-25` (`core/src/str/mod.rs`) and the signed-off definitions
`Defs.Tower.defaultPort` (T07) and `Defs.AuthMetadata.trimUnicodeWhitespace` (A07). Not copied
from the models of the `prim` functions, with these reused trusted functions:

* the opaque URI functions `ExtModel.uriTryFrom`, `uriSchemeStr`, `uriAuthority` (TRD3;
  necessarily, they have no other definition). They appear only unopened; each definition branches
  on their (joint) outcomes and gives a result for every combination (TRD9);
* the `Authority` functions `ExtModel.authorityTryFrom`, `authorityHost`, `authorityPortU16`, exact
  models of `http` 1.6.0 since human decision HVD3 of 2026-12-17 (opaque when these definitions were
  signed off, TRD3). The definitions are unchanged. `allowedAuthority` and `hostIsAllowed` (TR22,
  TR23) now rest on the exact models of `Authority::try_from`, `host` and `port_u16`: these decide
  which entries of `allowed_hosts` parse, and their host and port. `originValue?`, `allowedOrigin?`
  and `originIsAllowed` (TR24–TR26) still depend on the opaque `Uri` functions and now rest on the
  exact models of `host` and `port_u16`. Before, only this was assumed of the three functions: they
  return without a panic, and their answer depends on their argument alone;
* `ExtModel.trimWhitespace`, the byte-level model of `str::trim` (the model of `prim::trim`), in
  `originValue?` and `allowedOrigin?` (TR24, TR25), on the `Str` argument, which may hold bytes
  that are not UTF-8 in Lean: kept by the spec owner's decision TRD15 of 2026-12-10 ("keep model
  reuse"; TR24 and TR25 stay on the trusted trim model). The precedent is the signed-off A07
  `Defs.AuthMetadata.metadataCandidate`, which trims its value with the same model. The law
  `trimWhitespace_utf8Bytes` (`Proofs.External.Auth`) ties the model to the char-level
  `Defs.AuthMetadata.trimUnicodeWhitespace` on UTF-8 bytes, so for every Rust `&str` the two
  agree.

`allowedAuthority` (TR22) trims with the char-level `Defs.AuthMetadata.trimUnicodeWhitespace` (its
argument is UTF-8 by premise). The ASCII-case comparison with `null` is
`Defs.Text.eqIgnoreAsciiCase` (`str::eq_ignore_ascii_case`), not a model. -/

open Aeneas Aeneas.Std

namespace Defs.Tower

/-- **`str::trim_matches(c)`** for one char `c`, on a string: without its leading and trailing
repetitions of `c` (`core/src/str/mod.rs` lines 2397–2414: the searcher rejects from the front,
then from the back). -/
def trimChar (c : Char) (s : String) : String :=
  String.ofList ((s.toList.dropWhile (· == c)).rdropWhile (· == c))

/-- **A normalized host** (TR20 `normalize_host`, upstream `tower.rs` lines 1068–1072, patched
1225–1228, hunk A1): every leading and trailing `[` removed, then every leading and trailing `]`,
then ASCII `A`–`Z` lowercased (`str::to_ascii_lowercase`, `alloc/src/str.rs` lines 905–910; Lean's
`Char.toLower` maps exactly `A`–`Z`). Other chars, including non-ASCII uppercase letters, are kept.
Both trims act at both ends (TRSR-B8). -/
def normalizeHost (s : String) : String :=
  (trimChar ']' (trimChar '[' s)).map Char.toLower

/-- **The authority an allowlist entry denotes** (TR22 `parse_allowed_authority`, upstream lines
1087–1098, patched 1243–1255, hunk A2), for the entry text `s`: `none` if `s` trimmed (`str::trim`,
`Defs.AuthMetadata.trimUnicodeWhitespace`) is empty (line 1089); otherwise, if `Authority::try_from`
accepts the trimmed text (`ExtModel.authorityTryFrom`, exact since HVD3; opaque when signed off,
TRD3), its host normalized and its port (line 1094); otherwise the whole trimmed text normalized as
a host, with no port (line 1097, TRSR-B9). Branches on the outcome of `authorityTryFrom` and gives a
result for each. -/
def allowedAuthority (s : String) :
    Option rmcp.transport.streamable_http_server.tower.NormalizedAuthority :=
  let t := Defs.AuthMetadata.trimUnicodeWhitespace s
  if t = "" then none
  else
    match ExtModel.authorityTryFrom (Defs.utf8Bytes t) with
    | .Ok a =>
      some { host := normalizeHost (ExtModel.authorityHost a).val,
             port := ExtModel.authorityPortU16 a }
    | .Err _ => some { host := normalizeHost t, port := none }

/-- **An allowed authority admits a host** (the `any` closure of TR23, upstream lines 1108–1114,
patched 1265–1274): the hosts are equal strings and, if the entry has a port, the host has the
same port; an entry without a port admits every port, and an entry with a port does not accept a
host without one (no default port is applied, TRSR-B13). -/
def authorityAdmits (entry host : rmcp.transport.streamable_http_server.tower.NormalizedAuthority) :
    Bool :=
  entry.host == host.host &&
    match entry.port with
    | none => true
    | some port => host.port == some port

/-- **A host passes the `Host` allowlist** (TR23 `host_is_allowed`, upstream lines 1100–1115,
patched 1257–1275, hunk A3): every host for an empty list (line 1101, TRSR-B10); otherwise some
entry denotes an authority (`allowedAuthority`) that admits it (`authorityAdmits`); entries that
denote none are skipped. -/
def hostIsAllowed (host : rmcp.transport.streamable_http_server.tower.NormalizedAuthority)
    (entries : List String) : Bool :=
  entries.isEmpty ||
    entries.any (fun e =>
      match allowedAuthority e with
      | none => false
      | some a => authorityAdmits a host)

/-- **The origin an `Origin` value denotes** (TR24 `parse_origin_value`, upstream lines 1127–1143,
patched 1287–1304, hunk O1), for the value bytes `value`: trimmed of `White_Space` (`str::trim`;
`ExtModel.trimWhitespace`, its byte-level model, defined on every `Str`); `none` if empty (line
1129); `Null` if it equals `null` ignoring ASCII case (line 1132, `str::eq_ignore_ascii_case`,
`Defs.Text.eqIgnoreAsciiCase`); otherwise, through the opaque URI functions (TRD3): `none` if
`Uri::try_from` fails, or the URI has no scheme or no authority (lines 1135–1137); else the scheme
with ASCII `A`–`Z` lowercased, the normalized host and the port of the authority (lines 1138–1142;
the host and the port are those of the exact `Authority` model since HVD3). Path, query and user
information of the value are not looked at (TRSR-B11). Branches on the joint outcome of
`uriTryFrom`, `uriSchemeStr`, `uriAuthority` and gives a result for each (TRD9). -/
def originValue? (value : List U8) :
    Option rmcp.transport.streamable_http_server.tower.NormalizedOrigin :=
  let v := ExtModel.trimWhitespace value
  if v = [] then none
  else if Defs.Text.eqIgnoreAsciiCase v (Defs.utf8Bytes "null") then some .Null
  else
    match ExtModel.uriTryFrom v with
    | .Err _ => none
    | .Ok u =>
      match ExtModel.uriSchemeStr u, ExtModel.uriAuthority u with
      | some scheme, some a =>
        some (.Tuple (scheme.val.map Char.toLower) (normalizeHost (ExtModel.authorityHost a).val)
          (ExtModel.authorityPortU16 a))
      | _, _ => none

/-- **The allowed origin an allowlist entry denotes** (TR25 `parse_allowed_origin`, upstream
lines 1183–1208, patched 1344–1370, hunk O2), for the entry bytes `value`, trimmed
(`ExtModel.trimWhitespace`): if it ends with `:*` (line 1185), the rest parsed by `originValue?`
(which trims again, TRSR-B12) must be a tuple without a port, which becomes a tuple with port
`Any`; any other outcome, including `Null`, gives `none` (lines 1186–1198). Otherwise the parse of
the trimmed entry: `Null` stays `Null`, a tuple keeps its port as `Exact` or, without one, gets
`Unspecified` (lines 1200–1207); `none` stays `none`. -/
def allowedOrigin? (value : List U8) :
    Option rmcp.transport.streamable_http_server.tower.AllowedOrigin :=
  let v := ExtModel.trimWhitespace value
  if Defs.utf8Bytes ":*" <:+ v then
    match originValue? (v.take (v.length - 2)) with
    | some (.Tuple scheme host none) => some (.Tuple scheme host .Any)
    | _ => none
  else
    match originValue? v with
    | none => none
    | some .Null => some .Null
    | some (.Tuple scheme host port) =>
      some (.Tuple scheme host
        (match port with
         | none => .Unspecified
         | some p => .Exact p))

/-- **An allowed origin admits an origin** (the inner `match` of TR26, upstream lines 1214–1229,
patched 1377–1392): `Null` admits `Null`; a tuple admits a tuple with the same scheme and host
strings whose port it matches (`AllowedPort::matches`, T08: `Any` and `Unspecified` match every
port, `Exact p` matches when the origin's port, or else the default port of its scheme,
`Defs.Tower.defaultPort` (T07), is `p`); a `Null` and a tuple never match each other. -/
def originAdmits : rmcp.transport.streamable_http_server.tower.AllowedOrigin →
    rmcp.transport.streamable_http_server.tower.NormalizedOrigin → Bool
  | .Null, .Null => true
  | .Tuple aScheme aHost aPort, .Tuple oScheme oHost oPort =>
    aScheme == oScheme && aHost == oHost &&
      match aPort with
      | .Any => true
      | .Unspecified => true
      | .Exact p => (oPort <|> defaultPort (Defs.utf8Bytes oScheme)) == some p
  | _, _ => false

/-- **An origin passes the `Origin` allowlist** (TR26 `origin_is_allowed`, upstream lines
1210–1230, patched 1372–1395, hunk O3): some entry denotes an allowed origin (`allowedOrigin?`
of its bytes) that admits it (`originAdmits`); entries that denote none are skipped. An empty list
admits nothing (TRSR-B14; its caller `validate_origin_header`, upstream lines 1357–1363, returns
`Ok` for an empty list before calling it, unless `config.validate_empty_origin_allowlist` is
set). -/
def originIsAllowed (origin : rmcp.transport.streamable_http_server.tower.NormalizedOrigin)
    (entries : List String) : Bool :=
  entries.any (fun e =>
    match allowedOrigin? (Defs.utf8Bytes e) with
    | none => false
    | some a => originAdmits a origin)

end Defs.Tower
