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
public import Proofs.Defs.Net
public import Proofs.Defs.MetadataResolver
public import Proofs.Defs.Text

@[expose] public section

/-!
# Definitions for the internal enterprise-managed authorization statements (EM01–EM04, EMC1–EMC6)

The 10 definitions of the statements about `validate_endpoint` (EM01), `Resource::is_exact` (EM04),
`parse_scope` (EM03) and `is_scope_token` (EM02) of `crates/rmcp/src/transport/auth/enterprise.rs`
and their companions EMC1–EMC6. Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on
2026-12-22 and 2026-12-23; signed off by the spec owner (Hoang Le Truong) on 2026-12-23 with the
statements (decision EMD16) as the definitions section of the draft
`formal/specs/Drafts/Enterprise.lean` at `382b783`, from which the definitions and their docstrings
are copied byte for byte (checked mechanically). Used only by internal statements, proved in
`formal/proofs/Proofs/Transport/Enterprise.lean` and restated in
`formal/proofs/Proofs/Internal/Transport/Auth/Enterprise.lean`, hence a `Proofs` module (human
decision 2026-11-24), Lean namespace `Defs.Enterprise`. A bare line number is a line of
`enterprise.rs` at upstream `7caec76`; O1–O25 are the observations of
`formal/trusted/evidence/README.md`, "Observations for the owner (patch 28)".

Reused, not copied: `Defs.utf8Bytes` (`specs/Defs/Bytes.lean`); `Defs.Net.inPrefix`,
`Defs.Net.ipv4Value`, `Defs.Net.ipv6Value`, `Defs.Net.ipv6Loopback` (`::1/128`); from
`Defs.MetadataResolver`: `ipv4LoopbackPrefix` (`127.0.0.0/8`); from `Defs.Text`: `eqIgnoreAsciiCase`
(`str::eq_ignore_ascii_case`; `Proofs/Defs/Text.lean`, TRD14, TRD16; EMD15).
`Defs.MetadataResolver.isLoopbackHost` is not reused: it also counts the names ending in
`.localhost` and drops trailing dots (`auth.rs` lines 1401–1410), which EM01 does not (O2).

Trusted names that these definitions rest on: the opaque `ExtModel.urlParse`, `urlHost`,
`urlScheme`, `urlUsername`, `urlPassword` and `urlFragment`, used only unopened (EMD7). -/

open Aeneas Aeneas.Std Result
open rmcp

namespace Defs.Enterprise

open Defs (utf8Bytes)
open Defs.Net (inPrefix ipv4Value ipv6Value ipv6Loopback)
open Defs.MetadataResolver (ipv4LoopbackPrefix)
open Defs.Text (eqIgnoreAsciiCase)
open rmcp.transport.auth.enterprise (EmaError Resource)

/-! ### EM01: the endpoint check -/

/-- **The error of a value that does not parse** (EM01, line 563: `Url::parse(value).map_err(|_|
EmaError::InvalidRequest("invalid endpoint URL"))?`): the same error for every parse error. -/
def invalidEndpointUrl : EmaError :=
  .InvalidRequest (toStr "invalid endpoint URL")

/-- **The error of a parsed URL that the policy refuses** (EM01, lines 575–577). -/
def endpointNotAllowed : EmaError :=
  .InvalidRequest (toStr "endpoint must use HTTPS or HTTP loopback without userinfo or fragments")

/-- **A loopback host of EM01** (lines 564–569, the `match url.host()`): a domain equal to
`localhost` ignoring ASCII letter case (`host.eq_ignore_ascii_case("localhost")`, line 565,
`eqIgnoreAsciiCase`: no other name, no trailing dot, no subdomain; O2), an IPv4 address in
`127.0.0.0/8` (`Ipv4Addr::is_loopback`, line 566; `core/src/net/ip_addr.rs` lines 781–783; O3), the
IPv6 address `::1` (`Ipv6Addr::is_loopback`, line 567; `ip_addr.rs` lines 1616–1618; O4); no host is
not loopback (line 568). The argument is the host of the URL as `Url::host` returns it; which hosts
a URL string gives (the parser lowercases a domain and reads the other IPv4 notations) is the
parser's (O2, O3). -/
def isEndpointLoopback : Option (url.host.Host Str) → Bool
  | none => false
  | some (.Domain d) => eqIgnoreAsciiCase d.val (utf8Bytes "localhost")
  | some (.Ipv4 a) => inPrefix ipv4LoopbackPrefix (ipv4Value a.addrOctets.val)
  | some (.Ipv6 a) => inPrefix ipv6Loopback (ipv6Value a.addrSegments.val)

/-- **A parsed URL that EM01 accepts** (lines 570–573): the scheme, byte for byte as `Url::scheme`
returns it (line 570; the parser lowercases the scheme, O1), is `https`, or it is `http` and the
host is loopback (`isEndpointLoopback`); and the username is empty (line 571), there is no password
(line 572) and no fragment (line 573; also not an empty one, O8). For `https` the host does not
change the result (O25), although `url.host()` is read and `loopback` computed for every parsed URL
(lines 564–569); a query and a port are not read (O9). Written on the opaque values of `url 2.5.9`,
unopened (EMD7). -/
def isAllowedEndpoint (u : url.Url) : Bool :=
  (decide ((ExtModel.urlScheme u).val = utf8Bytes "https") ||
      (decide ((ExtModel.urlScheme u).val = utf8Bytes "http") &&
        isEndpointLoopback (ExtModel.urlHost u))) &&
    (ExtModel.urlUsername u).val.isEmpty && (ExtModel.urlPassword u).isNone &&
    (ExtModel.urlFragment u).isNone

/-- **The result of EM01 for the bytes `value`** (lines 562–580), in the Rust order: the parse error
when `Url::parse` refuses the value (line 563; `ExtModel.urlParse`, opaque: which values parse is
not stated, O5); otherwise `Ok(())` when the parsed URL is accepted (`isAllowedEndpoint`, lines
570–573, 579) and the refusal `endpointNotAllowed` when it is not (lines 575–577). -/
def endpointCheck (value : List U8) : core.result.Result Unit EmaError :=
  match ExtModel.urlParse value with
  | .Err _ => .Err invalidEndpointUrl
  | .Ok u => if isAllowedEndpoint u then .Ok () else .Err endpointNotAllowed

/-! ### EM04: the exact resource -/

/-- **Whether a resource claim is exactly the expected text** (EM04 `Resource::is_exact`, lines
590–595): a `Single` value equal to it byte for byte (`value == expected`, line 592); a `Multiple`
list of exactly one value, equal to it byte for byte (`values.as_slice() == [expected]`, line 593).
Nothing is trimmed or case-folded (O15); an empty list, or the value with another or twice, is not
exact (O14). -/
def isExactResource : Resource → List U8 → Bool
  | .Single v, expected => decide (utf8Bytes v = expected)
  | .Multiple vs, expected => decide (vs.val.map utf8Bytes = [expected])

/-! ### EM02, EM03: scope tokens and the scope text -/

/-- **A scope-token byte** (EM02, line 742: `b'!' | b'#'..=b'[' | b']'..=b'~'`): 0x21 and the ranges
0x23–0x5B and 0x5D–0x7E, the `NQCHAR` of RFC 6749 section 3.3 (printable ASCII except the space, `"`
and `\`). -/
def isNqchar (b : U8) : Bool :=
  b.val = 0x21 || (0x23 ≤ b.val && b.val ≤ 0x5B) || (0x5D ≤ b.val && b.val ≤ 0x7E)

/-- **A scope token** (EM02 `is_scope_token`, lines 738–743): non-empty (line 739), every byte a
scope-token byte (lines 740–742; no space, `"`, `\`, control or non-ASCII byte, O10). -/
def isScopeToken (scope : List U8) : Bool :=
  !scope.isEmpty && scope.all isNqchar

/-- **The parts of a scope text** (EM03, lines 733–734: `scope.split(' ')`): the byte lists between
the space bytes (0x20), in order, with the empty parts that leading, trailing or doubled spaces
give; one part for a text without a space, `[[]]` for the empty text (Lean's `List.splitOn`). Only
the space separates: a tab, a newline or a no-break space stays inside its part (O13). -/
def scopeParts (scope : List U8) : List (List U8) :=
  scope.splitOn 32#u8

/-- **A well-formed scope text** (EM03, line 734): every part is a scope token
(`scopes.iter().all(|s| is_scope_token(s))`, on the set, which holds the same texts as the parts)
and no two parts are equal (`scopes.len() == scope.split(' ').count()`: the set has as many elements
as there are parts exactly when no part repeats; O12). The empty text and leading, trailing or
doubled spaces give an empty part, which is not a token (O11). -/
def isWellFormedScope (scope : List U8) : Bool :=
  (scopeParts scope).all isScopeToken && decide (scopeParts scope).Nodup

end Defs.Enterprise
