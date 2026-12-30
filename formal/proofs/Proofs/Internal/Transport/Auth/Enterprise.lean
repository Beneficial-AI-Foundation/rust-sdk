/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Bytes
public import Proofs.Defs.Enterprise
public import Proofs.Transport.Enterprise

@[expose] public section

/-!
# Internal spec file for `transport/auth/enterprise.rs` (EM01–EM04, EMC1–EMC6)

| ID | Function | Statement | Guarantee | Premises |
|---|---|---|---|---|
| EM01 | `validate_endpoint` | `validate_endpoint_spec` | `endpointCheck`: the parse error exactly when `Url::parse` fails; else `Ok(())` exactly for `https`, or `http` to a loopback host, with an empty username, no password and no fragment; else the refusal | none |
| EM04 | `Resource::is_exact` | `Resource.is_exact_spec` | `isExactResource`: `Single v` iff `v` equals the expected text; `Multiple vs` iff `vs` is exactly that one text | none |
| EM03 | `parse_scope` | `parse_scope_spec` | `some` exactly when every part between spaces is a scope token and no part repeats (`isWellFormedScope`); then the elements are the parts, up to order | none |
| EM02 | `is_scope_token` | `is_scope_token_spec` | `isScopeToken`: non-empty, every byte `NQCHAR` (0x21, 0x23–0x5B, 0x5D–0x7E) | none |
| EMC1 | EM01 | `validate_endpoint_isEndpointLoopback_of_eq_ok` | an accepted `http` endpoint has a loopback host (only for calls that return `Ok(())`) | the case; a successful call |
| EMC2 | EM01 | `validate_endpoint_eq_ok_of_https` | an `https` URL with no userinfo and no fragment is accepted, whatever its host (O25) | the case |
| EMC3 | EM03 | `parse_scope_mem_iff` | the membership form: on `some`, a text is an element exactly when it is a part, the elements are pairwise distinct, and each is a scope token | none |
| EMC4 | EM03 | `parse_scope_empty` | the empty string gives `None` (O11) | none |
| EMC5 | EM04 | `Resource.is_exact_multiple_nil` | an empty `Multiple` is never exact (O14) | the case |
| EMC6 | EM01 | `validate_endpoint_eq_ok_iff` | the three outcomes of EM01 as three equivalences: `Ok(())` iff the value parses to an accepted URL, the parse error iff it does not parse, the refusal iff it parses to a URL that is not accepted | none |

The 10 statements of the enterprise-managed authorization cycle, all internal (the four targets are
private), signed off by the spec owner (Hoang Le Truong) on 2026-12-23 with their theorem docstrings
(decision EMD16; the draft `formal/specs/Drafts/Enterprise.lean` at `382b783`, removed at
incorporation), which are reproduced unchanged; drafted by AI (Claude Code `mcp-spec`,
`claude-opus-5-5`) on 2026-12-22, with the fixes of spec review rounds 1–5 and the follow-up review
on 2026-12-23. Under them, signed off at the translation stage (human decision EMD12): translation
patch 28 (hunks E1 and S1 with the module `prim`), the opaque constants `ExtModel.urlUsername` and
`ExtModel.urlPassword` with the models of EMD4, the model law
`Proofs.External.Enterprise.is_scope_token_eq_isScopeToken` (EMD6) and the review rules of the seven
opaque `url` values (EMD7) and of the set of scopes (EMD8) of `formal/docs/TRUSTED_BASE.md`.
Definitions: `Defs.Enterprise` (`formal/proofs/Proofs/Defs/Enterprise.lean`). Index of all
guarantees: `formal/specs/README.md`.

EMC1–EMC6 are kept by human decision EMD15 (EMC6 added by it); each follows from the statement it
names (said in its docstring). In Rust source order the targets are EM01 (562–580), EM04 (590–595),
EM03 (732–736) and EM02 (738–743); the statements below follow it.

**Targets** (human decision EMD1) of `crates/rmcp/src/transport/auth/enterprise.rs` at upstream
`7caec76`, all private (`fn` without `pub`; `Resource` is a private `enum`). Linkage: `patch-28` for
EM01 (hunk E1) and EM03 (hunk S1, the module `prim`); `ORIGINAL` (certified by
`scripts/check-original-linkage.sh`, locally and on GitHub CI) for EM02 and EM04 (the statements
of EM01 and EM03 are about the copy with translation patch 28, not about the unmodified source).

**Line citations.** A bare line number is a line of `enterprise.rs` at upstream `7caec76`. "Patched"
lines are those of the copy with patches 01–28, which are the `Source:` lines of `Rmcp/Funs.lean`:
EM01 565–585, EM04 595–600, EM03 738–742 and EM02 744–749; the `prim` functions of EM03 are at
829–831, 834–836 and 839–841, the `Source:` lines of their models in
`formal/trusted/Rmcp/FunsExternal.lean`. `core` and `std` lines are those of the `rust-src` of the
pinned Rust `nightly-2026-11-25`; `url` lines those of `url` 2.5.9.

**Translated configuration** (the statements hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client`, `auth` and
`auth-enterprise-managed` (plan Section 15, human decisions H1 and EMD2; the module is compiled only
with the last, upstream `transport/auth.rs` lines 32–33), with `overflow-checks=true` and
`debug-assertions=true`; Charon 0.1.343, Aeneas `nightly-2026.12.24-e70d34e`, Rust
`nightly-2026-11-25` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`); the
copy with translation patches 01–28. Not translated, recorded as not covered (EMD1; the list of
`formal/trusted/evidence/README.md`, "Enterprise-managed checks", with each item named):
`EmaClientAuthentication::validate` (a trait object in the variant `JwtAssertion`, not
translatable), `IdJagResponse::validate`, `ResourceTokenResponse::validate`, `unix_time`,
`Resource::deserialize_present`, `EmaSubjectToken::{secret, token_type}`, the constructors and
builders (`EmaClientAssertion::new`, `EmaAuthorizationServer::{new, with_client_authentication}`,
`EmaExchangeRequest::{new, new_with_id_token, with_scopes}`), the accessors `EmaIdJag::{assertion,
scopes}`, the `Debug` impls, the derived `Clone` impls (`EmaClientAuthentication`,
`EmaAuthorizationServer`, `EmaAccessToken`, `EmaExchangeStage` with its `Copy`), the derived
`Deserialize`, `PartialEq` and `Eq` impls, the `Display` and `std::error::Error` impls of `EmaError`
(`thiserror`) and all async code (`EmaExchangeRequest::{exchange_id_jag, exchange}`,
`EmaIdJag::{exchange, exchange_with_clock}`, `post_form` and the trait
`EmaClientAssertionProvider`); of the types of the file only `EmaExchangeStage`, `EmaError` and
`Resource` are translated, and none of its three constants.

**Callers** (none translated, EMD1): EM01 by `exchange_id_jag` (lines 250–258, async); EM03 by
`IdJagResponse::validate` (lines 710–712, 720) and `ResourceTokenResponse::validate` (lines
799–800); EM02 by EM03 (line 734, through `prim::all_scope_tokens`, whose model uses the restated
predicate of EMD6) and by `exchange_id_jag` (line 275, `self.scopes.iter().any(|s|
!is_scope_token(s))`, async); EM04 by `IdJagResponse::validate` (lines 685, 704) and
`ResourceTokenResponse::validate` (line 793). The statements make no assumption about the callers.

**What the results are relative to.** EM01: the opaque values of `url 2.5.9`, `ExtModel.urlParse`,
`urlHost`, `urlScheme`, `urlUsername`, `urlPassword` and `urlFragment` (review rule of EMD7): they
appear in `endpointCheck` only unopened, and no statement assumes a fact about them. EMC1 and EMC2
take the case they cover as hypotheses on these values at their own arguments (the value parses to
`u`, with the scheme and the components they name): these select inputs and say nothing about which
strings parse (human decision EMD13); the case has Rust witnesses only (values of the `em_*` tests
of patch 02), as the parser is opaque in Lean. Which strings parse, and to which components, is not
stated: O1–O5 and O8 each join a fact of EM01, stated here on the parsed components
(`isEndpointLoopback`, `isAllowedEndpoint`), to facts of the parser from the tests, recorded in the
evidence README and not stated; O9 (no query or port is read) and O25 (the host does not matter for
`https`, EMC2) are facts of EM01 that the equation states, the strings with a query, a port or a
given host being the parser's. EM03: the order of the elements of the set and its hash builder
`ExtModel.randomState` (review rules "`randomState`" and "`HashSet` order", EMD8): the `some` result
is stated up to order (`List.Perm`), and nothing about the hash builder. EM02 and EM04 are relative
to nothing opaque.

**Premises.** None of the four statements has one, nor have EMC3, EMC4 and EMC6; EMC1, EMC2 and EMC5
take only the case they cover ("the case", EMD13; EMC1 also a call that returns `Ok(())`). Every
model and Aeneas library function that EM01, EM02 and EM04 reach returns `ok` at these calls
(`Url::parse` and the five component readers that EM01 calls, `host`, `scheme`, `username`,
`password` and `fragment`, are `ok` of an opaque value; `str::eq_ignore_ascii_case`, the loopback
tests, `str` and `String` equality, `str::is_empty`, `str::bytes`, `Iterator::all` of `Bytes` (its
closure, line 742, returns on every byte), `Vec::as_slice` and the slice-array equality never fail,
nor do the Aeneas library functions `Result::map_err` (its closure, line 563, returns
`InvalidRequest`) and the two functions of the `?` of line 563, `branch` and `from_residual`); the
models that EM03 reaches return `ok` except in three `fail undef` branches, which EM03 never
reaches: a part of a `Str` is no longer than the `Str` (`strsOfParts`, in `prim::split_space_set`),
the parts are counted only when none is empty, so there are at most `(n + 1) / 2` of them for `n`
bytes (`prim::split_space_count`), and the set has no more elements than parts (`HashSet::len`, a
model of EMD4). So there is no failure companion.

**Exceptions, not premises** (`formal/docs/TRUSTED_BASE.md`; key (N) of "Request-state codec,
top-level public API" in `formal/specs/README.md`, as for TRR01 and PRR01; the key "`url` parser" is
defined here, EMD14; EM02 and EM04 have none):
- **allocation** — allocation failure and capacity overflow (memory convention): EM01 (the parser
  builds the serialization of the URL), EM03 (the table of the set).
- **(N)** — `RandomState::new` panics if the operating system's random source fails: the set of
  EM03, built by `prim::split_space_set` (`collect` into a `HashSet`, whose default hash builder
  calls `RandomState::new`: `std/src/collections/hash/set.rs` lines 1182–1193,
  `std/src/hash/random.rs` lines 149–150); the model gives the set the unknown hash builder
  `ExtModel.randomState` and never fails (bullet "Random source of `RandomState::new`"); accepted as
  exception (N) by human decision EMD14, as for TRR01 (TRRD11) and PRR01 (PRRD9). The random keys
  themselves are covered by the review rules of EMD8.
- **`url` parser** (key defined for this section by human decision EMD14) — a panic inside
  `Url::parse` or the five component readers that EM01 calls (`host`, `scheme`, `username`,
  `password`, `fragment`) is not covered: they are assumed to return without panicking; EM01, EMC2
  and EMC6 (EMC1 needs none: it covers only calls that return `Ok(())`). Sources: the bullets
  "`url::Url::{parse, host, host_str}`" and "`url::Url::{username, password}`" of
  `formal/docs/TRUSTED_BASE.md`; for `scheme` and `fragment`, the patch-06 models `url.Url.scheme`
  and `url.Url.fragment` of `formal/trusted/Rmcp/FunsExternal.lean` (url-2.5.9 `src/lib.rs` lines
  902–904 and 1544–1549, with the `debug_assert!` at line 1546).

**Behaviours recorded** (observations O1–O25 of the translation stage; those named here classified
as recorded behaviours, no bug, by the spec owner on 2026-12-23, EMD17;
`formal/trusted/evidence/README.md`, "Observations for the owner (patch 28)"); the statements
describe the behaviour as it is, and the docstrings say which observation applies where: EM01 O1–O5,
O8 (their EM01 part stated on the parsed components, their parser part not stated), O9 and O25
(stated; O25 as EMC2); EM02 O10; EM03 O11–O13; EM04 O14, O15.

## Provenance

*Proofs.* Each statement is restated as `Theorems.enterprise.<function>` (`_spec` dropped;
`Theorems.enterprise.Resource.is_exact` for the method) and the companions as
`Theorems.enterprise.<name>` with their full names, proved by the spec theorem in
`formal/proofs/Proofs/Transport/Enterprise.lean` and followed by the assumptions its proof depends
on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace of the
function (`theorem _root_.Theorems.…`), so that the statement text is unchanged; statement identity
with the signed-off draft (decision EMD16) was checked mechanically (comments stripped, whitespace
normalised; the docstrings byte for byte).

A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and that
its result satisfies `P`. -/

open Aeneas Aeneas.Std Result
open rmcp

open Defs (utf8Bytes)
open Defs.Enterprise

namespace rmcp.transport.auth.enterprise

/-! ## EM01: `validate_endpoint` (lines 562–580; patched 565–585) -/

/-- **Spec theorem for `rmcp::transport::auth::enterprise::validate_endpoint`** (EM01)

The one result `endpointCheck value.val` for every `&str`, in the Rust order of the checks:
1. `Err(InvalidRequest("invalid endpoint URL"))` exactly when `Url::parse` refuses the value (line
   563);
2. otherwise `Ok(())` exactly when the scheme is `https`, or the scheme is `http` and the host is
   loopback (`localhost` in any ASCII letter case, `127.0.0.0/8` or `::1`; lines 564–570), and the
   username is empty, there is no password and no fragment (lines 571–573);
3. otherwise `Err(InvalidRequest("endpoint must use HTTPS or HTTP loopback without userinfo or
   fragments"))` (lines 575–577).

Relative to the opaque values of `url 2.5.9` (`urlParse`, `urlHost`, `urlScheme`, `urlUsername`,
`urlPassword`, `urlFragment`), unopened, for every outcome of them (EMD7): the statement does not
say which strings parse or what their components are. Recorded (facts of the parser, from the tests,
not stated): O1 (the scheme is compared after the parser lowercased it), O2–O4 (the loopback hosts
after the parser's notations), O5 (the parser's repairs), O8 (an empty userinfo is dropped by the
parser and accepted). Stated by the equation, on the parsed components: the loopback hosts of O2–O4
(`isEndpointLoopback`), the refusal of any username, password or fragment of O8, O9 (a query and a
port are not read) and O25 (with `https` the host does not change the result; EMC2). The host is
read for every parsed URL (lines 564–569), also with `https`.

No premise. Exceptions, not premises: allocation; `url` parser (a panic of `Url::parse` or of the
five component readers `host`, `scheme`, `username`, `password` and `fragment` is not covered;
EMD14). Linkage `patch-28` (hunk E1: the nested patterns of `url.host()` as a nested `match`, the
scheme test as `!url.scheme().eq("https")`, EMD5). Placement: internal (private; called by
`exchange_id_jag`, lines 250–258, async, not translated). -/
theorem _root_.Theorems.enterprise.validate_endpoint (value : Str) :
    validate_endpoint value ⦃ (result : core.result.Result Unit EmaError) =>
      result = endpointCheck value.val ⦄ :=
  rmcp.transport.auth.enterprise.validate_endpoint_spec value

/--
info: 'Theorems.enterprise.validate_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.enterprise.validate_endpoint

/-! ## EM04: `Resource::is_exact` (lines 590–595; patched 595–600) -/

/-- **Spec theorem for `rmcp::transport::auth::enterprise::Resource::is_exact`** (EM04)

`isExactResource self expected.val`: for `Single value`, `true` exactly when the UTF-8 bytes of
`value` equal those of `expected` (line 592); for `Multiple values`, `true` exactly when `values`
has exactly one element and its bytes equal those of `expected` (line 593). Byte comparison: letter
case, a trailing slash and white space at either end of either side count (O15); an empty list, a
list with the value twice, or with another value before or after it, is not exact (O14).

No premise, no exception. Linkage `ORIGINAL`. Placement: internal (private; called by
`IdJagResponse::validate`, lines 685 and 704, and `ResourceTokenResponse::validate`, line 793, not
covered; O7, O19). -/
theorem _root_.Theorems.enterprise.Resource.is_exact (self : Resource) (expected : Str) :
    Resource.is_exact self expected ⦃ (result : Bool) =>
      result = isExactResource self expected.val ⦄ :=
  rmcp.transport.auth.enterprise.Resource.is_exact_spec self expected

/--
info: 'Theorems.enterprise.Resource.is_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.enterprise.Resource.is_exact

/-! ## EM03: `parse_scope` (lines 732–736; patched 738–742) -/

/-- **Spec theorem for `rmcp::transport::auth::enterprise::parse_scope`** (EM03)

The result is `Some` exactly when the scope text is well formed (`isWellFormedScope`, line 734):
every part between the spaces (`scopeParts`, `split(' ')`) is a scope token (`isScopeToken`, EM02)
and no two parts are equal; `None` otherwise (line 735, `then_some`). On `Some`, the elements of the
set are the parts, each once, up to order (`List.Perm` of their bytes with `scopeParts`; EMD8: the
order of the elements is the table order in Rust, unspecified, and is not stated, nor is the hash
builder).

So: `None` for the empty text and for leading, trailing or doubled spaces (O11), for a repeated part
(O12), and for a part with a tab, a newline, a no-break space or any other byte outside `NQCHAR`
(O13; only the space 0x20 separates).

No premise. Exceptions, not premises: (N), `RandomState::new` panics if the operating system's
random source fails (the set of `prim::split_space_set`; accepted by human decision EMD14; its
random keys are covered by the review rules of EMD8, which is why the order and the hash builder are
not stated); allocation (the table of the set). Linkage `patch-28` (hunk S1:
`prim::split_space_set`, `prim::all_scope_tokens`, `prim::split_space_count`, the original
expressions of lines 733–734, Charon-opaque, with models exact up to the order of the set's elements
and its hash builder (EMD4, EMD8); `all_scope_tokens` through `ExtModel.isScopeToken`, which agrees
with EM02 by the model law of EMD6). Placement: internal (private; called by
`IdJagResponse::validate`, lines 710–712 and 720, and `ResourceTokenResponse::validate`, lines
799–800, not covered). -/
theorem _root_.Theorems.enterprise.parse_scope (scope : Str) :
    parse_scope scope ⦃ (result : Option (std.collections.hash.set.HashSet Str
        std.hash.random.RandomState alloc.alloc.Global)) =>
      result.isSome = isWellFormedScope scope.val ∧
      ∀ set, result = some set → (set.elements.map (·.val)).Perm (scopeParts scope.val) ⦄ :=
  rmcp.transport.auth.enterprise.parse_scope_spec scope

/--
info: 'Theorems.enterprise.parse_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.enterprise.parse_scope

/-! ## EM02: `is_scope_token` (lines 738–743; patched 744–749) -/

/-- **Spec theorem for `rmcp::transport::auth::enterprise::is_scope_token`** (EM02)

`true` exactly when the text is non-empty and every byte is 0x21, in 0x23–0x5B or in 0x5D–0x7E
(`isScopeToken`; the `NQCHAR` of RFC 6749 section 3.3: no space, `"`, `\`, control or non-ASCII
byte; O10). The bytes are read one by one, so a multi-byte character is refused by its first byte.

No premise, no exception. Follows from the model law
`Proofs.External.Enterprise.is_scope_token_eq_isScopeToken` (EMD6): `isScopeToken` is
`ExtModel.isScopeToken` written with hexadecimal bounds (the two are equal by `rfl`). Linkage
`ORIGINAL`. Placement: internal (private; called by EM03 through `prim::all_scope_tokens`, line 734,
and by `exchange_id_jag`, line 275, async, not translated). -/
theorem _root_.Theorems.enterprise.is_scope_token (scope : Str) :
    is_scope_token scope ⦃ (result : Bool) => result = isScopeToken scope.val ⦄ :=
  rmcp.transport.auth.enterprise.is_scope_token_spec scope

/--
info: 'Theorems.enterprise.is_scope_token' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.enterprise.is_scope_token

/-! ## Companions (EMC1–EMC6)

Kept by human decision EMD15 (EMC6 added by it); all internal; the docstrings of the targets only
point to them (EM01 to EMC2 for O25). Each follows from the statement it names. -/

/-- **EMC1: an accepted `http` endpoint has a loopback host** (from EM01; line 570): if the value
parses to `u`, the scheme of `u` is `http` and EM01 returns `Ok(())`, then the host of `u` is
`localhost` in any ASCII letter case, an address of `127.0.0.0/8` or `::1`. It covers only calls
that return `Ok(())` (`h_ok`) and does not show that any call succeeds; EM01 shows that every call
returns. EMC6 gives, for every call that returns `Ok(())`, a parsed URL that `isAllowedEndpoint`
accepts; with it, this fact needs no hypothesis beyond the scheme of that URL. Relative to the
opaque `url` values, unopened (EMD7). Premises: the case (`h_parse`, `h_scheme`; EMD13), hypotheses
on the opaque `url` values at the statement's own arguments, which select inputs and assert no fact
of the parser, and a call that returns `Ok(())` (`h_ok`); the case has Rust witnesses only
(`http://localhost/x` and the other accepted `http` values of `em_endpoint_loopback_hosts`, patch
02), as the parser is opaque in Lean. No exception is needed: it covers only calls that return
`Ok(())`. Linkage `patch-28`, as EM01. -/
theorem _root_.Theorems.enterprise.validate_endpoint_isEndpointLoopback_of_eq_ok
    (value : Str) (u : url.Url)
    (h_parse : ExtModel.urlParse value.val = .Ok u)
    (h_scheme : (ExtModel.urlScheme u).val = utf8Bytes "http")
    (h_ok : validate_endpoint value = ok (.Ok ())) :
    isEndpointLoopback (ExtModel.urlHost u) = true :=
  rmcp.transport.auth.enterprise.validate_endpoint_isEndpointLoopback_of_eq_ok value u h_parse
    h_scheme h_ok

/--
info: 'Theorems.enterprise.validate_endpoint_isEndpointLoopback_of_eq_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.enterprise.validate_endpoint_isEndpointLoopback_of_eq_ok

/-- **EMC2: an `https` endpoint is accepted whatever its host** (from EM01; O25): if the value
parses to `u` with the scheme `https`, an empty username, no password and no fragment, EM01 returns
`Ok(())`, whatever the host of `u` (`loopback` is computed from it at lines 564–569, but with
`https` the first operand of the condition at line 570 is false whatever it is). Relative to the
opaque `url` values, unopened (EMD7). Premises: the case (`h_parse`, `h_scheme`, `h_username`,
`h_password`, `h_fragment`; EMD13): hypotheses on the opaque `url` values at the statement's own
arguments, which select inputs and assert no fact of the parser; the case has Rust witnesses only
(`https://idp.example` and the other accepted `https` values of `em_endpoint_schemes`, patch 02), as
the parser is opaque in Lean. Exceptions as EM01. Linkage `patch-28`, as EM01. -/
theorem _root_.Theorems.enterprise.validate_endpoint_eq_ok_of_https (value : Str) (u : url.Url)
    (h_parse : ExtModel.urlParse value.val = .Ok u)
    (h_scheme : (ExtModel.urlScheme u).val = utf8Bytes "https")
    (h_username : (ExtModel.urlUsername u).val = [])
    (h_password : ExtModel.urlPassword u = none) (h_fragment : ExtModel.urlFragment u = none) :
    validate_endpoint value ⦃ (result : core.result.Result Unit EmaError) => result = .Ok () ⦄ :=
  rmcp.transport.auth.enterprise.validate_endpoint_eq_ok_of_https value u h_parse h_scheme
    h_username h_password h_fragment

/--
info: 'Theorems.enterprise.validate_endpoint_eq_ok_of_https' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.enterprise.validate_endpoint_eq_ok_of_https

/-- **EMC3: the membership form of EM03** (from EM03, EMD8 "membership with `Nodup`"): on `Some`, a
byte list is (the bytes of) an element exactly when it is a part of the text between the spaces, no
two elements have the same bytes, and every element is a scope token (EM02). Exceptions as EM03.
Linkage `patch-28`, as EM03. -/
theorem _root_.Theorems.enterprise.parse_scope_mem_iff (scope : Str) :
    parse_scope scope ⦃ (result : Option (std.collections.hash.set.HashSet Str
        std.hash.random.RandomState alloc.alloc.Global)) =>
      ∀ set, result = some set →
        (∀ p, p ∈ set.elements.map (·.val) ↔ p ∈ scopeParts scope.val) ∧
        (set.elements.map (·.val)).Nodup ∧
        ∀ s ∈ set.elements, isScopeToken s.val = true ⦄ :=
  rmcp.transport.auth.enterprise.parse_scope_mem_iff scope

/--
info: 'Theorems.enterprise.parse_scope_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.enterprise.parse_scope_mem_iff

/-- **EMC4: the empty scope text gives `None`** (from EM03; O11): `"".split(' ')` has the one part
`""`, which is not a token, so an empty `scope` value is malformed rather than an empty set.
Exceptions as EM03. Linkage `patch-28`, as EM03. -/
theorem _root_.Theorems.enterprise.parse_scope_empty :
    parse_scope (toStr "") ⦃ (result : Option (std.collections.hash.set.HashSet Str
        std.hash.random.RandomState alloc.alloc.Global)) => result = none ⦄ :=
  rmcp.transport.auth.enterprise.parse_scope_empty

/--
info: 'Theorems.enterprise.parse_scope_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.enterprise.parse_scope_empty

/-- **EMC5: an empty `Multiple` is never exact** (from EM04; O14): `values.as_slice() == [expected]`
compares a slice of length 0 with an array of length 1. Premises: the case (`h_values`, the list is
empty; EMD13); witness: the empty `Vec` (in Rust `multiple(&[])` of `em_resource_is_exact`, patch
02). No exception, as EM04. Linkage `ORIGINAL`, as EM04. -/
theorem _root_.Theorems.enterprise.Resource.is_exact_multiple_nil
    (values : alloc.vec.Vec String) (expected : Str)
    (h_values : values.val = []) :
    Resource.is_exact (.Multiple values) expected ⦃ (result : Bool) => result = false ⦄ :=
  rmcp.transport.auth.enterprise.Resource.is_exact_multiple_nil values expected h_values

/--
info: 'Theorems.enterprise.Resource.is_exact_multiple_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.enterprise.Resource.is_exact_multiple_nil

/-- **EMC6: the three outcomes of EM01 as equivalences** (from EM01; human decision EMD15; lines
563, 564–573 and 575–579): EM01 returns `Ok(())` exactly when the value parses to a URL that
`isAllowedEndpoint` accepts; the parse error `invalidEndpointUrl` exactly when `Url::parse` refuses
the value (line 563); the refusal `endpointNotAllowed` exactly when the value parses to a URL that
`isAllowedEndpoint` does not accept (lines 575–577). The readable form of EM01's one equation; for
every call that returns `Ok(())` it gives a parsed URL that `isAllowedEndpoint` accepts, so that
EMC1 then needs only the scheme of that URL. Relative to the opaque `url` values, unopened (EMD7).
No premise. Exceptions as EM01. Linkage `patch-28`, as EM01. -/
theorem _root_.Theorems.enterprise.validate_endpoint_eq_ok_iff (value : Str) :
    validate_endpoint value ⦃ (result : core.result.Result Unit EmaError) =>
      (result = .Ok () ↔
        ∃ u, ExtModel.urlParse value.val = .Ok u ∧ isAllowedEndpoint u = true) ∧
      (result = .Err invalidEndpointUrl ↔ ∃ e, ExtModel.urlParse value.val = .Err e) ∧
      (result = .Err endpointNotAllowed ↔
        ∃ u, ExtModel.urlParse value.val = .Ok u ∧ isAllowedEndpoint u = false) ⦄ :=
  rmcp.transport.auth.enterprise.validate_endpoint_eq_ok_iff value

/--
info: 'Theorems.enterprise.validate_endpoint_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.enterprise.validate_endpoint_eq_ok_iff

end rmcp.transport.auth.enterprise
