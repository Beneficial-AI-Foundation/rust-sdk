/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Bytes
public import Proofs.Defs.Enterprise
public import Proofs.External.Enterprise
public import Proofs.External.Net
public import Proofs.External.String
public import Proofs.External.WP
public import Proofs.Model.Skill.ValidateHelpers
public import Proofs.Transport.Auth

@[expose] public section

/-!
# Spec theorems for the enterprise-managed checks of `enterprise.rs` (EM01–EM04, EMC1–EMC6)

The 10 statements about the four private functions `validate_endpoint` (EM01), `Resource::is_exact`
(EM04), `parse_scope` (EM03) and `is_scope_token` (EM02) of
`crates/rmcp/src/transport/auth/enterprise.rs` and their companions EMC1–EMC6, drafted by AI (Claude
Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-22 and 2026-12-23 and signed off by the spec owner
(Hoang Le Truong) on 2026-12-23 with their theorem docstrings (decision EMD16; the draft
`formal/specs/Drafts/Enterprise.lean` at `382b783`, sha256
`91efdf439eb7af466d67babc1af71def67e565aa85c3e94d4ca3f2e07a6f160d`, removed at incorporation), from
which the statements and their docstrings are copied byte for byte (checked mechanically). The
prover of a statement was not its drafter. All ten are internal and restated in
`formal/proofs/Proofs/Internal/Transport/Auth/Enterprise.lean`, whose module docstring gives the
summary table, the line convention, the translated configuration, what the results are relative to,
the premises, the exceptions and the observations. The definitions are in
`formal/proofs/Proofs/Defs/Enterprise.lean`. Linkage: `patch-28` for EM01 (hunk E1) and EM03 (hunk
S1, the module `prim`), `ORIGINAL` (certified by `scripts/check-original-linkage.sh` locally, not
yet on GitHub CI) for EM02 and EM04.

Source: "crates/rmcp/src/transport/auth/enterprise.rs", lines 562–580 (EM01), 590–595 (EM04),
732–736 (EM03) and 738–743 (EM02) at upstream `7caec76`; patched 565–585, 595–600, 738–742 and
744–749.

**Proofs.** By unfolding the translated bodies over the external models. EM01 has the equation
`validate_endpoint_eq` (`validate_endpoint value = ok (endpointCheck value.val)`), from which EM01,
EMC1, EMC2 and EMC6 follow; its host arm uses `eq_ignore_ascii_case_localhost_eq` (the model of
`str::eq_ignore_ascii_case` with `"localhost"` is `Defs.Text.eqIgnoreAsciiCase`) and the loopback
laws `ipv4_is_loopback_eq`, `ipv6_is_loopback_eq` (as in `is_loopback_metadata_host_eq`). EM03 has
`parse_scope_eq`: the parts of `prim::split_space_set` are `scopeParts` (`splitBytes_eq_splitOn`);
when every part is a token none is empty, so there are at most `(n + 1) / 2` of them
(`two_mul_length_splitBytes_le`), which keeps `HashSet::len` and `prim::split_space_count` below
`Usize.max`; the set has as many elements as there are parts exactly when no part repeats
(`nodup_of_length_eraseDups_eq`, `eraseDups_eq_self_of_nodup`). EM03 and EMC3 follow from it, EMC4
from EM03. EM02 is the model law `Proofs.External.Enterprise.is_scope_token_eq_isScopeToken` (EMD6);
EM04 is by cases, EMC5 from EM04.

A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and that
its result satisfies `P`. The statements are in Rust source order, the companions EMC1–EMC6 last.
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace Proofs.Transport.Enterprise

open Defs (utf8Bytes)
open Defs.Enterprise
open Proofs.Transport.Auth Defs.Net Defs.MetadataResolver Proofs.External.WP

/-- The model's UTF-8 bytes of a `String` are `Defs.utf8Bytes`. -/
theorem utf8_eq_utf8Bytes (s : String) : ExtModel.utf8 s = utf8Bytes s := rfl

/-- The bytes of a string literal `toStr s` are `Defs.utf8Bytes s`. -/
theorem toStr_val_eq (s : String) (h : s.toByteArray.size ≤ U32.max) :
    (toStr s h).val = utf8Bytes s :=
  Proofs.External.Utf8.toStr_val s h

/-- The domain arm of EM01 (line 565): the model of `str::eq_ignore_ascii_case` with `"localhost"`
is `Defs.Text.eqIgnoreAsciiCase`. -/
theorem eq_ignore_ascii_case_localhost_eq (d : Str) :
    core.str.Str.eq_ignore_ascii_case d (toStr "localhost") =
      ok (Defs.Text.eqIgnoreAsciiCase d.val (utf8Bytes "localhost")) := by
  rw [core.str.Str.eq_ignore_ascii_case, Proofs.External.Utf8.toStr_val]
  rfl

/-- The IPv4 arm of EM01 (line 566): `Ipv4Addr::is_loopback` is membership in `127.0.0.0/8`. -/
theorem ipv4_is_loopback_eq (a : core.net.ip_addr.Ipv4Addr) :
    core.net.ip_addr.Ipv4Addr.is_loopback a =
      ok (inPrefix ipv4LoopbackPrefix (ipv4Value a.addrOctets.val)) := by
  obtain ⟨o0, o1, o2, o3, ho⟩ := a.exists_octets
  obtain ⟨r, hr, hrv⟩ :=
    exists_ok_of_spec (core.net.ip_addr.Ipv4Addr.is_loopback_spec a o0 o1 o2 o3 ho)
  rw [hr]
  have hV : ipv4Value a.addrOctets.val =
      o0.val * 2^24 + o1.val * 2^16 + o2.val * 2^8 + o3.val := by
    rw [ho]; simp only [ipv4Value, ofBigEndianDigits, List.map, List.foldl]; ring
  have := u8_val_lt o0; have := u8_val_lt o1; have := u8_val_lt o2; have := u8_val_lt o3
  have e := inPrefix_ipv4Prefix_eq_decide 127 0 0 0 8 (ipv4Value a.addrOctets.val) (o0.val = 127)
    (by rw [hV]; omega)
  simp only [ipv4LoopbackPrefix, e]
  cases r <;> simp_all

/-- The IPv6 arm of EM01 (line 567): `Ipv6Addr::is_loopback` is membership in `::1/128`. -/
theorem ipv6_is_loopback_eq (a : core.net.ip_addr.Ipv6Addr) :
    core.net.ip_addr.Ipv6Addr.is_loopback a =
      ok (inPrefix ipv6Loopback (ipv6Value a.addrSegments.val)) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hs⟩ := a.exists_segments
  obtain ⟨r, hr, hrv⟩ := exists_ok_of_spec
    (core.net.ip_addr.Ipv6Addr.is_loopback_spec a s0 s1 s2 s3 s4 s5 s6 s7 hs)
  rw [hr]
  have hV : ipv6Value a.addrSegments.val = s0.val * 2^112 + s1.val * 2^96 + s2.val * 2^80 +
      s3.val * 2^64 + s4.val * 2^48 + s5.val * 2^32 + s6.val * 2^16 + s7.val := by
    rw [hs, ipv6Value_eight_segments]
  have b0 := u16_val_lt s0; have b1 := u16_val_lt s1; have b2 := u16_val_lt s2
  have b3 := u16_val_lt s3; have b4 := u16_val_lt s4; have b5 := u16_val_lt s5
  have b6 := u16_val_lt s6; have b7 := u16_val_lt s7
  have hlo : inPrefix ipv6Loopback (ipv6Value a.addrSegments.val) = decide (s0.val = 0 ∧
      s1.val = 0 ∧ s2.val = 0 ∧ s3.val = 0 ∧ s4.val = 0 ∧ s5.val = 0 ∧ s6.val = 0 ∧
      s7.val = 1) :=
    inPrefix_ipv6Prefix_eq_decide [0, 0, 0, 0, 0, 0, 0, 1] 128 0 0 0 0 0 0 0 1 rfl
    (ipv6Value a.addrSegments.val) _ (by rw [hV]; omega)
  simp only [hlo]
  cases r <;> simp_all

/-- **EM01 as an equation**: `validate_endpoint` returns `ok (endpointCheck value.val)`. -/
theorem validate_endpoint_eq (value : Str) :
    rmcp.transport.auth.enterprise.validate_endpoint value = ok (endpointCheck value.val) := by
  unfold rmcp.transport.auth.enterprise.validate_endpoint
  simp only [url.Url.parse, bind_ok, core.result.Result.map_err]
  cases hp : ExtModel.urlParse value.val with
  | Err e =>
    simp [endpointCheck, hp, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      rmcp.transport.auth.enterprise.validate_endpoint.closure.Insts.CoreOpsFunctionFnOnceTupleParseErrorEmaError.call_once,
      invalidEndpointUrl]
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, url.Url.host,
      url.Url.scheme, url.Url.username, url.Url.password, url.Url.fragment,
      Str.Insts.CoreCmpPartialEqStr.eq, core.str.Str.is_empty, core.option.Option.is_some,
      toStr_val_eq, endpointCheck, hp, isAllowedEndpoint]
    split
    · rename_i ho
      simp only [ho, isEndpointLoopback, bind_ok]
      split_ifs <;> simp_all [endpointNotAllowed, Option.isSome_iff_ne_none]
    · rename_i host ho
      split <;>
      · simp only [ho, isEndpointLoopback, eq_ignore_ascii_case_localhost_eq, ipv4_is_loopback_eq,
          ipv6_is_loopback_eq, bind_ok]
        split_ifs <;> simp_all [endpointNotAllowed, Option.isSome_iff_ne_none]

/-! ### EM03 helpers -/

/-- Removing duplicates does not make a list longer. -/
theorem length_eraseDups_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.eraseDups.length ≤ l.length
  | [] => by simp
  | a :: t => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have := length_eraseDups_le (t.filter fun b => !b == a)
    have := List.length_filter_le (fun b => !b == a) t
    omega
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_filter_le (fun b => !b == a) t
  omega

/-- A list without duplicates is unchanged by `eraseDups`. -/
theorem eraseDups_eq_self_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: t, h => by
    have ih := eraseDups_eq_self_of_nodup t (List.nodup_cons.1 h).2
    have ha : a ∉ t := (List.nodup_cons.1 h).1
    rw [List.eraseDups_cons, List.filter_eq_self.2, ih]
    intro b hb
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    rintro rfl
    exact ha hb

/-- A list that `eraseDups` does not shorten has no duplicates. -/
theorem nodup_of_length_eraseDups_eq {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.eraseDups.length = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons] at h
    have h1 := length_eraseDups_le (t.filter fun b => !b == a)
    have h2 := List.length_filter_le (fun b => !b == a) t
    have hf : (t.filter fun b => !b == a).length = t.length := by omega
    have hfa : t.filter (fun b => !b == a) = t := List.filter_eq_self.2
      (List.length_filter_eq_length_iff.1 hf)
    rw [hfa] at h
    refine List.nodup_cons.2 ⟨?_, nodup_of_length_eraseDups_eq t (by omega)⟩
    intro ha
    have := List.length_filter_eq_length_iff.1 hf a ha
    simp at this

/-- `ExtModel.strsOfParts` succeeds on parts that fit, and its slices hold the parts. -/
theorem exists_strsOfParts_eq :
    ∀ (ps : List (List U8)), (∀ p ∈ ps, p.length ≤ Usize.max) →
      ∃ strs, ExtModel.strsOfParts ps = ok strs ∧ strs.map (·.val) = ps
  | [], _ => ⟨[], rfl, rfl⟩
  | p :: ps, h => by
    obtain ⟨strs, hs, hv⟩ := exists_strsOfParts_eq ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨Slice.from p (h p List.mem_cons_self) :: strs, ?_, ?_⟩
    · simp only [ExtModel.strsOfParts, h p List.mem_cons_self, _root_.dite_true, hs, bind_ok]
    · exact congrArg₂ List.cons (Slice.from_val _ _) hv

/-- `Str` values are determined by their bytes, so `Nodup` transfers through `val`. -/
theorem nodup_map_val_iff (strs : List Str) : (strs.map (·.val)).Nodup ↔ strs.Nodup :=
  List.nodup_map_iff (fun a b h => (Slice.eq_iff a b).2 h)

/-- The split of the `prim` models at the space byte is `scopeParts`. -/
theorem splitBytes_space_eq (l : List U8) :
    ExtModel.splitBytes (ExtModel.byte 32) l = scopeParts l := by
  rw [Proofs.Model.Skill.splitBytes_eq_splitOn]
  rfl

/-- At most `(n + 1) / 2` non-empty parts. -/
theorem two_mul_length_splitBytes_le (l : List U8)
    (h : ∀ p ∈ ExtModel.splitBytes (ExtModel.byte 32) l, p ≠ []) :
    2 * (ExtModel.splitBytes (ExtModel.byte 32) l).length ≤ l.length + 1 := by
  have hs := Proofs.Model.Skill.sum_length_splitBytes (ExtModel.byte 32) l
  have : (ExtModel.splitBytes (ExtModel.byte 32) l).length ≤
      ((ExtModel.splitBytes (ExtModel.byte 32) l).map List.length).sum := by
    generalize ExtModel.splitBytes (ExtModel.byte 32) l = ps at h
    induction ps with
    | nil => simp
    | cons q qs ih =>
      have hq : q ≠ [] := h q List.mem_cons_self
      have := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      have : 1 ≤ q.length := List.length_pos_iff.2 hq
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  omega

/-- **EM03 as an equation**: the result is `some` of the set of the parts (as built by the model)
exactly when the text is well formed, otherwise `none`. Proof-internal: it fixes the model's hash
builder and element order, so it is never restated or used in a statement (EMD8). -/
theorem parse_scope_eq (scope : Str) :
    ∃ strs : List Str, strs.map (·.val) = scopeParts scope.val ∧
      rmcp.transport.auth.enterprise.parse_scope scope =
        ok (if isWellFormedScope scope.val then
          some { hash_builder := ExtModel.randomState, alloc := alloc.alloc.Global.mk,
                 elements := strs.eraseDups }
        else none) := by
  have hlen : ∀ p ∈ ExtModel.splitBytes (ExtModel.byte 32) scope.val, p.length ≤ Usize.max :=
    fun p hp => le_trans (Proofs.Model.Skill.length_le_of_mem_splitBytes _ _ p hp) scope.property
  obtain ⟨strs, hs, hv⟩ := exists_strsOfParts_eq _ hlen
  rw [splitBytes_space_eq] at hv
  refine ⟨strs, hv, ?_⟩
  unfold rmcp.transport.auth.enterprise.parse_scope
  simp only [transport.auth.enterprise.prim.split_space_set, hs, bind_ok,
    transport.auth.enterprise.prim.all_scope_tokens]
  have hall : (strs.eraseDups.all fun s => ExtModel.isScopeToken s.val) =
      (scopeParts scope.val).all isScopeToken := by
    rw [← hv, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    simp only [List.mem_eraseDups, List.mem_map, forall_exists_index, and_imp]
    constructor
    · intro H x y hy hyx
      subst hyx
      exact H y hy
    · intro H x hx
      exact H _ x hx rfl
  rw [hall]
  cases hA : (scopeParts scope.val).all isScopeToken
  · simp [isWellFormedScope, hA, core.bool.Bool.then_some]
  · have hne : ∀ p ∈ ExtModel.splitBytes (ExtModel.byte 32) scope.val, p ≠ [] := by
      intro p hp hp0
      rw [splitBytes_space_eq] at hp
      have := List.all_eq_true.1 hA p hp
      simp [hp0, isScopeToken] at this
    have h2 := two_mul_length_splitBytes_le _ hne
    rw [splitBytes_space_eq] at h2
    have hsl : strs.length = (scopeParts scope.val).length := by rw [← hv, List.length_map]
    have hed := length_eraseDups_le strs
    have hsp : scope.val.length ≤ Usize.max := scope.property
    have hb1 : strs.eraseDups.length ≤ Usize.max := by omega
    have hb2 : (scopeParts scope.val).length ≤ Usize.max := by omega
    simp only [std.collections.hash.set.HashSet.len, hb1, _root_.dite_true, bind_ok,
      transport.auth.enterprise.prim.split_space_count, splitBytes_space_eq, hb2,
      core.bool.Bool.then_some, isWellFormedScope, hA, Bool.true_and]
    have hiff : (Slice.from strs.eraseDups hb1).len = (Slice.from (scopeParts scope.val) hb2).len ↔
        (scopeParts scope.val).Nodup := by
      rw [UScalar.eq_equiv, Slice.len_val, Slice.len_val, Slice.length, Slice.length,
        Slice.from_val, Slice.from_val, ← hv, nodup_map_val_iff, List.length_map]
      constructor
      · exact nodup_of_length_eraseDups_eq strs
      · intro hn
        rw [eraseDups_eq_self_of_nodup strs hn]
    by_cases hN : (scopeParts scope.val).Nodup
    · simp [hiff.2 hN, hN]
    · simp [mt hiff.1 hN, hN]

end Proofs.Transport.Enterprise

open Proofs.Transport.Enterprise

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
@[step]
theorem validate_endpoint_spec (value : Str) :
    validate_endpoint value ⦃ (result : core.result.Result Unit EmaError) =>
      result = endpointCheck value.val ⦄ := by
  rw [validate_endpoint_eq, WP.spec_ok]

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
@[step]
theorem Resource.is_exact_spec (self : Resource) (expected : Str) :
    Resource.is_exact self expected ⦃ (result : Bool) =>
      result = isExactResource self expected.val ⦄ := by
  cases self with
  | Single v =>
    simp only [Resource.is_exact, alloc.string.String.Insts.CoreCmpPartialEqStr.eq, WP.spec_ok,
      isExactResource]
    rfl
  | Multiple vs =>
    simp only [Resource.is_exact, alloc.vec.Vec.as_slice, bind_ok,
      Shared0Slice.Insts.CoreCmpPartialEqArray.eq, Slice.Insts.CoreCmpPartialEqArray.eq,
      isExactResource]
    rcases hv : vs.val with _ | ⟨v, _ | ⟨w, rest⟩⟩
    · simp [alloc.vec.Vec.deref, hv]
    · simp [alloc.vec.Vec.deref, hv, ExtModel.sliceEqSameLength,
        alloc.string.String.Insts.CoreCmpPartialEqShared0Str,
        alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq]
      rw [utf8_eq_utf8Bytes]
      split <;> simp_all
    · simp [alloc.vec.Vec.deref, hv]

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
@[step]
theorem parse_scope_spec (scope : Str) :
    parse_scope scope ⦃ (result : Option (std.collections.hash.set.HashSet Str
        std.hash.random.RandomState alloc.alloc.Global)) =>
      result.isSome = isWellFormedScope scope.val ∧
      ∀ set, result = some set → (set.elements.map (·.val)).Perm (scopeParts scope.val) ⦄ := by
  obtain ⟨strs, hv, he⟩ := parse_scope_eq scope
  rw [he, WP.spec_ok]
  by_cases hW : isWellFormedScope scope.val = true
  · refine ⟨by simp [hW], ?_⟩
    intro set hset
    simp only [hW, ite_true, Option.some.injEq] at hset
    subst hset
    have hN : (scopeParts scope.val).Nodup := by
      simp only [isWellFormedScope, Bool.and_eq_true, decide_eq_true_eq] at hW
      exact hW.2
    rw [← hv, nodup_map_val_iff] at hN
    rw [eraseDups_eq_self_of_nodup strs hN, hv]
  · refine ⟨by simp [hW], ?_⟩
    intro set hset
    simp [hW] at hset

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
@[step]
theorem is_scope_token_spec (scope : Str) :
    is_scope_token scope ⦃ (result : Bool) => result = isScopeToken scope.val ⦄ := by
  rw [Proofs.External.Enterprise.is_scope_token_eq_isScopeToken]
  simp only [WP.spec_ok]
  rfl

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
theorem validate_endpoint_isEndpointLoopback_of_eq_ok (value : Str) (u : url.Url)
    (h_parse : ExtModel.urlParse value.val = .Ok u)
    (h_scheme : (ExtModel.urlScheme u).val = utf8Bytes "http")
    (h_ok : validate_endpoint value = ok (.Ok ())) :
    isEndpointLoopback (ExtModel.urlHost u) = true := by
  rw [validate_endpoint_eq] at h_ok
  simp only [ok.injEq, endpointCheck, h_parse] at h_ok
  split at h_ok
  · rename_i hA
    simp only [isAllowedEndpoint, h_scheme, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hA
    rcases hA with ⟨⟨⟨h1 | ⟨_, h2⟩, _⟩, _⟩, _⟩
    · exact absurd h1 (by decide +kernel)
    · exact h2
  · cases h_ok

/-- **EMC2: an `https` endpoint is accepted whatever its host** (from EM01; O25): if the value
parses to `u` with the scheme `https`, an empty username, no password and no fragment, EM01 returns
`Ok(())`, whatever the host of `u` (`loopback` is computed from it at lines 564–569, but with
`https` the first operand of the condition at line 570 is false whatever it is). Relative to the
opaque `url` values, unopened (EMD7). Premises: the case (`h_parse`, `h_scheme`, `h_username`,
`h_password`, `h_fragment`; EMD13): hypotheses on the opaque `url` values at the statement's own
arguments, which select inputs and assert no fact of the parser; the case has Rust witnesses only
(`https://idp.example` and the other accepted `https` values of `em_endpoint_schemes`, patch 02), as
the parser is opaque in Lean. Exceptions as EM01. Linkage `patch-28`, as EM01. -/
theorem validate_endpoint_eq_ok_of_https (value : Str) (u : url.Url)
    (h_parse : ExtModel.urlParse value.val = .Ok u)
    (h_scheme : (ExtModel.urlScheme u).val = utf8Bytes "https")
    (h_username : (ExtModel.urlUsername u).val = [])
    (h_password : ExtModel.urlPassword u = none) (h_fragment : ExtModel.urlFragment u = none) :
    validate_endpoint value ⦃ (result : core.result.Result Unit EmaError) => result = .Ok () ⦄ := by
  rw [validate_endpoint_eq, WP.spec_ok]
  simp [endpointCheck, h_parse, isAllowedEndpoint, h_scheme, h_username, h_password, h_fragment]

/-- **EMC3: the membership form of EM03** (from EM03, EMD8 "membership with `Nodup`"): on `Some`, a
byte list is (the bytes of) an element exactly when it is a part of the text between the spaces, no
two elements have the same bytes, and every element is a scope token (EM02). Exceptions as EM03.
Linkage `patch-28`, as EM03. -/
theorem parse_scope_mem_iff (scope : Str) :
    parse_scope scope ⦃ (result : Option (std.collections.hash.set.HashSet Str
        std.hash.random.RandomState alloc.alloc.Global)) =>
      ∀ set, result = some set →
        (∀ p, p ∈ set.elements.map (·.val) ↔ p ∈ scopeParts scope.val) ∧
        (set.elements.map (·.val)).Nodup ∧
        ∀ s ∈ set.elements, isScopeToken s.val = true ⦄ := by
  obtain ⟨strs, hv, he⟩ := parse_scope_eq scope
  rw [he, WP.spec_ok]
  intro set hset
  by_cases hW : isWellFormedScope scope.val = true
  · simp only [hW, ite_true, Option.some.injEq] at hset
    subst hset
    simp only [isWellFormedScope, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hW
    have hN := hW.2
    rw [← hv, nodup_map_val_iff] at hN
    simp only [eraseDups_eq_self_of_nodup strs hN]
    refine ⟨fun p => by rw [hv], by rw [hv]; exact hW.2, ?_⟩
    intro s hs
    exact hW.1 s.val (hv ▸ List.mem_map_of_mem hs)
  · simp [hW] at hset

/-- **EMC4: the empty scope text gives `None`** (from EM03; O11): `"".split(' ')` has the one part
`""`, which is not a token, so an empty `scope` value is malformed rather than an empty set.
Exceptions as EM03. Linkage `patch-28`, as EM03. -/
theorem parse_scope_empty :
    parse_scope (toStr "") ⦃ (result : Option (std.collections.hash.set.HashSet Str
        std.hash.random.RandomState alloc.alloc.Global)) => result = none ⦄ := by
  have h := parse_scope_spec (toStr "")
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec h
  rw [hr, WP.spec_ok]
  have h0 : (toStr "").val = [] := by
    rw [toStr_val_eq]
    decide +kernel
  have hW : isWellFormedScope (toStr "").val = false := by
    simp [h0, isWellFormedScope, scopeParts, isScopeToken]
  rw [hW] at hrv
  cases r with
  | none => rfl
  | some _ => simp at hrv

/-- **EMC5: an empty `Multiple` is never exact** (from EM04; O14): `values.as_slice() == [expected]`
compares a slice of length 0 with an array of length 1. Premises: the case (`h_values`, the list is
empty; EMD13); witness: the empty `Vec` (in Rust `multiple(&[])` of `em_resource_is_exact`, patch
02). No exception, as EM04. Linkage `ORIGINAL`, as EM04. -/
theorem Resource.is_exact_multiple_nil (values : alloc.vec.Vec String) (expected : Str)
    (h_values : values.val = []) :
    Resource.is_exact (.Multiple values) expected ⦃ (result : Bool) => result = false ⦄ := by
  have h := Resource.is_exact_spec (.Multiple values) expected
  simpa [isExactResource, h_values] using h

/-- **EMC6: the three outcomes of EM01 as equivalences** (from EM01; human decision EMD15; lines
563, 564–573 and 575–579): EM01 returns `Ok(())` exactly when the value parses to a URL that
`isAllowedEndpoint` accepts; the parse error `invalidEndpointUrl` exactly when `Url::parse` refuses
the value (line 563); the refusal `endpointNotAllowed` exactly when the value parses to a URL that
`isAllowedEndpoint` does not accept (lines 575–577). The readable form of EM01's one equation; for
every call that returns `Ok(())` it gives a parsed URL that `isAllowedEndpoint` accepts, so that
EMC1 then needs only the scheme of that URL. Relative to the opaque `url` values, unopened (EMD7).
No premise. Exceptions as EM01. Linkage `patch-28`, as EM01. -/
theorem validate_endpoint_eq_ok_iff (value : Str) :
    validate_endpoint value ⦃ (result : core.result.Result Unit EmaError) =>
      (result = .Ok () ↔
        ∃ u, ExtModel.urlParse value.val = .Ok u ∧ isAllowedEndpoint u = true) ∧
      (result = .Err invalidEndpointUrl ↔ ∃ e, ExtModel.urlParse value.val = .Err e) ∧
      (result = .Err endpointNotAllowed ↔
        ∃ u, ExtModel.urlParse value.val = .Ok u ∧ isAllowedEndpoint u = false) ⦄ := by
  have hd : invalidEndpointUrl ≠ endpointNotAllowed := by
    intro h
    simp only [invalidEndpointUrl, endpointNotAllowed, EmaError.InvalidRequest.injEq] at h
    have h' := congrArg Slice.val h
    rw [toStr_val_eq, toStr_val_eq] at h'
    exact absurd h' (by decide +kernel)
  rw [validate_endpoint_eq, WP.spec_ok]
  simp only [endpointCheck]
  cases hp : ExtModel.urlParse value.val with
  | Err e =>
    simp [hd]
  | Ok u =>
    cases hA : isAllowedEndpoint u <;> simp [hA, hd.symm]

end rmcp.transport.auth.enterprise
