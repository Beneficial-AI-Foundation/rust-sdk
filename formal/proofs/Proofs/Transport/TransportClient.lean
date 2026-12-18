/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Bytes
public import Defs.Skill
public import Defs.Meta
public import Defs.TransportClient
public import Proofs.Defs.Text
public import Proofs.Defs.HttpHeader
public import Proofs.Defs.TowerAllowlist
public import Proofs.Defs.TransportClient
public import Proofs.Defs.AuthMetadata
public import Proofs.External.String
public import Proofs.External.Auth
public import Proofs.External.CharUtf8
public import Proofs.External.Base64
public import Proofs.External.Base64Std
public import Proofs.External.Byte
public import Proofs.External.Chrono
public import Proofs.External.ElicitationSchema
public import Proofs.External.IntParse
public import Proofs.External.Iter
public import Proofs.External.Json
public import Proofs.External.Meta
public import Proofs.External.MetadataResolver
public import Proofs.External.Net
public import Proofs.External.Option
public import Proofs.External.Prim
public import Proofs.External.Resource
public import Proofs.External.Skill
public import Proofs.External.Std
public import Proofs.External.Task
public import Proofs.External.Vec
public import Proofs.External.WP
public import Proofs.Internal.External
public import Proofs.Model.Meta.Common
public import Proofs.Transport.Tower
public import Proofs.Service.Server

@[expose] public section

/-!
# Spec theorems for `transport/`, drafter B (TR20–TR26, TR30–TR38, TR43, TR44)

Drafted by AI (Claude Code `mcp-spec`, model `claude-opus-5-5`, drafter B) on 2026-12-10, for the
specification stage of the `transport/` cycle, round 1. Spec owner: Hoang Le Truong. The statements
were signed off by the spec owner on 2026-12-10 (TRD16), with their theorem docstrings. The
statements here are byte-identical to the signed-off draft (checked mechanically, comments stripped
and whitespace normalised). The theorem docstrings are identical to the signed-off ones except the
rewordings forced by the token ban of `scripts/lean-guard.sh` (TRD21) and, for TR21–TR26, the
rewordings for the exact `Authority` model and for the callers that patch 27 translates, accepted by
the spec owner (HVD5). By the token ban, in TR43 and its example the bare MCP method name, a banned
token, became "initialization request" or "initialization response" (four places in TR43); in TR23
the negated verb ("does not" with a banned token) became "never admits"; this module docstring was
updated for the signed-off state and for the exact `Authority` model (HVD5), and its TRSR-B13
sentence was reworded the same way. The prover of a statement was not its drafter.

This file holds the statements of the signed-off draft of drafter B with their proofs; each
statement is restated as `Theorems.<module>.<function>` at its placement below, proved by the spec
theorem here. A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without
panicking and that its result satisfies `P`. Every postcondition determines the result, with one
exception, TR43: there the entries of the resulting `HashMap` are given up to their order only (the
`HashMap` order rule); its `hash_builder` and `alloc` fields are stated, equal to those of the
argument `base` (human decision TRD13). TR43 also has the documented invariant hypothesis `h_keys`
(the keys of a Rust `HashMap` are pairwise distinct, an invariant the model's entry list does not
carry; stated on the input as the sortedness of a `BTreeMap` is, `docs/TRUSTED_BASE.md`, bullet
"`BTreeMap::insert`", decision XS1). The witnesses of the premises (`example`s at the end of each
section) are proved.

**Targets** (human decision TRD1; `crates/rmcp/Cargo.toml` `start_from`, IDs of the scout):
`crates/rmcp/src/transport/streamable_http_server/tower.rs` TR20 `normalize_host`, TR21
`normalize_authority`, TR22 `parse_allowed_authority`, TR23 `host_is_allowed`, TR24
`parse_origin_value`, TR25 `parse_allowed_origin`, TR26 `origin_is_allowed` (linkage `patch-23`,
hunks A1–A3, O1–O3; TR21 reaches the patched TR20); `common/client_side_sse.rs` TR30
`<FixedInterval as SseRetryPolicy>::retry`, TR31 `<ExponentialBackoff as SseRetryPolicy>::retry`,
TR32 `<NeverRetry as SseRetryPolicy>::retry`, TR33 `Default for ExponentialBackoff`, TR34 `Default
for FixedInterval`; `streamable_http_client.rs` TR35 `HttpStatusError::new`, TR36
`InsufficientScopeError::can_upgrade`, TR37 `InsufficientScopeError::get_required_scope`, TR38
`json_rpc_body_preview`, TR43 `negotiate_version_headers`, TR44 `Default for
StreamableHttpResponseLimits` (linkage `ORIGINAL`). The other targets of TRD1 (TR01–TR14, TR19)
are drafted by drafter A.

**Line numbers.** `ORIGINAL` targets: upstream `7caec76`, which is also the `Source:` line of
`Rmcp/Funs.lean`. `patch-23` targets: the patched copy (patch 23 on top of patches 01–22; the
`Source:` lines of `Rmcp/Funs.lean` until 2026-12-17, when patch 27 moved those of `tower.rs` after
line 266) and the upstream lines they replace, both given; the hunks are those of
`formal/trusted/patches/23-transport.patch` (signed off, TRD10).

**Placement.** Top-level public (functions `pub` upstream that no verified function calls): TR30–
TR34 for `formal/specs/Specs/Transport/Common/ClientSideSse.lean`; TR35–TR37, TR44 for
`formal/specs/Specs/Transport/StreamableHttpClient.lean`. Internal (crate-visible or private
functions): TR38, TR43 for `formal/proofs/Proofs/Internal/Transport/StreamableHttpClient.lean`
(TR38 is `pub(crate)`, `streamable_http_client.rs` line 275, and TR43 private; neither is
public); TR20–TR26 for
`formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean` (which already holds T07
`default_port` and T08 `AllowedPort::matches`, both reached by TR26).

**Definitions.** The top-level statements use `Defs.TransportClient` of
`formal/specs/Defs/TransportClient.lean` (`durationNanos`, `maxDurationNanos`,
`backoffMultiplier`, `backoffDelayNanos`, `retryLimitReached`) and `Defs.Skill.UsizeFits`. The
internal statements use: the allowlist definitions (namespace `Defs.Tower`) of
`formal/proofs/Proofs/Defs/TowerAllowlist.lean` (lead decision under human decision TRD14,
accepted (TRD17)); the header facts
`Defs.HttpHeader.isValidHeaderByte` and `Defs.HttpHeader.protocolVersionKey` of
`formal/proofs/Proofs/Defs/HttpHeader.lean`, shared with drafter A's TR13 and TR14; the client
definitions (namespace `Defs.TransportClient`, internal-only) of
`formal/proofs/Proofs/Defs/TransportClient.lean`; and the signed-off `Defs.Tower.defaultPort`
(T07), `Defs.AuthMetadata.trimUnicodeWhitespace` (A07), `Defs.Meta.versionBytes`,
`Defs.Meta.VersionFits`.

**Trust (review rule "`transport/` values", TRD2, TRD3, TRD8, TRD9, HVD3).** The opaque URI
functions `ExtModel.uriTryFrom`, `uriSchemeStr` and `uriAuthority` appear only unopened, inside the
definition `Defs.Tower.originValue?` (and through it `allowedOrigin?` and `originIsAllowed`), which
branches on their (joint) outcomes and gives a result for every combination; no statement or premise
says which outcome occurs for a given text, and none relates two of their values. The `Authority`
functions `authorityTryFrom` (in `Defs.Tower.allowedAuthority`, and through it `hostIsAllowed`),
`authorityHost` and `authorityPortU16` (there and in `originValue?`) are exact models since human
decision HVD3 of 2026-12-17; they were opaque when the statements were signed off, and the
statements are unchanged. TR22 and TR23 now rest on the exact models of `Authority::try_from`,
`host` and `port_u16`; TR24–TR26 still depend on the opaque `Uri` functions and now rest on the
exact models of `host` and `port_u16`. Before, only this was assumed of the three functions: they
return without a panic, and their answer depends on their argument alone. The scheme and host texts
are `ExtModel.SliceString` values, Lean `String`s (TRD8), used through `.val`. No statement names
`uuidRandomBits` or `textBody`. TR43 concludes about the entries of the resulting `HashMap` only up
to their order (`List.Perm`, the `HashSet`/`HashMap` order rule), and about its `hash_builder` only
that it is the argument's (no value of `ExtModel.randomState` is stated or assumed, the
`randomState` rule).

**UTF-8 premises (rule (ii)(a), TRD11).** TR20, TR21 and TR22 assume `ExtModel.IsUtf8` of their
`&str` argument (`to_ascii_lowercase` fails `undef` off UTF-8; TR20 and TR21 have `_fail`
companions showing the premise exact). TR24 and TR25 need none (every step they take is defined
on every `Str`; the texts they lowercase are `SliceString`s). The `String` elements of the
`&[String]` allowlists of TR23 and TR26 are Lean `String`s, UTF-8 by type, so TR23 and TR26 need
no UTF-8 premise; they assume only `Defs.Skill.UsizeFits` of each element (the bound of the model
of `String::deref`, true of every Rust `String`). That trimming ASCII characters (TR20) and
`White_Space` (TR22) keeps UTF-8 is a lemma the proofs need, not an assumption here (TRD11).

**Recorded behaviours** TRSR-B1 … TRSR-B14 are listed in the report of drafter B and of the round-1
fixes, and each is named at the statement or definition concerned. The spec owner classified them
after sign-off (TRD20): TRSR-B1 is the bug H81, the others are recorded behaviours, not bugs. The
translation review added the bug H82 (TRD22, widened by TRD25): an allowlist entry, of
`allowed_hosts` or of `allowed_origins`, whose port is not a `u16` (out of range, empty or not
decimal) admits that host or origin on every port (TR22, TR23 and TR24–TR26); and the recorded
behaviour that a `Host` with a trailing dot is refused by an entry without the dot (an empty list
admits it, TRSR-B10; TRD22); see `formal/docs/FINDINGS.md`. The theorem docstrings that call a
cross-reference "unclassified" (TRSR-B7, TRSR-A5) were written before that classification and were
not changed for it (apart from the TRD21 rewordings stated above); TRD20 classified both as
recorded behaviours. TRSR-B10 of round 1 is split into
TRSR-B10 (an empty `Host` list admits every host), TRSR-B13 (an entry with a port never admits a
host without one) and TRSR-B14 (an empty `Origin` list admits nothing).
-/

open Aeneas Aeneas.Std Result

/-! ## Definitions for the internal allowlist statements (TR20–TR26)

In `formal/proofs/Proofs/Defs/TowerAllowlist.lean` (namespace `Defs.Tower`; lead decision under
human decision TRD14, accepted (TRD17)):
`normalizeHost`, `allowedAuthority`, `authorityAdmits`, `hostIsAllowed`, `originValue?`,
`allowedOrigin?`, `originAdmits`, `originIsAllowed`, with the reused trusted functions and their
justification listed in that module's docstring. -/

/-! ## Definitions for the internal client statements (TR38, TR43)

In `formal/proofs/Proofs/Defs/TransportClient.lean` (namespace `Defs.TransportClient`; lead
decision under human decision TRD14, accepted (TRD17)): `lossyText`, `utf8Prefix`, `bodyPreview`,
`initializeVersion?`, with their sources and the reused models listed in that module's docstring. -/

/-! ## TR20–TR26: the `Host` and `Origin` allowlists (`tower.rs`; internal)

For `formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`. All seven
functions are private (`fn` without `pub`). -/

namespace rmcp.transport.streamable_http_server.tower

section
open ExtModel Proofs.External.Auth
/-- At the front, the encoding of `d` matches the encoding of the first char `c` iff `c = d`. -/
theorem matchedPrefixLength_charUtf8_append (d c : Char) (R : List U8) :
    matchedPrefixLength [charUtf8 d] (charUtf8 c ++ R) =
      if c == d then (charUtf8 c).length else 0 := by
  unfold matchedPrefixLength
  have hp : (charUtf8 d).isPrefixOf (charUtf8 c ++ R) = (c == d) := by
    rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, beq_iff_eq]
    constructor
    · intro h; exact (eq_of_charUtf8_prefix h).symm
    · rintro rfl; exact List.prefix_append _ _
  rw [List.find?_cons, hp]
  by_cases h : c = d
  · subst h; simp
  · have h' : (c == d) = false := beq_eq_false_iff_ne.2 h
    simp only [h', List.find?_nil]; rfl

/-- At the back (reversed), the encoding of `d` matches the last char `c` iff `c = d`. -/
theorem matchedPrefixLength_reverse_charUtf8_append (d c : Char) (P : List U8) :
    matchedPrefixLength [(charUtf8 d).reverse] ((charUtf8 c).reverse ++ P.reverse) =
      if c == d then (charUtf8 c).length else 0 := by
  unfold matchedPrefixLength
  have hp : (charUtf8 d).reverse.isPrefixOf ((charUtf8 c).reverse ++ P.reverse) = (c == d) := by
    rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, beq_iff_eq, ← List.reverse_append,
      List.reverse_prefix]
    constructor
    · intro h; exact (eq_of_charUtf8_suffix h).symm
    · rintro rfl; exact List.suffix_append _ _
  rw [List.find?_cons, hp]
  by_cases h : c = d
  · subst h; simp
  · have h' : (c == d) = false := beq_eq_false_iff_ne.2 h
    simp only [h', List.find?_nil]; rfl

/-- A nonempty encoding never matches the empty list. -/
theorem matchedPrefixLength_singleton_nil (w : List U8) (hw : w ≠ []) :
    matchedPrefixLength [w] [] = 0 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x w => rfl

/-- Dropping encodings of `d` at the front drops the leading `d`s. -/
theorem dropEncodedPrefixes_charUtf8_flatMap (d : Char) :
    ∀ (cs : List Char) (n : Nat), (cs.flatMap charUtf8).length ≤ n →
      dropEncodedPrefixes [charUtf8 d] n (cs.flatMap charUtf8) =
        (cs.dropWhile (· == d)).flatMap charUtf8
  | [], n, _ => by
    cases n with
    | zero => rfl
    | succ m =>
      simp only [List.flatMap_nil, List.dropWhile_nil]
      rw [dropEncodedPrefixes, matchedPrefixLength_singleton_nil _ (charUtf8_ne_nil d)]
  | c :: rest, n, hn => by
    rw [List.flatMap_cons] at hn ⊢
    have hpos : 0 < (charUtf8 c).length := List.length_pos_iff.mpr (charUtf8_ne_nil c)
    rw [List.length_append] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [dropEncodedPrefixes, matchedPrefixLength_charUtf8_append]
    by_cases hw : (c == d) = true
    · obtain ⟨k, hk⟩ : ∃ k, (charUtf8 c).length = k + 1 :=
        ⟨(charUtf8 c).length - 1, by omega⟩
      simp only [hw, ↓reduceIte, hk]
      rw [← hk, List.drop_left, List.dropWhile_cons_of_pos (p := fun x => x == d) hw]
      exact dropEncodedPrefixes_charUtf8_flatMap d rest m (by omega)
    · have hw' : (c == d) = false := by simpa only [Bool.not_eq_true] using hw
      simp only [hw', Bool.false_eq_true, ↓reduceIte]
      rw [List.dropWhile_cons_of_neg (p := fun x => x == d) hw, List.flatMap_cons]

/-- Dropping reversed encodings of `d` from the reversed bytes drops the trailing `d`s. -/
theorem dropEncodedPrefixes_reverse_charUtf8_flatMap (d : Char) :
    ∀ (ds : List Char) (n : Nat), (ds.flatMap charUtf8).length ≤ n →
      (dropEncodedPrefixes ([charUtf8 d].map List.reverse) n
          (ds.flatMap charUtf8).reverse).reverse =
        (ds.rdropWhile (· == d)).flatMap charUtf8 := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil =>
    intro n _
    cases n with
    | zero => rfl
    | succ m =>
      simp only [List.flatMap_nil, List.reverse_nil, List.rdropWhile_nil, List.map_cons,
        List.map_nil]
      rw [dropEncodedPrefixes, matchedPrefixLength_singleton_nil _
        (by simpa using charUtf8_ne_nil d)]; rfl
  | append_singleton A c ih =>
    intro n hn
    rw [List.flatMap_append, List.flatMap_singleton] at hn ⊢
    rw [List.reverse_append]
    have hpos : 0 < (charUtf8 c).length := List.length_pos_iff.mpr (charUtf8_ne_nil c)
    rw [List.length_append] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [dropEncodedPrefixes, List.map_cons, List.map_nil,
      matchedPrefixLength_reverse_charUtf8_append]
    by_cases hw : (c == d) = true
    · obtain ⟨k, hk⟩ : ∃ k, (charUtf8 c).length = k + 1 :=
        ⟨(charUtf8 c).length - 1, by omega⟩
      simp only [hw, ↓reduceIte, hk]
      have hr : (charUtf8 c).length = (charUtf8 c).reverse.length := by
        simp only [List.length_reverse]
      rw [← hk, hr, List.drop_left,
        List.rdropWhile_concat_pos (p := (· == d)) (l := A) c hw]
      exact ih m (by omega)
    · have hw' : (c == d) = false := by simpa only [Bool.not_eq_true] using hw
      simp only [hw', Bool.false_eq_true, ↓reduceIte]
      rw [List.rdropWhile_concat_neg (p := (· == d)) (l := A) c
          (by simpa only [Bool.not_eq_true] using hw), ← List.reverse_append,
        List.reverse_reverse, List.flatMap_append, List.flatMap_singleton]

/-- **`trim_matches(d)` on bytes is the char-level trim** on the UTF-8 bytes of a string. -/
theorem trimEncoded_utf8 (d : Char) (s : String) :
    trimEncoded [utf8OfChar d] (utf8 s) =
      utf8 (String.ofList ((s.toList.dropWhile (· == d)).rdropWhile (· == d))) := by
  have hs : utf8 s = s.toList.flatMap charUtf8 := by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    exact utf8_ofList_eq_flatMap _
  have hd : utf8OfChar d = charUtf8 d := rfl
  rw [utf8_ofList_eq_flatMap, hs, hd]
  unfold trimEncoded
  dsimp only
  rw [dropEncodedPrefixes_charUtf8_flatMap d s.toList _ le_rfl,
    dropEncodedPrefixes_reverse_charUtf8_flatMap d _ _ le_rfl]

end

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::normalize_host`** (TR20)

For a UTF-8 `host` with text `s`, the result is `Defs.Tower.normalizeHost s`: `s` without its
leading and trailing `[`, then without its leading and trailing `]`, with ASCII `A`–`Z`
lowercased (upstream `tower.rs` lines 1068–1072; patched lines 1225–1228, hunk A1:
`prim::trim_matches(prim::trim_matches(host, '['), ']').to_ascii_lowercase()`). Premise: the UTF-8
premise (rule (ii)(a), the `&str` argument); `normalize_host_fail` shows it exact. The proof needs
the lemma that trimming the one-byte encodings `[`, `]` keeps UTF-8 (TRD11). Internal (private;
called by TR21 and TR24). -/
@[step]
theorem normalize_host_spec (host : Str) (h_utf8 : ExtModel.IsUtf8 host.val) :
    normalize_host host ⦃ (result : String) =>
      ∀ s : String, host.val = Defs.utf8Bytes s → result = Defs.Tower.normalizeHost s ⦄ := by
  obtain ⟨t, ht⟩ := h_utf8
  have h1 : ExtModel.trimEncoded [ExtModel.utf8OfChar '['] host.val =
      ExtModel.utf8 (Defs.Tower.trimChar '[' t) := by
    rw [ht, trimEncoded_utf8]; rfl
  have h2 : ExtModel.trimEncoded [ExtModel.utf8OfChar ']']
      (ExtModel.utf8 (Defs.Tower.trimChar '[' t)) =
      ExtModel.utf8 (Defs.Tower.trimChar ']' (Defs.Tower.trimChar '[' t)) := by
    rw [trimEncoded_utf8]; rfl
  obtain ⟨a, ha, hav⟩ : ∃ a, transport.streamable_http_server.tower.prim.trim_matches host '[' =
      ok a ∧ a.val = ExtModel.trimEncoded [ExtModel.utf8OfChar '['] host.val :=
    ⟨_, rfl, Slice.from_val _ _⟩
  obtain ⟨b, hb, hbv⟩ : ∃ b, transport.streamable_http_server.tower.prim.trim_matches a ']' =
      ok b ∧ b.val = ExtModel.trimEncoded [ExtModel.utf8OfChar ']'] a.val :=
    ⟨_, rfl, Slice.from_val _ _⟩
  rw [hav, h1, h2] at hbv
  unfold normalize_host
  rw [ha, bind_ok, hb, bind_ok]
  simp only [alloc.str.Str.to_ascii_lowercase, hbv, ← Proofs.External.Auth.utf8_map_toLower,
    Proofs.External.Utf8.strOfBytes?_utf8, WP.spec_ok]
  intro s hs
  rw [ht, Proofs.External.Utf8.utf8Bytes_eq_utf8] at hs
  rw [Proofs.External.Utf8.utf8_injective hs]
  rfl

/-- Dropping copies of a one-byte encoding at the front removes a run of that byte. -/
theorem exists_replicate_append_dropEncodedPrefixes (x : U8) :
    ∀ (n : Nat) (l : List U8),
      ∃ k, l = List.replicate k x ++ ExtModel.dropEncodedPrefixes [[x]] n l
  | 0, l => ⟨0, rfl⟩
  | n + 1, l => by
    cases l with
    | nil =>
      refine ⟨0, ?_⟩
      rw [ExtModel.dropEncodedPrefixes]
      rfl
    | cons y l =>
      by_cases hy : y = x
      · subst hy
        obtain ⟨k, hk⟩ := exists_replicate_append_dropEncodedPrefixes y n l
        refine ⟨k + 1, ?_⟩
        rw [ExtModel.dropEncodedPrefixes]
        have hm : ExtModel.matchedPrefixLength [[y]] (y :: l) = 0 + 1 := by
          simp [ExtModel.matchedPrefixLength, List.isPrefixOf]
        rw [hm]
        simp only [List.drop_succ_cons, List.drop_zero, List.replicate_succ, List.cons_append]
        exact congrArg (y :: ·) hk
      · refine ⟨0, ?_⟩
        rw [ExtModel.dropEncodedPrefixes]
        have hm : ExtModel.matchedPrefixLength [[x]] (y :: l) = 0 := by
          have : (x == y) = false := beq_eq_false_iff_ne.2 (Ne.symm hy)
          simp [ExtModel.matchedPrefixLength, List.isPrefixOf, this]
        rw [hm]
        rfl

/-- `trimEncoded` with a one-byte encoding removes runs of that byte at both ends. -/
theorem exists_trimEncoded_singleton (x : U8) (l : List U8) :
    ∃ k j, l = List.replicate k x ++ ExtModel.trimEncoded [[x]] l ++ List.replicate j x := by
  obtain ⟨k, hk⟩ := exists_replicate_append_dropEncodedPrefixes x l.length l
  set front := ExtModel.dropEncodedPrefixes [[x]] l.length l
  obtain ⟨j, hj⟩ := exists_replicate_append_dropEncodedPrefixes x front.length front.reverse
  refine ⟨k, j, ?_⟩
  unfold ExtModel.trimEncoded
  simp only [List.map_cons, List.reverse_singleton, List.map_nil]
  conv_lhs => rw [hk]
  rw [List.append_assoc]
  have := congrArg List.reverse hj
  rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at this
  exact congrArg _ this

/-- Removing runs of the byte of an ASCII char at both ends keeps a byte list off UTF-8. -/
theorem not_isUtf8_trimEncoded {d : Char} {x : U8} (hd : ExtModel.utf8OfChar d = [x])
    {l : List U8} (h : ¬ ExtModel.IsUtf8 l) :
    ¬ ExtModel.IsUtf8 (ExtModel.trimEncoded [ExtModel.utf8OfChar d] l) := by
  rintro ⟨m, hm⟩
  apply h
  obtain ⟨k, j, hkj⟩ := exists_trimEncoded_singleton x l
  rw [← hd] at hkj
  have hd' : Proofs.External.Auth.charUtf8 d = [x] := hd
  have hrep : ∀ n, List.replicate n x = ExtModel.utf8 (String.ofList (List.replicate n d)) := by
    intro n
    rw [Proofs.External.Auth.utf8_ofList_eq_flatMap]
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, hd', ← ih]; rfl
  rw [hd] at hkj
  refine ⟨String.ofList (List.replicate k d) ++ m ++ String.ofList (List.replicate j d), ?_⟩
  rw [hkj, Proofs.External.Utf8.utf8_append, Proofs.External.Utf8.utf8_append, ← hm, ← hrep,
    ← hrep, hd]

/-- **Failure companion of `normalize_host`** (TR20): off UTF-8 the model of
`to_ascii_lowercase` fails `undef` (trimming ASCII bytes and lowercasing ASCII letters keep the
bytes invalid). No Rust `&str` is in this case (Lean only). A witnessing input: the byte `0xFF`
(witness below). -/
theorem normalize_host_fail (host : Str) (h_utf8 : ¬ ExtModel.IsUtf8 host.val) :
    normalize_host host = fail .undef := by
  have hl : ExtModel.utf8OfChar '[' = [91#u8] := by decide +kernel
  have hr : ExtModel.utf8OfChar ']' = [93#u8] := by decide +kernel
  obtain ⟨a, ha, hav⟩ : ∃ a, transport.streamable_http_server.tower.prim.trim_matches host '[' =
      ok a ∧ a.val = ExtModel.trimEncoded [ExtModel.utf8OfChar '['] host.val :=
    ⟨_, rfl, Slice.from_val _ _⟩
  obtain ⟨b, hb, hbv⟩ : ∃ b, transport.streamable_http_server.tower.prim.trim_matches a ']' =
      ok b ∧ b.val = ExtModel.trimEncoded [ExtModel.utf8OfChar ']'] a.val :=
    ⟨_, rfl, Slice.from_val _ _⟩
  have ha' : ¬ ExtModel.IsUtf8 a.val := hav ▸ not_isUtf8_trimEncoded hl h_utf8
  have hb' : ¬ ExtModel.IsUtf8 b.val := hbv ▸ not_isUtf8_trimEncoded hr ha'
  have hn : ExtModel.strOfBytes? (b.val.map ExtModel.asciiLowercase) = none :=
    (Proofs.External.Utf8.strOfBytes?_eq_none_iff _).2 fun t ht =>
      hb' (Proofs.External.MetadataResolver.isUtf8_of_isUtf8_map_asciiLowercase ⟨t, ht⟩)
  unfold normalize_host
  rw [ha, bind_ok, hb, bind_ok]
  simp only [alloc.str.Str.to_ascii_lowercase, hn]

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::normalize_authority`**
(TR21)

For a UTF-8 `host` with text `s`, the authority with host `normalizeHost s` and the given port
unchanged (upstream lines 1080–1085; patched 1236–1241, reaching the patched TR20). Premise: the
UTF-8 premise; `normalize_authority_fail` shows it exact. Internal (private; called by TR22 and by
`parse_host_header`, HV03). -/
@[step]
theorem normalize_authority_spec (host : Str) (port : Option U16)
    (h_utf8 : ExtModel.IsUtf8 host.val) :
    normalize_authority host port ⦃ (result : NormalizedAuthority) =>
      ∀ s : String, host.val = Defs.utf8Bytes s →
        result = { host := Defs.Tower.normalizeHost s, port } ⦄ := by
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec (normalize_host_spec host h_utf8)
  unfold normalize_authority
  rw [hr, bind_ok, WP.spec_ok]
  intro s hs
  rw [hrv s hs]

/-- **Failure companion of `normalize_authority`** (TR21): `fail undef` off UTF-8, as TR20
(Lean only). A witnessing input: the byte `0xFF` with any port (witness below). -/
theorem normalize_authority_fail (host : Str) (port : Option U16)
    (h_utf8 : ¬ ExtModel.IsUtf8 host.val) :
    normalize_authority host port = fail .undef := by
  unfold normalize_authority
  rw [normalize_host_fail host h_utf8, bind_fail]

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
@[step]
theorem parse_allowed_authority_spec (allowed : Str) (h_utf8 : ExtModel.IsUtf8 allowed.val) :
    parse_allowed_authority allowed ⦃ (result : Option NormalizedAuthority) =>
      ∀ s : String, allowed.val = Defs.utf8Bytes s →
        result = Defs.Tower.allowedAuthority s ⦄ := by
  obtain ⟨t, ht⟩ := h_utf8
  obtain ⟨a, ha, hav⟩ : ∃ a, transport.streamable_http_server.tower.prim.trim allowed = ok a ∧
      a.val = ExtModel.trimWhitespace allowed.val := ⟨_, rfl, Slice.from_val _ _⟩
  have hav' : a.val = ExtModel.utf8 (Defs.AuthMetadata.trimUnicodeWhitespace t) := by
    rw [hav, ht]; exact Proofs.External.Auth.trimWhitespace_utf8Bytes t
  have hpost : ∀ r, (∀ s : String, allowed.val = Defs.utf8Bytes s →
      r = Defs.Tower.allowedAuthority s) ↔ r = Defs.Tower.allowedAuthority t := by
    intro r
    constructor
    · intro h; exact h t ht
    · intro h s hs
      rw [ht, Proofs.External.Utf8.utf8Bytes_eq_utf8] at hs
      rw [← Proofs.External.Utf8.utf8_injective hs]; exact h
  unfold parse_allowed_authority
  rw [ha, bind_ok]
  simp only [core.str.Str.is_empty, bind_ok,
    http.uri.authority.Authority.Insts.CoreConvertTryFromShared0StrInvalidUri.try_from, hav']
  by_cases hT : Defs.AuthMetadata.trimUnicodeWhitespace t = ""
  · simp only [hT, Proofs.External.Utf8.utf8_empty, List.isEmpty_nil, ite_true, WP.spec_ok, hpost]
    simp [Defs.Tower.allowedAuthority, hT]
  · have hne : (ExtModel.utf8 (Defs.AuthMetadata.trimUnicodeWhitespace t)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro h
      exact hT (Proofs.External.Utf8.utf8_injective (h.trans Proofs.External.Utf8.utf8_empty.symm))
    simp only [hne, Bool.false_eq_true, ite_false]
    cases hA : ExtModel.authorityTryFrom
        (ExtModel.utf8 (Defs.AuthMetadata.trimUnicodeWhitespace t)) with
    | Ok au =>
      have hhv : (ExtModel.authorityHost au).toStr.val =
          ExtModel.utf8 (ExtModel.authorityHost au).val := Slice.from_val _ _
      obtain ⟨na, hna, hnav⟩ := Proofs.External.WP.exists_ok_of_spec
        (normalize_authority_spec (ExtModel.authorityHost au).toStr
          (ExtModel.authorityPortU16 au) ⟨_, hhv⟩)
      simp only [http.uri.authority.Authority.host, http.uri.authority.Authority.port_u16,
        bind_ok, hna, WP.spec_ok, hpost]
      rw [hnav _ hhv]
      simp [Defs.Tower.allowedAuthority, hT, Proofs.External.Utf8.utf8Bytes_eq_utf8, hA]
    | Err e =>
      obtain ⟨na, hna, hnav⟩ := Proofs.External.WP.exists_ok_of_spec
        (normalize_authority_spec a none ⟨_, hav'⟩)
      simp only [bind_ok, hna, WP.spec_ok, hpost]
      rw [hnav _ hav']
      simp [Defs.Tower.allowedAuthority, hT, Proofs.External.Utf8.utf8Bytes_eq_utf8, hA]

/-- `slice::Iter::any` with a closure that computes `p` on the elements of the list without
changing its state computes `List.any`. -/
theorem sliceIterAny_eq_of_forall_mem {T F : Type} (inst : core.ops.function.FnMut F T Bool)
    (p : T → Bool) (f : F) :
    ∀ l : List T, (∀ x ∈ l, inst.call_mut f x = ok (p x, f)) →
      ∃ n, ExtModel.sliceIterAny inst l f = ok (l.any p, n)
  | [], _ => ⟨0, rfl⟩
  | x :: rest, hp => by
    obtain ⟨n, hn⟩ := sliceIterAny_eq_of_forall_mem inst p f rest
      (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    simp only [ExtModel.sliceIterAny, hp x List.mem_cons_self, bind_ok, List.any_cons]
    cases hpx : p x
    · exact ⟨n + 1, by simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hn,
        bind_ok, Bool.false_or]⟩
    · exact ⟨1, by simp only [uncurry_apply_pair, ↓reduceIte, Bool.true_or]⟩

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
@[step]
theorem host_is_allowed_spec (host : NormalizedAuthority) (allowed_hosts : Slice String)
    (h_fits : ∀ e ∈ allowed_hosts.val, Defs.Skill.UsizeFits e) :
    host_is_allowed host allowed_hosts ⦃ (result : Bool) =>
      result = Defs.Tower.hostIsAllowed host allowed_hosts.val ⦄ := by
  have hstep : ∀ e ∈ allowed_hosts.val,
      host_is_allowed.closure.Insts.CoreOpsFunctionFnMutTupleShared2StringBool.call_mut host e =
        ok ((match Defs.Tower.allowedAuthority e with
          | none => false
          | some a => Defs.Tower.authorityAdmits a host), host) := by
    intro e he
    obtain ⟨s, hs, hsv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec e (h_fits e he))
    obtain ⟨o, ho, hov⟩ := Proofs.External.WP.exists_ok_of_spec
      (parse_allowed_authority_spec s ⟨e, hsv⟩)
    rw [hov e hsv] at ho
    simp only [host_is_allowed.closure.Insts.CoreOpsFunctionFnMutTupleShared2StringBool.call_mut,
      hs, ho, bind_ok]
    cases Defs.Tower.allowedAuthority e with
    | none => rfl
    | some a =>
      simp only [alloc.string.String.Insts.CoreCmpPartialEqString.eq, bind_ok,
        Defs.Tower.authorityAdmits]
      by_cases hh : a.host = host.host
      · simp only [hh, decide_true, ite_true, beq_self_eq_true, Bool.true_and]
        cases hp : a.port with
        | none => rfl
        | some pt =>
          simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
          cases host.port with
          | none => simp
          | some hp' =>
            simp only [liftFun2, core.cmp.impls.PartialEqU16.eq, bind_ok, Option.some_beq_some]
            by_cases hq : hp' = pt <;> simp [hq]
      · simp [hh]
  obtain ⟨n, hn⟩ := sliceIterAny_eq_of_forall_mem
    host_is_allowed.closure.Insts.CoreOpsFunctionFnMutTupleShared2StringBool
    (fun e => match Defs.Tower.allowedAuthority e with
      | none => false
      | some a => Defs.Tower.authorityAdmits a host) host allowed_hosts.val hstep
  unfold host_is_allowed
  simp only [core.slice.Slice.is_empty, bind_ok, core.slice.Slice.iter,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any, List.drop_zero, hn,
    uncurry_apply_pair, Defs.Tower.hostIsAllowed]
  by_cases he : allowed_hosts.val = []
  · simp [he, Slice.length, WP.spec_ok]
  · have hl : ¬ allowed_hosts.length = 0 := fun h0 => he (List.eq_nil_of_length_eq_zero h0)
    have he' : (allowed_hosts.val).isEmpty = false := List.isEmpty_eq_false_iff.2 he
    simp [hl, he', WP.spec_ok]
    rfl

/-- `to_ascii_lowercase` on the UTF-8 bytes of a string is `String.map Char.toLower`. -/
theorem to_ascii_lowercase_eq_of_eq_utf8 (v : Str) (x : String) (hv : v.val = ExtModel.utf8 x) :
    alloc.str.Str.to_ascii_lowercase v = ok (x.map Char.toLower) := by
  simp only [alloc.str.Str.to_ascii_lowercase, hv, ← Proofs.External.Auth.utf8_map_toLower,
    Proofs.External.Utf8.strOfBytes?_utf8]

/-- The comparison with `null` up to ASCII case is `Defs.Text.eqIgnoreAsciiCase`. -/
theorem decide_map_asciiLowercase_eq_null (l : List U8) :
    decide (l.map ExtModel.asciiLowercase = (toStr "null").val.map ExtModel.asciiLowercase) =
      Defs.Text.eqIgnoreAsciiCase l (Defs.utf8Bytes "null") := by
  rw [Proofs.External.Utf8.toStr_val]
  rfl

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
@[step]
theorem parse_origin_value_spec (value : Str) :
    parse_origin_value value ⦃ (result : Option NormalizedOrigin) =>
      result = Defs.Tower.originValue? value.val ⦄ := by
  generalize hR : Defs.Tower.originValue? value.val = R
  obtain ⟨v, hv, hvv⟩ : ∃ v, transport.streamable_http_server.tower.prim.trim value = ok v ∧
      v.val = ExtModel.trimWhitespace value.val := ⟨_, rfl, Slice.from_val _ _⟩
  rw [Defs.Tower.originValue?, ← hvv] at hR
  unfold parse_origin_value
  rw [hv, bind_ok]
  simp only [core.str.Str.is_empty, bind_ok, core.str.Str.eq_ignore_ascii_case,
    decide_map_asciiLowercase_eq_null]
  by_cases hE : v.val = []
  · simp only [hE, List.isEmpty_nil, ite_true, WP.spec_ok] at hR ⊢
    exact hR
  · have hE' : v.val.isEmpty = false := List.isEmpty_eq_false_iff.2 hE
    simp only [hE', hE, Bool.false_eq_true, ite_false] at hR ⊢
    by_cases hN : Defs.Text.eqIgnoreAsciiCase v.val (Defs.utf8Bytes "null") = true
    · simp only [hN, ite_true, WP.spec_ok] at hR ⊢
      exact hR
    · simp only [hN, Bool.false_eq_true, ite_false] at hR ⊢
      simp only [http.uri.Uri.Insts.CoreConvertTryFromShared0StrInvalidUri.try_from, bind_ok]
      cases hU : ExtModel.uriTryFrom v.val with
      | Err e =>
        simp only [hU] at hR
        simp only [core.result.Result.ok, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
        exact hR
      | Ok u =>
        simp only [hU] at hR
        simp only [core.result.Result.ok, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          http.uri.Uri.scheme_str]
        cases hS : ExtModel.uriSchemeStr u with
        | none =>
          simp only [hS] at hR
          simp only [Option.map_none, bind_ok,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
            WP.spec_ok]
          exact hR
        | some sc =>
          simp only [hS] at hR
          have hsc : (ExtModel.SliceString.toStr sc).val = ExtModel.utf8 sc.val := Slice.from_val _ _
          simp only [Option.map_some, bind_ok, to_ascii_lowercase_eq_of_eq_utf8 _ _ hsc,
            http.uri.Uri.authority]
          cases hA : ExtModel.uriAuthority u with
          | none =>
            simp only [hA] at hR
            simp only [bind_ok,
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
              WP.spec_ok]
            exact hR
          | some au =>
            simp only [hA] at hR
            have hhv : (ExtModel.authorityHost au).toStr.val =
                ExtModel.utf8 (ExtModel.authorityHost au).val := Slice.from_val _ _
            obtain ⟨nh, hnh, hnhv⟩ := Proofs.External.WP.exists_ok_of_spec
              (normalize_host_spec (ExtModel.authorityHost au).toStr ⟨_, hhv⟩)
            simp only [bind_ok, http.uri.authority.Authority.host, hnh,
              http.uri.authority.Authority.port_u16, WP.spec_ok]
            rw [← hR, hnhv _ hhv]

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::parse_allowed_origin`**
(TR25)

The result is `Defs.Tower.allowedOrigin? value.val` (upstream lines 1183–1208; patched 1344–1370,
hunk O2): after `trim`, an entry ending in `:*` gives a tuple with port `Any` when the rest is a
tuple without port, and `None` otherwise (also for `null:*` and for a rest with a port); any other
entry gives `Null` for `null`, a tuple with port `Exact` or `Unspecified`, or `None` (TRSR-B12).
Holds for every joint outcome of the opaque URI functions (TRD9); the host and the port of the
authority are those of the exact `Authority` model (HVD3). No premise. Internal (private; called by
TR26 and `warn_on_portless_allowed_origins`, not translated). -/
@[step]
theorem parse_allowed_origin_spec (value : Str) :
    parse_allowed_origin value ⦃ (result : Option AllowedOrigin) =>
      result = Defs.Tower.allowedOrigin? value.val ⦄ := by
  generalize hR : Defs.Tower.allowedOrigin? value.val = R
  obtain ⟨v, hv, hvv⟩ : ∃ v, transport.streamable_http_server.tower.prim.trim value = ok v ∧
      v.val = ExtModel.trimWhitespace value.val := ⟨_, rfl, Slice.from_val _ _⟩
  rw [Defs.Tower.allowedOrigin?, ← hvv] at hR
  have hsuf : (toStr ":*").val = Defs.utf8Bytes ":*" := Proofs.External.Utf8.toStr_val _ _
  have hlen : (Defs.utf8Bytes ":*").length = 2 := by decide +kernel
  unfold parse_allowed_origin
  rw [hv, bind_ok]
  by_cases hs : Defs.utf8Bytes ":*" <:+ v.val
  · simp only [hs, ite_true] at hR
    obtain ⟨b, hb, hbv⟩ : ∃ b : Str, transport.streamable_http_server.tower.prim.strip_suffix v
        (toStr ":*") = ok (some b) ∧ b.val = v.val.take (v.val.length - 2) := by
      have hs' : (toStr ":*").val <:+ v.val := hsuf ▸ hs
      refine ⟨Slice.from (v.val.take (v.val.length - (toStr ":*").val.length))
        (ExtModel.length_take_le_max v _), ?_, ?_⟩
      · simp only [transport.streamable_http_server.tower.prim.strip_suffix,
          transport.auth.prim.strip_suffix, hs', ite_true]
      · rw [Slice.from_val, hsuf, hlen]
    rw [hb, bind_ok]
    simp only
    obtain ⟨o, ho, hov⟩ := Proofs.External.WP.exists_ok_of_spec (parse_origin_value_spec b)
    rw [ho, bind_ok, hov, hbv]
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    cases hO : Defs.Tower.originValue? (v.val.take (v.val.length - 2)) with
    | none =>
      simp only [hO] at hR
      simp only [bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        WP.spec_ok]
      exact hR
    | some no =>
      simp only [hO] at hR
      cases no with
      | Null =>
        simp only [bind_ok, WP.spec_ok] at hR ⊢
        exact hR
      | Tuple sc h p =>
        cases p with
        | none =>
          simp only [bind_ok, WP.spec_ok] at hR ⊢
          exact hR
        | some pt =>
          simp only [bind_ok, WP.spec_ok] at hR ⊢
          exact hR
  · have hn : transport.streamable_http_server.tower.prim.strip_suffix v (toStr ":*") =
        ok none := by
      simp only [transport.streamable_http_server.tower.prim.strip_suffix,
        transport.auth.prim.strip_suffix, hsuf, hs, ite_false]
    rw [hn, bind_ok]
    simp only
    simp only [hs, ite_false] at hR
    obtain ⟨o, ho, hov⟩ := Proofs.External.WP.exists_ok_of_spec (parse_origin_value_spec v)
    rw [ho, bind_ok, hov]
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    cases hO : Defs.Tower.originValue? v.val with
    | none =>
      simp only [hO] at hR
      simp only [bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        WP.spec_ok]
      exact hR
    | some no =>
      simp only [hO] at hR
      cases no with
      | Null =>
        simp only [bind_ok, WP.spec_ok] at hR ⊢
        exact hR
      | Tuple sc h p =>
        cases p with
        | none =>
          simp only [bind_ok, core.option.Option.map_or, WP.spec_ok] at hR ⊢
          exact hR
        | some pt =>
          simp only [bind_ok, core.option.Option.map_or,
            P.Insts.CoreOpsFunctionFnOnceTupleU16AllowedPort.call_once,
            transport.streamable_http_server.tower.AllowedPort.Exact.constructor, WP.spec_ok] at hR ⊢
          exact hR

/-- The scheme of a tuple origin that `originValue?` gives fits a slice: it is a lowercased
`SliceString`. -/
theorem length_utf8_le_of_originValue?_eq_tuple {l : List U8} {sc h : String}
    {p : Option U16} (hl : Defs.Tower.originValue? l = some (.Tuple sc h p)) :
    (ExtModel.utf8 sc).length ≤ Usize.max := by
  unfold Defs.Tower.originValue? at hl
  dsimp only at hl
  split_ifs at hl
  · simp at hl
  revert hl
  cases ExtModel.uriTryFrom (ExtModel.trimWhitespace l) with
  | Err e => simp
  | Ok u =>
    cases hS : ExtModel.uriSchemeStr u with
    | none => simp [hS]
    | some scheme =>
      cases hA : ExtModel.uriAuthority u with
      | none => simp [hS, hA]
      | some a =>
        intro hl
        simp only [hS, hA, Option.some.injEq, NormalizedOrigin.Tuple.injEq] at hl
        rw [← hl.1, Proofs.External.Auth.utf8_map_toLower, List.length_map]
        exact scheme.property

/-- The scheme of a tuple allowed origin that `allowedOrigin?` gives fits a slice. -/
theorem length_utf8_le_of_allowedOrigin?_eq_tuple {l : List U8} {sc h : String}
    {p : AllowedPort} (hl : Defs.Tower.allowedOrigin? l = some (.Tuple sc h p)) :
    (ExtModel.utf8 sc).length ≤ Usize.max := by
  unfold Defs.Tower.allowedOrigin? at hl
  dsimp only at hl
  split_ifs at hl
  · cases hO : Defs.Tower.originValue? (List.take ((ExtModel.trimWhitespace l).length - 2)
        (ExtModel.trimWhitespace l)) with
    | none => simp [hO] at hl
    | some o =>
      rw [hO] at hl
      rcases o with _ | ⟨sc', h', _ | p'⟩
      · simp at hl
      · simp only [Option.some.injEq, AllowedOrigin.Tuple.injEq] at hl
        rw [← hl.1]
        exact length_utf8_le_of_originValue?_eq_tuple hO
      · simp at hl
  · cases hO : Defs.Tower.originValue? (ExtModel.trimWhitespace l) with
    | none => simp [hO] at hl
    | some o =>
      rw [hO] at hl
      rcases o with _ | ⟨sc', h', p'⟩
      · simp at hl
      · simp only [Option.some.injEq, AllowedOrigin.Tuple.injEq] at hl
        rw [← hl.1]
        exact length_utf8_le_of_originValue?_eq_tuple hO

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
@[step]
theorem origin_is_allowed_spec (origin : NormalizedOrigin) (allowed_origins : Slice String)
    (h_fits : ∀ e ∈ allowed_origins.val, Defs.Skill.UsizeFits e) :
    origin_is_allowed origin allowed_origins ⦃ (result : Bool) =>
      result = Defs.Tower.originIsAllowed origin allowed_origins.val ⦄ := by
  have hstep : ∀ e ∈ allowed_origins.val,
      origin_is_allowed.closure.Insts.CoreOpsFunctionFnMutTupleShared2StringBool.call_mut origin e =
        ok ((match Defs.Tower.allowedOrigin? (Defs.utf8Bytes e) with
          | none => false
          | some a => Defs.Tower.originAdmits a origin), origin) := by
    intro e he
    obtain ⟨s, hs, hsv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec e (h_fits e he))
    obtain ⟨o, ho, hov⟩ := Proofs.External.WP.exists_ok_of_spec (parse_allowed_origin_spec s)
    rw [hsv, ← Proofs.External.Utf8.utf8Bytes_eq_utf8] at hov
    simp only [origin_is_allowed.closure.Insts.CoreOpsFunctionFnMutTupleShared2StringBool.call_mut,
      hs, ho, bind_ok, hov]
    cases hA : Defs.Tower.allowedOrigin? (Defs.utf8Bytes e) with
    | none => rfl
    | some a =>
      cases a with
      | Null =>
        cases origin <;> rfl
      | Tuple asc ahs apt =>
        cases origin with
        | Null => rfl
        | Tuple os oh op =>
          simp only [alloc.string.String.Insts.CoreCmpPartialEqString.eq, bind_ok,
            Defs.Tower.originAdmits]
          by_cases h1 : asc = os
          · subst h1
            by_cases h2 : ahs = oh
            · subst h2
              have hfit : asc.utf8ByteSize ≤ Usize.max := by
                rw [← Proofs.External.Utf8.length_utf8]
                exact length_utf8_le_of_allowedOrigin?_eq_tuple hA
              obtain ⟨s1, hs1, hs1v⟩ := Proofs.External.WP.exists_ok_of_spec
                (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec asc hfit)
              obtain ⟨b, hb, hbv⟩ := Proofs.External.WP.exists_ok_of_spec
                (AllowedPort.matches_spec apt s1 op)
              simp only [decide_true, ite_true, hs1, bind_ok, hb, beq_self_eq_true,
                Bool.true_and]
              cases apt with
              | Any => simp only at hbv; rw [hbv]
              | Unspecified => simp only at hbv; rw [hbv]
              | Exact p =>
                simp only at hbv
                rw [hs1v, ← Proofs.External.Utf8.utf8Bytes_eq_utf8] at hbv
                congr 2
                cases b <;> simp_all
            · simp [h2]
          · simp [h1]
  obtain ⟨n, hn⟩ := sliceIterAny_eq_of_forall_mem
    origin_is_allowed.closure.Insts.CoreOpsFunctionFnMutTupleShared2StringBool
    (fun e => match Defs.Tower.allowedOrigin? (Defs.utf8Bytes e) with
      | none => false
      | some a => Defs.Tower.originAdmits a origin) origin allowed_origins.val hstep
  unfold origin_is_allowed
  simp only [bind_ok, core.slice.Slice.iter,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any, List.drop_zero, hn,
    uncurry_apply_pair, Defs.Tower.originIsAllowed, WP.spec_ok]
  rfl

end rmcp.transport.streamable_http_server.tower

/-! ### Witnesses of the premises of TR20–TR26

Concrete inputs that meet the whole premise set of each statement (for a `Str` argument, the `Str`
whose bytes are the given text), as in drafter A's file. -/

/-- A list of at most `2^32 - 1` elements fits in a slice. -/
private theorem short_le_usizeMax {α : Type} (l : List α) (h : l.length ≤ 4294967295) :
    l.length ≤ Usize.max := by
  have : (4294967295 : Nat) ≤ Usize.max := by scalar_tac
  omega

/-- A string of at most `2^32 - 1` UTF-8 bytes fits a slice (`Defs.Skill.UsizeFits`). -/
private theorem usizeFits_of_short (s : String) (h : s.utf8ByteSize ≤ 4294967295) :
    Defs.Skill.UsizeFits s := by
  unfold Defs.Skill.UsizeFits
  have : (4294967295 : Nat) ≤ Usize.max := by scalar_tac
  exact le_trans h this

/-- The byte `0xFF` is not UTF-8 (it never occurs in UTF-8). -/
private theorem not_isUtf8_ff : ¬ ExtModel.IsUtf8 [0xFF#u8] := by
  rintro ⟨t, h⟩
  have hnone : ExtModel.strOfBytes? [0xFF#u8] = none := by decide +kernel
  exact (Proofs.External.Utf8.strOfBytes?_eq_none_iff _).mp hnone t h

/-- TR20, TR21 (with any port), TR22: the `Str` `localhost` meets the UTF-8 premise. -/
example : ∃ host : Str, host.val = Defs.utf8Bytes "localhost" ∧ ExtModel.IsUtf8 host.val :=
  ⟨Slice.from _ (short_le_usizeMax _ (by decide +kernel)), Slice.from_val _ _, _,
    Slice.from_val _ _⟩

/-- `normalize_host_fail` (TR20), `normalize_authority_fail` (TR21, with any port): the `Str` of
the byte `0xFF` meets the premise `¬ IsUtf8`. -/
example : ∃ host : Str, host.val = [0xFF#u8] ∧ ¬ ExtModel.IsUtf8 host.val :=
  ⟨Slice.from _ (short_le_usizeMax _ (by decide)), Slice.from_val _ _, by
    rw [Slice.from_val]; exact not_isUtf8_ff⟩

/-- TR23 (with any host) and TR26 (with any origin): the one-entry allowlist `["localhost"]`, a
`Slice String`, meets the premise `h_fits`. -/
example : ∃ allowed : Slice String, allowed.val = ["localhost"] ∧
    ∀ e ∈ allowed.val, Defs.Skill.UsizeFits e := by
  refine ⟨Slice.from _ (short_le_usizeMax _ (by decide)), Slice.from_val _ _, ?_⟩
  rw [Slice.from_val]
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  exact usizeFits_of_short _ (by decide +kernel)

/-! ## TR30–TR34: the SSE retry policies (`client_side_sse.rs`; top-level)

For `formal/specs/Specs/Transport/Common/ClientSideSse.lean`. The three `retry` methods are the
public trait `SseRetryPolicy` (line 168) implemented for the public types `FixedInterval`,
`ExponentialBackoff`, `NeverRetry`; the two `Default`s are public impls. No verified function
calls them. -/

namespace rmcp.transport.common.client_side_sse

/-- **Spec theorem for `<FixedInterval as SseRetryPolicy>::retry`** (TR30)

`None` when the attempt limit is reached (`max_times = Some(m)` and `current_times ≥ m`), else
`Some(duration)` (`client_side_sse.rs` lines 179–188, the method lines 180–187, the limit test
lines 181–185; `Defs.TransportClient.retryLimitReached`).
So `max_times = Some(0)` never retries, and `None` retries forever (TRSR-B3). No premise. -/
@[step]
theorem FixedInterval.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry_spec
    (self : FixedInterval) (current_times : Usize) :
    FixedInterval.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry self current_times
      ⦃ (result : Option core.time.Duration) =>
      result = if Defs.TransportClient.retryLimitReached (self.max_times.map (·.val))
          current_times.val then none else some self.duration ⦄ := by
  unfold FixedInterval.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry
  rcases self with ⟨mt, d⟩
  cases mt with
  | none => simp [Defs.TransportClient.retryLimitReached, WP.spec_ok]
  | some m =>
    simp only [Option.map_some, Defs.TransportClient.retryLimitReached]
    by_cases h : m.val ≤ current_times.val
    · have h' : current_times ≥ m := h
      simp [h, h', WP.spec_ok]
    · have h' : ¬ current_times ≥ m := h
      simp [h, h', WP.spec_ok]

/-- The nanosecond count of a `Duration` built from `s` seconds and `n < 10^9` nanoseconds. -/
theorem durationNanos_lt_compare (x y : core.time.Duration) :
    ((compare x.secs.val y.secs.val).then (compare x.nanos.val y.nanos.val) = .lt) ↔
      Defs.TransportClient.durationNanos x < Defs.TransportClient.durationNanos y := by
  have hx := x.nanos_lt
  have hy := y.nanos_lt
  unfold Defs.TransportClient.durationNanos
  rcases Nat.lt_trichotomy x.secs.val y.secs.val with h | h | h
  · have : compare x.secs.val y.secs.val = .lt := Nat.compare_eq_lt.2 h
    rw [this, Ordering.lt_then]
    simp only [true_iff]
    have : x.secs.val + 1 ≤ y.secs.val := h
    nlinarith
  · rw [Nat.compare_eq_eq.mpr h, Ordering.eq_then, Nat.compare_eq_lt, h]
    omega
  · have : compare x.secs.val y.secs.val = .gt := Nat.compare_eq_gt.2 h
    rw [this]
    simp only [Ordering.gt_then, reduceCtorEq, false_iff, not_lt]
    have : y.secs.val + 1 ≤ x.secs.val := h
    nlinarith

theorem duration_min_eq (a b : core.time.Duration) :
    ∃ c, core.cmp.Ord.min.trait_default core.time.Duration.Insts.CoreCmpOrd a b = ok c ∧
      Defs.TransportClient.durationNanos c =
        min (Defs.TransportClient.durationNanos a) (Defs.TransportClient.durationNanos b) := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body,
    core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body,
    core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp]
  by_cases h : Defs.TransportClient.durationNanos b < Defs.TransportClient.durationNanos a
  · have h' := (durationNanos_lt_compare b a).2 h
    refine ⟨b, by simp [h'], ?_⟩
    omega
  · have h' : ¬ ((compare b.secs.val a.secs.val).then (compare b.nanos.val a.nanos.val) = .lt) :=
      fun e => h ((durationNanos_lt_compare b a).1 e)
    refine ⟨a, by simp [h'], ?_⟩
    omega

theorem durationNanos_max_eq (h) :
    Defs.TransportClient.durationNanos
      { secs := ⟨BitVec.ofNat 64 U64.max⟩, nanos := 999999999#u32, nanos_lt := h } =
      Defs.TransportClient.maxDurationNanos := by
  have hU : U64.max = 2 ^ 64 - 1 := by scalar_tac
  have e1 : (⟨BitVec.ofNat 64 U64.max⟩ : U64).val = 2 ^ 64 - 1 := by rw [hU]; rfl
  unfold Defs.TransportClient.durationNanos Defs.TransportClient.maxDurationNanos
  rw [e1]
  rfl

theorem saturating_mul_eq (d : core.time.Duration) (r : U32) :
    ∃ c, core.time.Duration.saturating_mul d r = ok c ∧
      Defs.TransportClient.durationNanos c =
        min (Defs.TransportClient.durationNanos d * r.val) Defs.TransportClient.maxDurationNanos := by
  have hn := d.nanos_lt
  have key : Defs.TransportClient.durationNanos d * r.val =
      (d.secs.val * r.val + d.nanos.val * r.val / 1000000000) * 1000000000 +
        d.nanos.val * r.val % 1000000000 := by
    unfold Defs.TransportClient.durationNanos
    have := Nat.div_add_mod (d.nanos.val * r.val) 1000000000
    nlinarith
  have hmod : d.nanos.val * r.val % 1000000000 < 1000000000 := Nat.mod_lt _ (by decide)
  have hU : U64.max = 2 ^ 64 - 1 := by scalar_tac
  have v64 : ∀ x : Nat, x < 2 ^ 64 → (⟨BitVec.ofNat 64 x⟩ : U64).val = x := by
    intro x hx; simp only [UScalar.val]; exact Nat.mod_eq_of_lt hx
  have v32 : ∀ x : Nat, x < 2 ^ 32 → (⟨BitVec.ofNat 32 x⟩ : U32).val = x := by
    intro x hx; simp only [UScalar.val]; exact Nat.mod_eq_of_lt hx
  unfold core.time.Duration.saturating_mul
  dsimp only
  split_ifs with h
  · refine ⟨_, rfl, ?_⟩
    have e1 := v64 (d.secs.val * r.val + d.nanos.val * r.val / 1000000000) (by omega)
    have e2 := v32 (d.nanos.val * r.val % 1000000000) (by omega)
    simp only [Defs.TransportClient.durationNanos] at key ⊢
    rw [e1, e2, key]
    unfold Defs.TransportClient.maxDurationNanos
    omega
  · refine ⟨_, rfl, ?_⟩
    rw [durationNanos_max_eq, key]
    have h' : 2 ^ 64 - 1 < d.secs.val * r.val + d.nanos.val * r.val / 1000000000 := by
      rw [← hU]; omega
    clear h
    unfold Defs.TransportClient.maxDurationNanos
    generalize d.secs.val * r.val + d.nanos.val * r.val / 1000000000 = a at h' ⊢
    generalize d.nanos.val * r.val % 1000000000 = b at hmod ⊢
    omega

theorem saturating_pow_two_val (n : Usize) :
    (⟨BitVec.ofNat 32 (ExtModel.saturatingPowU32 (2#u32 : U32).val
      (UScalar.cast .U32 n).val)⟩ : U32).val = Defs.TransportClient.backoffMultiplier n.val := by
  have hc : (UScalar.cast UScalarTy.U32 n).val = n.val % 2 ^ 32 := UScalar.cast_val_eq _ n
  have h2 : (2#u32 : U32).val = 2 := by scalar_tac
  have hU : U32.max = 2 ^ 32 - 1 := by scalar_tac
  have v32 : ∀ x : Nat, x < 2 ^ 32 → (⟨BitVec.ofNat 32 x⟩ : U32).val = x := by
    intro x hx; simp only [UScalar.val]; exact Nat.mod_eq_of_lt hx
  rw [hc, h2]
  unfold ExtModel.saturatingPowU32 Defs.TransportClient.backoffMultiplier
  have hlt : n.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  by_cases h : n.val % 2 ^ 32 < 32
  · have hp : 2 ^ (n.val % 2 ^ 32) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : min (2 ^ (n.val % 2 ^ 32)) U32.max = 2 ^ (n.val % 2 ^ 32) := by
      rw [hU]; exact min_eq_left (by omega)
    rw [ite_eq_right (by decide), ite_eq_right (by omega), hm, ite_eq_left h, v32 _ (by omega)]
  · rw [ite_eq_right (by decide), ite_eq_left (by omega), ite_eq_right h, hU, v32 _ (by omega)]

/-- **Spec theorem for `<ExponentialBackoff as SseRetryPolicy>::retry`** (TR31)

`None` when the attempt limit is reached, as TR30 (`Some(0)` never retries, `None` retries
forever, TRSR-B3); otherwise `Some(d)` with `d`, in nanoseconds,
`Defs.TransportClient.backoffDelayNanos base_duration max_delay current_times`: the base times
`2^(current_times mod 2^32)` saturated at `u32::MAX`, saturated at `Duration::MAX`, then capped by
`max_delay` if set (`client_side_sse.rs` lines 229–247, the method lines 230–246: the limit test
lines 231–235, the multiplier line 240, the product line 241, the cap lines 242–245). The exponent
is the truncating cast `current_times as u32` (line 240), so the delay drops back to the base at
`current_times = 2^32` (TRSR-B1); without `max_delay` the delay grows to the base times
`u32::MAX = 2^32 − 1`, saturated at `Duration::MAX`: about 136 years for the default base of one
second (TR33) (TRSR-B2).
A `Duration` is determined by its nanosecond count, so this gives the result. No premise. -/
@[step]
theorem ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry_spec
    (self : ExponentialBackoff) (current_times : Usize) :
    ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry self
      current_times ⦃ (result : Option core.time.Duration) =>
      result.map Defs.TransportClient.durationNanos =
        if Defs.TransportClient.retryLimitReached (self.max_times.map (·.val)) current_times.val
        then none
        else some (Defs.TransportClient.backoffDelayNanos self.base_duration self.max_delay
          current_times.val) ⦄ := by
  obtain ⟨d, hd, hdv⟩ := saturating_mul_eq self.base_duration
    ⟨BitVec.ofNat 32 (ExtModel.saturatingPowU32 (2#u32 : U32).val
      (UScalar.cast .U32 current_times).val)⟩
  rw [saturating_pow_two_val] at hdv
  have body : ∀ md : Option core.time.Duration, md = self.max_delay →
      (match md with
        | none => ok (some d)
        | some max_delay => do
          let delay1 ← core.cmp.Ord.min.trait_default core.time.Duration.Insts.CoreCmpOrd d
            max_delay
          ok (some delay1)) ⦃ (result : Option core.time.Duration) =>
        result.map Defs.TransportClient.durationNanos =
          some (Defs.TransportClient.backoffDelayNanos self.base_duration self.max_delay
            current_times.val) ⦄ := by
    intro md hmd
    unfold Defs.TransportClient.backoffDelayNanos
    rw [← hmd, ← hdv]
    cases md with
    | none => simp [WP.spec_ok]
    | some md =>
      obtain ⟨c, hc, hcv⟩ := duration_min_eq d md
      simp [hc, hcv, WP.spec_ok]
  unfold ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry
  simp only [lift, core.num.U32.saturating_pow, bind_ok, hd]
  cases hmt : self.max_times with
  | none =>
    simp only [Option.map_none, Defs.TransportClient.retryLimitReached, Bool.false_eq_true,
      ite_false]
    exact body _ rfl
  | some mt =>
    by_cases h : mt.val ≤ current_times.val
    · have h' : current_times ≥ mt := h
      simp [h, h', Defs.TransportClient.retryLimitReached, WP.spec_ok]
    · have h' : ¬ current_times ≥ mt := h
      simp only [h', ite_false, Option.map_some, Defs.TransportClient.retryLimitReached,
        decide_eq_true_eq, h]
      exact body _ rfl

/-- **Spec theorem for `<NeverRetry as SseRetryPolicy>::retry`** (TR32)

Always `None` (`client_side_sse.rs` lines 253–257, the method lines 254–256). No premise. -/
@[step]
theorem NeverRetry.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry_spec
    (self : NeverRetry) (_current_times : Usize) :
    NeverRetry.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry self _current_times
      ⦃ (result : Option core.time.Duration) =>
      result = none ⦄ := by
  simp only [NeverRetry.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry, WP.spec_ok]

/-- **Spec theorem for `Default for ExponentialBackoff`** (TR33)

No attempt limit, a base duration of one second (`DEFAULT_DURATION = Duration::from_millis(1000)`,
line 216) and no `max_delay` (`client_side_sse.rs` lines 219–227, the method lines 220–226): retried
forever with a delay that is not capped (TRSR-B2). No premise. -/
@[step]
theorem ExponentialBackoff.Insts.CoreDefaultDefault.default_spec :
    ExponentialBackoff.Insts.CoreDefaultDefault.default ⦃ (result : ExponentialBackoff) =>
      result.max_times = none ∧
      result.base_duration.secs = 1#u64 ∧ result.base_duration.nanos = 0#u32 ∧
      result.max_delay = none ⦄ := by
  simp only [ExponentialBackoff.Insts.CoreDefaultDefault.default,
    ExponentialBackoff.DEFAULT_DURATION, core.time.Duration.from_millis, bind_ok, WP.spec_ok]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> trivial

/-- **Spec theorem for `Default for FixedInterval`** (TR34)

No attempt limit and a duration of one second (`DEFAULT_MIN_DURATION =
Duration::from_millis(1000)`, line 191; `client_side_sse.rs` lines 194–201, the method lines
195–200). No premise. -/
@[step]
theorem FixedInterval.Insts.CoreDefaultDefault.default_spec :
    FixedInterval.Insts.CoreDefaultDefault.default ⦃ (result : FixedInterval) =>
      result.max_times = none ∧
      result.duration.secs = 1#u64 ∧ result.duration.nanos = 0#u32 ⦄ := by
  simp only [FixedInterval.Insts.CoreDefaultDefault.default,
    FixedInterval.DEFAULT_MIN_DURATION, core.time.Duration.from_millis, bind_ok, WP.spec_ok]
  refine ⟨?_, ?_, ?_⟩ <;> trivial

end rmcp.transport.common.client_side_sse

/-! ## TR35–TR38, TR43, TR44: `streamable_http_client.rs`

TR35–TR37 and TR44 are top-level (public, no verified caller), for
`formal/specs/Specs/Transport/StreamableHttpClient.lean`; TR38 (`pub(crate)`, line 275) and TR43
(private) are internal, for
`formal/proofs/Proofs/Internal/Transport/StreamableHttpClient.lean`. -/

namespace rmcp.transport.streamable_http_client

/-- **Spec theorem for `HttpStatusError::new`** (TR35, top-level)

The status unchanged and the `Retry-After` value kept exactly when it has at most
`MAX_RETRY_AFTER_BYTES = 128` UTF-8 bytes, else dropped (`streamable_http_client.rs` lines 180,
207–212: `retry_after.filter(|value| value.len() <= MAX_RETRY_AFTER_BYTES)`); the value is not
otherwise checked (any text of at most 128 bytes is kept, TRSR-B4) and the status not restricted
(the doc comment, lines 203–206). Premise: a
given value fits a slice (`Defs.Skill.UsizeFits`, the bound of the model of `String::len`; every
Rust `String` meets it). -/
@[step]
theorem HttpStatusError.new_spec (status : U16) (retry_after : Option String)
    (h_fits : ∀ s, retry_after = some s → Defs.Skill.UsizeFits s) :
    HttpStatusError.new status retry_after ⦃ (result : HttpStatusError) =>
      result =
        { status,
          retry_after := retry_after.filter (fun s => decide (s.utf8ByteSize ≤ 128)) } ⦄ := by
  unfold HttpStatusError.new
  cases retry_after with
  | none => simp [core.option.Option.filter, WP.spec_ok]
  | some s =>
    have hs := h_fits s rfl
    obtain ⟨b, hb, hbv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.as_bytes_spec s hs)
    have hlen : b.length = s.utf8ByteSize := by
      show b.val.length = _
      rw [hbv, Proofs.External.Utf8.length_utf8]
    have hm : MAX_RETRY_AFTER_BYTES.val = 128 := by
      unfold MAX_RETRY_AFTER_BYTES; rfl
    simp only [core.option.Option.filter,
      HttpStatusError.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StringBool.call_once,
      alloc.string.String.len, hb, bind_ok]
    by_cases h : s.utf8ByteSize ≤ 128
    · have h' : Slice.len b ≤ MAX_RETRY_AFTER_BYTES := by
        show (Slice.len b).val ≤ MAX_RETRY_AFTER_BYTES.val
        rw [Slice.len_val, hlen, hm]; exact h
      simp [h, h', WP.spec_ok, Option.filter]
    · have h' : ¬ Slice.len b ≤ MAX_RETRY_AFTER_BYTES := by
        show ¬ (Slice.len b).val ≤ MAX_RETRY_AFTER_BYTES.val
        rw [Slice.len_val, hlen, hm]; exact h
      simp [h, h', WP.spec_ok, Option.filter]

/-- **Spec theorem for `InsufficientScopeError::can_upgrade`** (TR36, top-level)

`true` exactly when a required scope is known (`streamable_http_client.rs` lines 169–172). No
premise. -/
@[step]
theorem InsufficientScopeError.can_upgrade_spec (self : InsufficientScopeError) :
    InsufficientScopeError.can_upgrade self ⦃ (result : Bool) =>
      result = self.required_scope.isSome ⦄ := by
  simp only [InsufficientScopeError.can_upgrade, core.option.Option.is_some, WP.spec_ok]

/-- **Spec theorem for `InsufficientScopeError::get_required_scope`** (TR37, top-level)

The text of the required scope, `None` if there is none (`streamable_http_client.rs` lines
174–177, `self.required_scope.as_deref()`). Premise: the scope fits a slice
(`Defs.Skill.UsizeFits`, the bound of the model of `String::deref`). -/
@[step]
theorem InsufficientScopeError.get_required_scope_spec (self : InsufficientScopeError)
    (h_fits : ∀ s, self.required_scope = some s → Defs.Skill.UsizeFits s) :
    InsufficientScopeError.get_required_scope self ⦃ (result : Option Str) =>
      result.map (·.val) = self.required_scope.map Defs.utf8Bytes ⦄ := by
  unfold InsufficientScopeError.get_required_scope
  rcases self with ⟨e, rs⟩
  cases rs with
  | none => simp [core.option.Option.as_deref, WP.spec_ok]
  | some s =>
    obtain ⟨b, hb, hbv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec s (h_fits s rfl))
    simp [core.option.Option.as_deref, hb, hbv, WP.spec_ok,
      Proofs.External.Utf8.utf8Bytes_eq_utf8]

/-- The UTF-8 encoding of a char has `Char.utf8Size` bytes. -/
theorem length_charUtf8 (c : Char) : (Proofs.External.Auth.charUtf8 c).length = c.utf8Size := by
  rw [Proofs.External.Utf8.length_utf8]
  simp

/-- Char boundaries after a prefix, in front of a sequence of char encodings. -/
theorem isCharBoundary_append_flatMap (A : List U8) (cs : List Char) (j : Nat) :
    ExtModel.isCharBoundary (A ++ cs.flatMap Proofs.External.Auth.charUtf8) (A.length + j) =
      ExtModel.isCharBoundary (cs.flatMap Proofs.External.Auth.charUtf8) j := by
  unfold ExtModel.isCharBoundary
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.add_zero, ite_true]
    by_cases hA : A.length = 0
    · simp [hA]
    simp only [hA, ite_false, List.length_append]
    rcases cs with _ | ⟨c, cs⟩
    · simp
    · have hne := Proofs.External.Auth.charUtf8_ne_nil c
      have hpos : 0 < (Proofs.External.Auth.charUtf8 c).length := List.length_pos_of_ne_nil hne
      simp only [List.flatMap_cons, List.length_append]
      rw [ite_eq_right (by omega)]
      obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil hne
      have hx := Proofs.External.Auth.lt_or_le_of_mem_head?_charUtf8 c x (by rw [hxt]; rfl)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hxt]
      simpa using hx
  · simp only [Nat.pos_iff_ne_zero.1 hj, ite_false, List.length_append,
      show A.length + j ≠ 0 by omega]
    have h1 : (A.length + (cs.flatMap Proofs.External.Auth.charUtf8).length ≤ A.length + j) =
        ((cs.flatMap Proofs.External.Auth.charUtf8).length ≤ j) := by
      apply propext; omega
    have h2 : (A.length + j = A.length + (cs.flatMap Proofs.External.Auth.charUtf8).length) =
        (j = (cs.flatMap Proofs.External.Auth.charUtf8).length) := by
      apply propext; omega
    simp only [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]

/-- `Defs.TransportClient.utf8Prefix n` ends at the largest char boundary at most `n`: its
encoding is the prefix of that length, which is a char boundary, and no larger position up to
`n` is one. -/
theorem utf8Prefix_boundary (cs : List Char) (n : Nat) :
    ((Defs.TransportClient.utf8Prefix n cs).flatMap Proofs.External.Auth.charUtf8).length ≤ n ∧
    (cs.flatMap Proofs.External.Auth.charUtf8).take ((Defs.TransportClient.utf8Prefix n cs).flatMap Proofs.External.Auth.charUtf8).length =
      (Defs.TransportClient.utf8Prefix n cs).flatMap Proofs.External.Auth.charUtf8 ∧
    ExtModel.isCharBoundary (cs.flatMap Proofs.External.Auth.charUtf8)
      ((Defs.TransportClient.utf8Prefix n cs).flatMap Proofs.External.Auth.charUtf8).length = true ∧
    ∀ e, ((Defs.TransportClient.utf8Prefix n cs).flatMap Proofs.External.Auth.charUtf8).length < e → e ≤ n →
      e < (cs.flatMap Proofs.External.Auth.charUtf8).length → ExtModel.isCharBoundary (cs.flatMap Proofs.External.Auth.charUtf8) e = false := by
  induction cs generalizing n with
  | nil =>
    simp only [Defs.TransportClient.utf8Prefix, List.flatMap_nil, List.length_nil, Nat.zero_le,
      List.take_nil, true_and]
    refine ⟨rfl, fun e _ _ he => absurd he (Nat.not_lt_zero _)⟩
  | cons c cs ih =>
    by_cases hc : c.utf8Size ≤ n
    · obtain ⟨ha, hb, hcb, hd⟩ := ih (n - c.utf8Size)
      simp only [Defs.TransportClient.utf8Prefix, hc, ite_true, List.flatMap_cons, List.length_append,
        length_charUtf8]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [List.take_append, length_charUtf8, Nat.add_sub_cancel_left,
          List.take_of_length_le (by rw [length_charUtf8]; omega), hb]
      · have := isCharBoundary_append_flatMap (Proofs.External.Auth.charUtf8 c) cs
          ((Defs.TransportClient.utf8Prefix (n - c.utf8Size) cs).flatMap Proofs.External.Auth.charUtf8).length
        rw [length_charUtf8] at this
        rw [this]; exact hcb
      · intro e h1 h2 h3
        obtain ⟨j, rfl⟩ : ∃ j, e = (Proofs.External.Auth.charUtf8 c).length + j := ⟨e - (Proofs.External.Auth.charUtf8 c).length, by
          rw [length_charUtf8]; omega⟩
        rw [isCharBoundary_append_flatMap]
        simp only [length_charUtf8] at h1 h2 h3
        exact hd j (by omega) (by omega) (by omega)
    · simp only [Defs.TransportClient.utf8Prefix, hc, ite_false, List.flatMap_nil, List.length_nil,
        Nat.zero_le, List.take_zero, true_and]
      refine ⟨by simp [ExtModel.isCharBoundary], ?_⟩
      intro e h1 h2 h3
      have hlt : e < (Proofs.External.Auth.charUtf8 c).length := by rw [length_charUtf8]; omega
      unfold ExtModel.isCharBoundary
      rw [ite_eq_right (by omega), ite_eq_right (by omega), List.getD_eq_getElem?_getD,
        List.flatMap_cons, List.getElem?_append_left hlt]
      have hmem : (Proofs.External.Auth.charUtf8 c)[e] ∈ (Proofs.External.Auth.charUtf8 c).tail := by
        have h' : e - 1 < (Proofs.External.Auth.charUtf8 c).tail.length := by rw [List.length_tail]; omega
        have := List.getElem_mem h'
        rw [List.getElem_tail] at this
        have he : e - 1 + 1 = e := by omega
        simp only [he] at this
        exact this
      have hv := Proofs.External.Auth.le_and_lt_of_mem_tail_charUtf8 c _ hmem
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      simp only [decide_eq_false_iff_not]
      omega

/-- A text of at most `n` bytes is its own `utf8Prefix n`. -/
theorem utf8Prefix_eq_self (cs : List Char) (n : Nat) (h : (cs.flatMap Proofs.External.Auth.charUtf8).length ≤ n) :
    Defs.TransportClient.utf8Prefix n cs = cs := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, length_charUtf8] at h
    simp only [Defs.TransportClient.utf8Prefix, show c.utf8Size ≤ n by omega, ite_true,
      ih (n - c.utf8Size) (by omega)]

/-- The loop of `json_rpc_body_preview` returns the largest char boundary at most its start. -/
theorem json_rpc_body_preview_loop_eq (lossy : alloc.borrow.Cow Str String) (S : Str)
    (hS : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString lossy =
      ok S)
    (k : Nat) (hk : ExtModel.isCharBoundary S.val k = true) :
    ∀ n (e : Usize), e.val - k = n → k ≤ e.val →
      (∀ j, k < j → j ≤ e.val → ExtModel.isCharBoundary S.val j = false) →
      ∃ r, json_rpc_body_preview_loop lossy e = ok r ∧ r.val = k := by
  intro n
  induction n with
  | zero =>
    intro e hn hle _
    have he : e.val = k := by omega
    refine ⟨e, ?_, he⟩
    rw [json_rpc_body_preview_loop, loop]
    unfold json_rpc_body_preview_loop.body
    by_cases hpos : e > 0#usize
    · simp only [hpos, ite_true, hS, bind_ok, core.str.Str.is_char_boundary, he, hk]
    · simp only [hpos, ite_false, bind_ok]
  | succ n ih =>
    intro e hn hle hj
    have hpos : e > 0#usize := by scalar_tac
    have hnb : ExtModel.isCharBoundary S.val e.val = false := hj e.val (by omega) (le_refl _)
    obtain ⟨e1, he1, he1v⟩ : ∃ e1 : Usize, e - 1#usize = ok e1 ∧ e1.val = e.val - 1 := by
      have := Usize.sub_spec (x := e) (y := 1#usize) (by scalar_tac)
      obtain ⟨z, hz, hzv⟩ := Proofs.External.WP.exists_ok_of_spec this
      exact ⟨z, hz, by scalar_tac⟩
    obtain ⟨r, hr, hrv⟩ := ih e1 (by omega) (by omega)
      (fun j h1 h2 => hj j h1 (by omega))
    refine ⟨r, ?_, hrv⟩
    have hb : json_rpc_body_preview_loop.body lossy e = ok (.cont e1) := by
      unfold json_rpc_body_preview_loop.body
      simp only [hpos, ite_true, hS, bind_ok, core.str.Str.is_char_boundary, hnb, Bool.false_eq_true,
        ite_false, he1]
    rw [json_rpc_body_preview_loop, loop]
    simp only [hb, bind_ok]
    rw [json_rpc_body_preview_loop] at hr
    exact hr

/-- `from_utf8_lossy` returns a `Cow` whose text is `Defs.TransportClient.lossyText`. -/
theorem from_utf8_lossy_eq (body : Slice U8)
    (h_size : ExtModel.strOfBytes? body.val = none →
      (Defs.TransportClient.lossyText body.val).utf8ByteSize ≤ ExtModel.maxStringBytes) :
    ∃ lossy S, alloc.string.String.from_utf8_lossy body = ok lossy ∧
      alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString lossy =
        ok S ∧
      S.val = ExtModel.utf8 (Defs.TransportClient.lossyText body.val) ∧
      alloc.borrow.Cow.into_owned Str.Insts.AllocBorrowToOwnedString lossy =
        ok (Defs.TransportClient.lossyText body.val) := by
  cases hv : ExtModel.strOfBytes? body.val with
  | some t =>
    have ht : Defs.TransportClient.lossyText body.val = t := by
      simp only [Defs.TransportClient.lossyText, hv]
    refine ⟨.Borrowed body, body, ?_, rfl, ?_, ?_⟩
    · simp only [alloc.string.String.from_utf8_lossy, hv]
    · rw [ht]; exact (Proofs.External.Utf8.strOfBytes?_eq_some_iff _ _).1 hv
    · simp only [alloc.borrow.Cow.into_owned, ht]
      show Str.Insts.AllocBorrowToOwnedString.to_owned body = ok t
      simp only [Str.Insts.AllocBorrowToOwnedString.to_owned, hv]
  | none =>
    have ht : Defs.TransportClient.lossyText body.val =
        String.ofList (ExtModel.utf8LossyChars body.val) := by
      simp only [Defs.TransportClient.lossyText, hv]
    have hs := h_size hv
    rw [ht] at hs ⊢
    have hlen : (ExtModel.utf8 (String.ofList (ExtModel.utf8LossyChars body.val))).length ≤
        Usize.max := by
      rw [Proofs.External.Utf8.length_utf8]
      exact le_trans hs Proofs.External.Utf8.maxStringBytes_le_usize_max
    refine ⟨.Owned (String.ofList (ExtModel.utf8LossyChars body.val)),
      Slice.from _ hlen, ?_, ?_, Slice.from_val _ _, rfl⟩
    · simp only [alloc.string.String.from_utf8_lossy, hv, ExtModel.growString, hs, ite_true,
        bind_ok]
    · show alloc.string.String.Insts.CoreBorrowBorrowStr.borrow _ = _
      simp only [alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_bytes, hlen,
        _root_.dite_true]
      rfl


/-- **Spec theorem for `json_rpc_body_preview`** (TR38, internal)

`Borrowed("<empty>")` for an empty body (lines 276–278); otherwise `Owned` of
`Defs.TransportClient.bodyPreview body`: the `String::from_utf8_lossy` text (line 279), whole if it
has at most 256 bytes (lines 280–282), else cut to its longest prefix of whole chars with at most
256 bytes (lines 283–287) (`streamable_http_client.rs` lines 272, 275–288; TRSR-B6). An empty
body and a body of the seven bytes `<empty>` give the same preview text (`Borrowed` and `Owned`
of `<empty>`, TRSR-B5). Premise: for a
body that is not UTF-8, the lossy text has at most `isize::MAX` bytes (`ExtModel.maxStringBytes`),
the final-size bound that the model of `from_utf8_lossy` checks (`ExtModel.growString`);
`json_rpc_body_preview_fail` shows it exact for the model. It is not a bound under which Rust never
panics: `from_utf8_lossy` (`alloc/src/string.rs` lines 632–658) starts from
`String::with_capacity(v.len())` (line 646) and grows by doubling, so a body of `2^62` bytes `a`
followed by `0xFF` makes the push of U+FFFD request a capacity of `2^63 + 2` bytes and panic,
although the lossy text has only `2^62 + 3` bytes. Such panics depend on the capacity history and
fall under the stated exception of the memory convention (`trusted/Rmcp/FunsExternal.lean`, module
docstring, lines 95–103: `ok` means "returns, or panics for memory reasons"). Internal
(`pub(crate)`, line 275; its callers in the client transport are not translated). -/
@[step]
theorem json_rpc_body_preview_spec (body : Slice U8)
    (h_size : ExtModel.strOfBytes? body.val = none →
      (Defs.TransportClient.lossyText body.val).utf8ByteSize ≤ ExtModel.maxStringBytes) :
    json_rpc_body_preview body ⦃ (result : alloc.borrow.Cow Str String) =>
      match result with
      | .Borrowed b => body.val = [] ∧ b.val = Defs.utf8Bytes "<empty>"
      | .Owned s => body.val ≠ [] ∧ s = Defs.TransportClient.bodyPreview body.val ⦄ := by
  unfold json_rpc_body_preview
  by_cases hne : body.val = []
  · have hlen : body.length = 0 := by simp [Slice.length, hne]
    simp only [core.slice.Slice.is_empty, hlen, decide_true, bind_ok, ite_true]
    exact (WP.spec_ok _).2 ⟨hne, by rw [Proofs.External.Utf8.toStr_val]; rfl⟩
  have hlen : ¬ body.length = 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
  obtain ⟨lossy, S, hl, hS, hSv, hown⟩ := from_utf8_lossy_eq body h_size
  generalize hT : Defs.TransportClient.lossyText body.val = T at hSv hown
  have hB : ExtModel.utf8 T = T.toList.flatMap Proofs.External.Auth.charUtf8 := by
    conv => lhs; rw [← String.ofList_toList (s := T)]
    rw [Proofs.External.Auth.utf8_ofList_eq_flatMap]
  have hP : Defs.TransportClient.bodyPreview body.val =
      String.ofList (Defs.TransportClient.utf8Prefix 256 T.toList) := by
    rw [Defs.TransportClient.bodyPreview, hT]
  simp only [core.slice.Slice.is_empty, hlen, decide_false, bind_ok, Bool.false_eq_true, ite_false,
    hl, hS, core.str.Str.len]
  by_cases hle : (ExtModel.utf8 T).length ≤ 256
  · have hc : (Slice.len S ≤ transport.streamable_http_client.JSON_RPC_BODY_PREVIEW_LEN) := by
      simp only [transport.streamable_http_client.JSON_RPC_BODY_PREVIEW_LEN]
      scalar_tac
    simp only [hc, ite_true, hown, bind_ok]
    refine (WP.spec_ok _).2 ⟨hne, ?_⟩
    rw [hP, utf8Prefix_eq_self _ _ (by rw [← hB]; exact hle), String.ofList_toList]
  · have hc : ¬ (Slice.len S ≤ transport.streamable_http_client.JSON_RPC_BODY_PREVIEW_LEN) := by
      simp only [transport.streamable_http_client.JSON_RPC_BODY_PREVIEW_LEN]
      scalar_tac
    obtain ⟨ha, hb, hcb, hd⟩ := utf8Prefix_boundary T.toList 256
    generalize hk : ((Defs.TransportClient.utf8Prefix 256 T.toList).flatMap Proofs.External.Auth.charUtf8).length = k
      at ha hb hcb hd
    rw [← hB] at hb hcb hd
    rw [← hSv] at hb hcb hd
    have hlen256 : (transport.streamable_http_client.JSON_RPC_BODY_PREVIEW_LEN).val = 256 := by
      simp only [transport.streamable_http_client.JSON_RPC_BODY_PREVIEW_LEN]; rfl
    obtain ⟨r, hr, hrv⟩ := json_rpc_body_preview_loop_eq lossy S hS k hcb (256 - k)
      transport.streamable_http_client.JSON_RPC_BODY_PREVIEW_LEN (by omega) (by omega)
      (fun j h1 h2 => hd j h1 (by omega) (by rw [hSv]; omega))
    obtain ⟨S2, hS2, hS2v⟩ : ∃ S2 : Str, Slice.from (S.val.take r.val)
        (ExtModel.length_take_le_max S _) = S2 ∧ S2.val = S.val.take r.val :=
      ⟨_, rfl, Slice.from_val _ _⟩
    have hidx : Str.Insts.CoreOpsIndexIndex.index
        core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr S { «end» := r } =
        ok S2 := by
      have hcbr : ExtModel.isCharBoundary S.val r.val = true := hrv ▸ hcb
      simp only [Str.Insts.CoreOpsIndexIndex.index,
        core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.index, hcbr, ite_true]
      rw [← hS2]
    have hS2v' : S2.val = ExtModel.utf8 (String.ofList (Defs.TransportClient.utf8Prefix 256 T.toList)) := by
      rw [hS2v, hrv, hb, Proofs.External.Auth.utf8_ofList_eq_flatMap]
    have hown2 : Str.Insts.AllocBorrowToOwnedString.to_owned S2 =
        ok (String.ofList (Defs.TransportClient.utf8Prefix 256 T.toList)) := by
      simp only [Str.Insts.AllocBorrowToOwnedString.to_owned, hS2v', Proofs.External.Utf8.strOfBytes?_utf8]
    simp only [hc, ite_false, hr, bind_ok, hidx, hown2]
    exact (WP.spec_ok _).2 ⟨hne, hP.symm⟩

/-- **Failure companion of `json_rpc_body_preview`** (TR38): a body that is not UTF-8 and whose
lossy text has more than `isize::MAX` bytes makes `from_utf8_lossy` panic (capacity overflow of
the `String` it builds, `alloc/src/string.rs` lines 632–658; `ExtModel.growString`). A witnessing
input: `2^62` bytes `0xFF` (one U+FFFD of 3 bytes each, so `3 · 2^62` bytes of lossy text), a Lean
`Slice` only. -/
theorem json_rpc_body_preview_fail (body : Slice U8)
    (h_invalid : ExtModel.strOfBytes? body.val = none)
    (h_size : ExtModel.maxStringBytes < (Defs.TransportClient.lossyText body.val).utf8ByteSize) :
    json_rpc_body_preview body = fail .panic := by
  have hne : body.val ≠ [] := by
    intro h
    rw [h] at h_invalid
    exact absurd h_invalid (by rw [← Proofs.External.Utf8.utf8_empty,
      Proofs.External.Utf8.strOfBytes?_utf8]; simp)
  have hl : Defs.TransportClient.lossyText body.val =
      String.ofList (ExtModel.utf8LossyChars body.val) := by
    simp only [Defs.TransportClient.lossyText, h_invalid]
  rw [hl] at h_size
  unfold json_rpc_body_preview
  have hlen : ¬ body.length = 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
  simp only [core.slice.Slice.is_empty, hlen, decide_false, bind_ok, Bool.false_eq_true,
    ite_false, alloc.string.String.from_utf8_lossy, h_invalid, ExtModel.growString,
    ite_eq_right (Nat.not_le.2 h_size), bind_fail]

/-- The model of `HashMap::insert` on header-name keys with pairwise distinct texts: the entries
afterwards are, up to order, the entries with another text followed by one entry for the key's
text holding the new value (the stored key if there was one, else the given key). -/
theorem hashMapInsertEntries_headerName_perm (k : http.header.name.HeaderName)
    (v : http.header.value.HeaderValue) :
    ∀ entries : List (http.header.name.HeaderName × http.header.value.HeaderValue),
      (entries.map (fun e => e.1.text.val)).Nodup →
      ∃ o es, ExtModel.hashMapInsertEntries http.header.name.HeaderName.Insts.CoreCmpEq k v
          entries = ok (o, es) ∧
        (o = none → es = entries ∧ ∀ e ∈ entries, e.1.text.val ≠ k.text.val) ∧
        (∀ old, o = some old → ∃ key : http.header.name.HeaderName, key.text.val = k.text.val ∧
          es.Perm (entries.filter (fun e => decide (e.1.text.val ≠ k.text.val)) ++ [(key, v)]))
  | [], _ => ⟨none, [], rfl, fun _ => ⟨rfl, by simp⟩, fun _ h => by cases h⟩
  | (key, old) :: rest, hnd => by
    have hnd' : (rest.map (fun e => e.1.text.val)).Nodup := (List.nodup_cons.1 hnd).2
    have hnotin : key.text.val ∉ rest.map (fun e => e.1.text.val) := (List.nodup_cons.1 hnd).1
    simp only [ExtModel.hashMapInsertEntries,
      http.header.name.HeaderName.Insts.CoreCmpPartialEqHeaderName.eq]
    by_cases hk : k.text.val = key.text.val
    · refine ⟨some old, (key, v) :: rest, ?_, ?_, ?_⟩
      · simp [hk]
      · intro h; exact absurd h (by simp)
      intro o _
      refine ⟨key, hk.symm, ?_⟩
      have hf : rest.filter (fun e => decide (e.1.text.val ≠ key.text.val)) = rest := by
        rw [List.filter_eq_self]
        intro e he
        have : e.1.text.val ≠ key.text.val := fun h' =>
          hnotin (List.mem_map.2 ⟨e, he, h'⟩)
        simp [this]
      simp only [List.filter_cons, hk, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ite_false, hf]
      exact (List.perm_append_singleton _ _).symm
    · obtain ⟨o, es, hes, hnone, hsome⟩ :=
        hashMapInsertEntries_headerName_perm k v rest hnd'
      refine ⟨o, (key, old) :: es, by simp [hk, hes], ?_, ?_⟩
      · intro ho
        obtain ⟨h1, h2⟩ := hnone ho
        refine ⟨by rw [h1], ?_⟩
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact fun h' => hk h'.symm
        · exact h2 e he
      · intro old' ho
        obtain ⟨key', hkey', hperm⟩ := hsome old' ho
        refine ⟨key', hkey', ?_⟩
        have hne : key.text.val ≠ k.text.val := fun h' => hk h'.symm
        simp only [List.filter_cons, ne_eq, hne, not_false_eq_true, decide_true, ite_true,
          List.cons_append]
        exact List.Perm.cons _ hperm

/-- **Spec theorem for `negotiate_version_headers`** (TR43, internal)

For a message that is not a `Response` with an `InitializeResult`: the default version
(`ProtocolVersion::default()`, `LATEST`, line 122) and the headers unchanged (lines 124–125,
133). For an initialization response with version `pv`: the version `pv` (line 127), and, if its
text is a valid header value (`HeaderValue::from_str`, every byte
`Defs.HttpHeader.isValidHeaderByte`), the headers with the `mcp-protocol-version` entry
(`Defs.HttpHeader.protocolVersionKey`) set to that text, replacing an existing one, with the
`hash_builder` and the allocator of `base` (`HashMap::insert` changes neither), else the headers
unchanged (lines 129–131; TRSR-B7) (`streamable_http_client.rs` lines 118–134). The entries are
given up to their order only (`List.Perm`; the `HashMap` order rule); the `hash_builder` is stated
only as equal to that of the argument `base`, never as a value (the `randomState` rule; human
decision TRD13).

Recorded behaviour TRSR-B7, cross-reference (found by reading untranslated code, unclassified; see
TRSR-A5 at TR01): a user-set custom `MCP-Protocol-Version` header passes `validate_custom_header`
and is sent unchanged on the initialization requests posted with the custom headers (startup, lines
1231–1240; fallback, 1620–1652; re-initialization after a 404, 1398–1405 and 1145); a later
initialization request from the handler gets the header of `request_version_headers` (lines
1704–1709, 79–90). After an initialization response the client passes its custom headers as `base`
here (lines 1158, 1291, 1679–1682); the entry is replaced only when the server's version text is a
valid header value (lines 129–131), otherwise the user's value is kept until a request whose
`_meta` carries a version with a valid header text replaces it (lines 79–90, 1698–1718). The
non-legacy startup uses `request_version_headers` instead (lines 1239–1248, 1290–1294).

Premises: the version text fits a slice (`Defs.Meta.VersionFits`, the bound of
the model of `ProtocolVersion::as_str`), and the documented invariant hypothesis `h_keys`: the
keys of `base` are pairwise distinct (the invariant of a Rust `HashMap`, which the model's entry
list does not carry; the model's `insert` replaces the first equal key only). Internal
(private; its caller, the client worker, is not translated). -/
@[step]
theorem negotiate_version_headers_spec
    (init_response : rmcp.model.JsonRpcMessage rmcp.model.ServerRequest rmcp.model.ServerResult
      rmcp.model.ServerNotification)
    (base : std.collections.hash.map.HashMap http.header.name.HeaderName
      http.header.value.HeaderValue std.hash.random.RandomState alloc.alloc.Global)
    (h_fits : ∀ pv, Defs.TransportClient.initializeVersion? init_response = some pv →
      Defs.Meta.VersionFits pv)
    (h_keys : (base.entries.map (fun e => e.1.text.val)).Nodup) :
    negotiate_version_headers init_response base ⦃ (result : rmcp.model.ProtocolVersion ×
        std.collections.hash.map.HashMap http.header.name.HeaderName
          http.header.value.HeaderValue std.hash.random.RandomState alloc.alloc.Global) =>
      match Defs.TransportClient.initializeVersion? init_response with
      | none => result.1 = rmcp.model.ProtocolVersion.LATEST ∧ result.2 = base
      | some pv =>
        result.1 = pv ∧
        if (Defs.Meta.versionBytes pv).all Defs.HttpHeader.isValidHeaderByte then
          result.2.hash_builder = base.hash_builder ∧ result.2.alloc = base.alloc ∧
          ∃ (key : http.header.name.HeaderName) (value : http.header.value.HeaderValue),
            key.text.val = Defs.HttpHeader.protocolVersionKey ∧
            value.inner.data.val = Defs.Meta.versionBytes pv ∧ value.sensitive = false ∧
            result.2.entries.Perm
              (base.entries.filter (fun e =>
                  decide (e.1.text.val ≠ Defs.HttpHeader.protocolVersionKey)) ++
                [(key, value)])
        else result.2 = base ⦄ := by
  unfold negotiate_version_headers
  simp only [model.ProtocolVersion.Insts.CoreDefaultDefault.default, bind_ok]
  cases init_response with
  | Request _ => simp [Defs.TransportClient.initializeVersion?, WP.spec_ok]
  | Notification _ => simp [Defs.TransportClient.initializeVersion?, WP.spec_ok]
  | Error _ => simp [Defs.TransportClient.initializeVersion?, WP.spec_ok]
  | Response r =>
    cases hres : r.result
    case InitializeResult ir =>
      have hfit := h_fits ir.protocol_version
        (by simp [Defs.TransportClient.initializeVersion?, hres])
      obtain ⟨s, hs, hsv⟩ := Proofs.Model.Meta.exists_as_str_eq_ok ir.protocol_version hfit
      simp only [rmcp.model.ProtocolVersion.Insts.CoreCloneClone.clone_eq _ hfit, hs, bind_ok,
        http.header.value.HeaderValue.from_str, Defs.TransportClient.initializeVersion?, hres]
      have hhv : (Defs.Meta.versionBytes ir.protocol_version).all
          Defs.HttpHeader.isValidHeaderByte = s.val.all ExtModel.isValidHeaderAscii := by
        rw [hsv]
        congr 1
      by_cases hall : s.val.all ExtModel.isValidHeaderAscii = true
      · have hname : ExtModel.isStaticCustomName (toStr "mcp-protocol-version").val = true := by
          rw [Proofs.External.Utf8.toStr_val]; decide +kernel
        simp only [hall, ite_true, bind_ok, http.header.name.HeaderName.from_static, hname,
          std.collections.hash.map.HashMap.insert]
        have hkey : (toStr "mcp-protocol-version").val =
            Defs.HttpHeader.protocolVersionKey := by
          rw [Proofs.External.Utf8.toStr_val]; rfl
        obtain ⟨o, es, hes, hnone, hsome⟩ := hashMapInsertEntries_headerName_perm
          { text := toStr "mcp-protocol-version" } { inner := { data := s }, sensitive := false }
          base.entries h_keys
        rw [hes, bind_ok]
        rw [hhv, hall]
        cases o with
        | none =>
          obtain ⟨-, h2⟩ := hnone rfl
          simp only [bind_ok]
          refine (WP.spec_ok _).2 ⟨rfl, ?_⟩
          simp only [ite_true]
          refine ⟨trivial, trivial, { text := toStr "mcp-protocol-version" },
            { inner := { data := s }, sensitive := false }, hkey, hsv, rfl, ?_⟩
          rw [← hkey, List.filter_eq_self.2]
          intro e he
          simp only [ne_eq, decide_eq_true_eq]
          exact h2 e he
        | some old =>
          obtain ⟨key, hk, hperm⟩ := hsome old rfl
          simp only [bind_ok]
          refine (WP.spec_ok _).2 ⟨rfl, ?_⟩
          simp only [ite_true]
          refine ⟨trivial, trivial, key, { inner := { data := s }, sensitive := false }, hk.trans hkey, hsv,
            rfl, ?_⟩
          rw [← hkey]
          exact hperm
      · simp only [hhv, hall, Bool.false_eq_true, ite_false, bind_ok, WP.spec_ok, true_and]
    all_goals simp [Defs.TransportClient.initializeVersion?, hres, WP.spec_ok]

/-- **Spec theorem for `Default for StreamableHttpResponseLimits`** (TR44, top-level)

16 MiB per SSE event (`DEFAULT_MAX_SSE_EVENT_SIZE = 16 * 1024 * 1024`, `client_side_sse.rs` line
18), 16 MiB per JSON response and 64 KiB per error-body prefix (`streamable_http_client.rs` lines
481–489, the method lines 482–488), as the doc comment says (lines 458–459). No premise. -/
@[step]
theorem StreamableHttpResponseLimits.Insts.CoreDefaultDefault.default_spec :
    StreamableHttpResponseLimits.Insts.CoreDefaultDefault.default
      ⦃ (result : StreamableHttpResponseLimits) =>
      result = { max_sse_event_size := 16777216#usize,
                 max_json_response_size := 16777216#usize,
                 max_error_response_size := 65536#usize } ⦄ := by
  unfold StreamableHttpResponseLimits.Insts.CoreDefaultDefault.default
  unfold rmcp.transport.common.client_side_sse.DEFAULT_MAX_SSE_EVENT_SIZE
  step*
  have e1 : i3 = 16777216#usize := UScalar.eq_of_val_eq (by scalar_tac)
  have e2 : i1 = 16777216#usize := UScalar.eq_of_val_eq (by scalar_tac)
  have e3 : i2 = 65536#usize := UScalar.eq_of_val_eq (by scalar_tac)
  rw [e1, e2, e3]

end rmcp.transport.streamable_http_client

/-! ### Witnesses of the premises of TR35, TR37, TR38 and TR43 -/

/-- TR35 (with any status): the `Retry-After` value `some "120"` meets `h_fits`. -/
example : ∃ retry_after : Option String, retry_after = some "120" ∧
    ∀ s, retry_after = some s → Defs.Skill.UsizeFits s := by
  refine ⟨_, rfl, ?_⟩
  intro s hs
  cases hs
  exact usizeFits_of_short _ (by decide +kernel)

/-- TR37: the error with the header `Bearer scope=read` and the required scope `some "read"` meets
`h_fits`. -/
example : ∃ self : rmcp.transport.streamable_http_client.InsufficientScopeError,
    self.required_scope = some "read" ∧
    ∀ s, self.required_scope = some s → Defs.Skill.UsizeFits s := by
  refine ⟨{ www_authenticate_header := "Bearer scope=read", required_scope := some "read" }, rfl,
    ?_⟩
  intro s hs
  cases hs
  exact usizeFits_of_short _ (by decide +kernel)

/-- TR38: the body of the byte `0xFF` meets `h_size` (it is not UTF-8 and its lossy text, one
U+FFFD, has 3 bytes). -/
example : ∃ body : Slice U8, body.val = [0xFF#u8] ∧
    (ExtModel.strOfBytes? body.val = none →
      (Defs.TransportClient.lossyText body.val).utf8ByteSize ≤ ExtModel.maxStringBytes) := by
  refine ⟨Slice.from _ (short_le_usizeMax _ (by decide)), Slice.from_val _ _, ?_⟩
  rw [Slice.from_val]
  intro _
  have h3 : (Defs.TransportClient.lossyText [0xFF#u8]).utf8ByteSize = 3 := by decide +kernel
  rw [h3]
  unfold ExtModel.maxStringBytes
  scalar_tac

/-- TR43: an initialization response (`Response` with an `InitializeResult`, request id `0`, no
capabilities) whose version is the borrowed text `2025-11-25`, and the empty map with the
`hash_builder` `ExtModel.randomState` (used, not evaluated), meet `h_fits` and `h_keys`; the
version is a valid header value, so the insert branch of TR43 is exercised. -/
example : ∃ (init_response : rmcp.model.JsonRpcMessage rmcp.model.ServerRequest
      rmcp.model.ServerResult rmcp.model.ServerNotification)
    (base : std.collections.hash.map.HashMap http.header.name.HeaderName
      http.header.value.HeaderValue std.hash.random.RandomState alloc.alloc.Global)
    (pv : rmcp.model.ProtocolVersion),
    Defs.TransportClient.initializeVersion? init_response = some pv ∧
    (Defs.Meta.versionBytes pv).all Defs.HttpHeader.isValidHeaderByte = true ∧
    (∀ pv, Defs.TransportClient.initializeVersion? init_response = some pv →
      Defs.Meta.VersionFits pv) ∧
    (base.entries.map (fun e => e.1.text.val)).Nodup := by
  let v : Str := Slice.from (Defs.utf8Bytes "2025-11-25") (short_le_usizeMax _ (by decide +kernel))
  let ir : rmcp.model.InitializeResult :=
    { protocol_version := .Borrowed v,
      capabilities := { experimental := none, extensions := none, logging := none,
                        completions := none, prompts := none, resources := none, tools := none },
      server_info := { «name» := "s", title := none, version := "1", description := none,
                       icons := none, website_url := none },
      instructions := none, «meta» := none }
  refine ⟨.Response { jsonrpc := (), id := .Number 0#i64, result := .InitializeResult ir },
    { hash_builder := ExtModel.randomState, alloc := .mk, entries := [] }, .Borrowed v, rfl,
    ?_, ?_, by simp⟩
  · simp only [Defs.Meta.versionBytes, v, Slice.from_val]
    decide +kernel
  · intro pv hpv
    simp only [Defs.TransportClient.initializeVersion?, ir, Option.some.injEq] at hpv
    subst hpv
    exact fun s hs => nomatch hs
