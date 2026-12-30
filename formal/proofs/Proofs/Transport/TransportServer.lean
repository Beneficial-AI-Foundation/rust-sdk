/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.TransportServer
public import Proofs.Defs.Text
public import Proofs.Defs.HttpHeader
public import Proofs.Defs.TowerHttp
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

@[expose] public section

/-!
# Spec theorems for the `transport/` targets of drafter A (TR01–TR14, TR19)

Drafted by AI (Claude Code `mcp-spec`, model `claude-opus-5-5`) on 2026-12-10, `transport/`
specification stage, round 1, drafter A. Spec owner: Hoang Le Truong. The statements were signed off
by the spec owner on 2026-12-10 (TRD16), with their theorem docstrings. The statements here are
byte-identical to the signed-off draft (checked mechanically, comments stripped and whitespace
normalised). The theorem docstrings are identical to the signed-off ones except the rewordings
forced by the token ban of `scripts/lean-guard.sh`, accepted by the spec owner (TRD21): in TR01 the
bare MCP method name, a banned token, became "initialization request" or "initialization response"
(five places). The prover of a statement was not its drafter.

Targets (human decision TRD1; IDs of the translation stage): TR01 `validate_custom_header`, TR02
`extract_scope_from_header` (`transport/common/http_header.rs`), TR03 `session_id`, TR04–TR07
`ServerSseMessage::{new, from_message, priming, retry}` (`transport/common/server_side_http.rs`),
TR08 `EventId::from_str`, TR09 `Default for SessionConfig`
(`transport/streamable_http_server/session/local.rs`), TR10 `SessionState::new`
(`session/store.rs`), TR11 `quality_is_acceptable`, TR12 `split_unquoted` with its patch-created
helpers TR12a `split_unquoted_ranges` and TR12b `unquoted_step`, TR13 `accepted_media_types` with
TR13a `push_accepted_essences`, TR13b `accepted_essence_range` and TR13c `parameter_is_acceptable`,
TR14 `validate_protocol_version_header` and TR19 `jsonrpc_http_status`
(`transport/streamable_http_server/tower.rs`).

Linkage: TR04–TR07, TR09, TR10 and TR19 are `ORIGINAL`; TR01 (hunk H1), TR02 (H2), TR03 (U1),
TR08 (E1), TR11 (Q1), TR12 (S1, with TR12a and TR12b, new functions), TR13 (S2, with TR13a–TR13c,
new functions) and TR14 (V1–V3) are `patch-23` (translation patch 23, signed off on 2026-12-10,
TRD10). Line numbers are upstream `7caec76` unless marked "patched" (the copy after translation
patches 01–23; `http_header.rs` blob `b06b313`, `server_side_http.rs` `c49797d`,
`session/local.rs` `6ea5906`, `tower.rs` `8c52b77`).

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), `overflow-checks=true`, `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`;
until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).

**Placement.** Top-level (`formal/specs/Specs/…`): TR03–TR07
(`Specs/Transport/Common/ServerSideHttp.lean`), TR08, TR09
(`Specs/Transport/StreamableHttpServer/Session/Local.lean`), TR10
(`Specs/Transport/StreamableHttpServer/Session/Store.lean`): `pub` items of `pub` modules that no
other target calls. Internal (`formal/proofs/Proofs/Internal/…`): TR01, TR02 (`pub(crate)`;
`Proofs/Internal/Transport/Common/HttpHeader.lean`) and TR11–TR14, TR19 (private;
`Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`, the existing file of T07, T08).

**Definitions** (in their final modules, lead decision under human decision TRD14, accepted (TRD17),
and in the `Defs` and `Proofs` roots since the sign-off): written from the Rust source and the
sources of the crates it calls, not copied from the trusted models. The statements name them
unqualified, under the `open` below: `Defs.TransportServer` (TR03, TR08, TR09; top-level,
`formal/specs/Defs/TransportServer.lean`), and, for internal statements only, `Defs.Text` (shared
text helpers, `formal/proofs/Proofs/Defs/Text.lean`), `Defs.HttpHeader` (TR01, TR02 and the header
facts shared with TR43, `formal/proofs/Proofs/Defs/HttpHeader.lean`) and `Defs.Tower` (TR11–TR14,
TR19, `formal/proofs/Proofs/Defs/TowerHttp.lean`). Reused signed-off definitions: the `White_Space`
predicate and `str::trim` are `Defs.AuthMetadata.isUnicodeWhitespace` and
`Defs.AuthMetadata.trimUnicodeWhitespace` (A07), `u8::to_ascii_lowercase` is
`Defs.MetadataResolver.asciiToLower` (N11), and a lowercase hexadecimal digit is
`Defs.Skill.isLowerHexDigit` (K06).

**The transport review rules** (`docs/TRUSTED_BASE.md`, "Review rules", "`transport/` values"):
`ExtModel.textBody` appears only as the value returned (TR14); no statement says what a body
holds. TR03 states only a fact true of every value of `ExtModel.uuidRandomBits` (the shape of a
version-4 UUID text) and never names the random value. No statement relates two session ids or two
bodies. No statement depends on the order of a `HashMap`. The UTF-8 premises are of the form
`ExtModel.IsUtf8 s.val` for a `&str` argument (rule (ii)(a)).

**Memory convention** (`trusted/Rmcp/FunsExternal.lean`, module docstring, lines 95–103).
Allocation is not modelled, except where a model checks the size of a final collection: the
`Vec<&str>` that `prim::slices` and `prim::essence_slices` collect (16 bytes per `&str`,
`ExtModel.collectVec`) and the `String` of `prim::unsupported_version_message`
(`ExtModel.growString`). The size premises (F) of TR12, TR13 and TR14 are exactly these bounds of
the models.

* TR14: the bound is shared with Rust. Upstream builds the same `String` with `format!` (`tower.rs`
  lines 457–459), which panics with "capacity overflow" beyond `isize::MAX` bytes.
* TR12 and the first clause of TR13's `AcceptFits`: premises induced by patch 23, unreachable in
  practice (human decision TRD12 of 2026-12-10, the precedent of patch 04 `hlen`; at least `2^59`
  pieces, or `2^59` kept essences). Upstream's `split_unquoted` and
  `accepted_media_types` (`tower.rs` lines 59–95 at `7caec76`) chain lazy `split` iterators and
  collect nothing, so upstream has no such panic; the panic belongs to the patched copy's
  collections `prim::slices` and `prim::essence_slices`. In the patched Rust the final collection
  is never reached past the bound: Rust's `Vec::push` grows by doubling (`RawVec::grow_amortized`,
  `alloc/src/raw_vec/mod.rs` lines 524–555, the doubled capacity at line 544, from a power-of-two
  capacity), so the push that brings the `Vec<(usize, usize)>` of `split_unquoted_ranges` (TR12a,
  16-byte pairs) to `2^58 + 1` elements requests `16 · 2^59 = 2^63` bytes, more than `isize::MAX`,
  and panics, and the `Vec<(usize, usize, usize)>` of TR13a (24-byte triples) likewise at
  `2^58 + 1` elements. For TR12 that is the `Vec` of ranges of the value; for TR13 it is the `Vec`
  of ranges of one value's entries (patched line 130) or of one entry's parameters (patched line
  143), or the `Vec` of triples (patched line 135), whichever reaches `2^58 + 1` elements first
  (`AcceptFits`). So whenever (F) fails, the patched Rust panics earlier, every time, at the first
  of these pushes; the models fail too (`ExtModel.collectVec`), so the `∃ e` conclusions of the
  `_fail` companions hold.

The intermediate vectors are not checked by the models, so the patched Rust can also panic while
(F) holds (from `2^58 + 1` pieces of TR12, below the bound `2^59` of (F)). Such panics depend on the
capacity history and fall under the convention's stated exception (not modelled: `ok` means
"returns, or panics for memory reasons"). The Aeneas `Vec::push` fails only at `usize::MAX`
elements, so the premises (N) of TR12a, TR13a and TR13b bound the element counts by `usize::MAX`
only.

**Recorded behaviours** (`TRSR-A1`, …; not claims of the statements beyond what each statement says)
are named in the docstrings. The spec owner classified them after sign-off (TRD20): TRSR-A1,
TRSR-A3, TRSR-A4 and TRSR-A9 are the bugs H77–H80 (with TRSR-B1, H81, of drafter B), the others
recorded behaviours, not bugs; see `formal/docs/FINDINGS.md`. The theorem docstrings that call a
cross-reference "unclassified" (TRSR-A5, TRSR-B7) were written before that classification and were
not changed for it (apart from the TRD21 rewordings stated above); TRD20 classified both as recorded
behaviours.

This file holds the statements of the signed-off draft of drafter A with their proofs; each
statement is restated as `Theorems.<module>.<function>` at its placement above, proved by the spec
theorem here.
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Text Defs.HttpHeader Defs.TransportServer Defs.Tower

/-! ## `transport/common/http_header.rs` (TR01, TR02; internal) -/

namespace rmcp.transport.common.http_header

/-- **Spec theorem for `rmcp::transport::common::http_header::validate_custom_header`** (TR01)

`Err(name)` exactly when the name is `accept`, `mcp-session-id` or `last-event-id` up to ASCII case
(`Defs.HttpHeader.isRejectedCustomHeader`), with the name's text as the error string;
otherwise `Ok(())` (upstream lines 31–45: the `any` over `RESERVED_HEADERS`, lines 20–25, with
`eq_ignore_ascii_case`, lines 32–35; the exception for `MCP-Protocol-Version`, lines 36–41; patched
lines 31–55, hunk H1: the same four names as a local array, the `to_string` in
`prim::header_name_string`, patched lines 91–93). The error string is the `String` whose UTF-8
bytes are the name's text (`HeaderName`'s `Display`). No premise: a rejected name equals an ASCII
name up to ASCII case, so its bytes are ASCII and the `String` exists (the model of `to_owned`
fails only off UTF-8).

Recorded behaviour TRSR-A5: only these three names are rejected; `MCP-Protocol-Version` is reserved
but allowed through (documented, line 29), and the SEP-2243 headers of the same file
(`Mcp-Method`, `Mcp-Name`, the prefix `Mcp-Param-`, lines 8–10) are not reserved, so a custom
header may carry them. Cross-reference (found by reading untranslated code, unclassified; see
TRSR-B7 at TR43): because `MCP-Protocol-Version` passes this check (`apply_custom_headers`,
`common/reqwest/streamable_http_client.rs` lines 62–71, calls this function), a user-set custom
`MCP-Protocol-Version` header is sent unchanged on the initialization requests the worker posts with
the custom headers (`streamable_http_client.rs`): a startup initialization request (lines
1231–1240), the first initialization request after another startup request (the fallback, lines
1620–1652) and the re-initialization after a session-expired 404 (lines 1398–1405, 1145); a later
initialization request from the handler is posted like any request, with the headers computed by
`request_version_headers` (lines 1704–1709, 79–90). After an initialization response the client
passes its custom headers as the `base` of `negotiate_version_headers` (TR43; lines 1158, 1291,
1679–1682), which replaces that entry only when the server's version text is a valid header value
(lines 129–131); otherwise the user's value is kept and sent until a request whose `_meta` carries
a version with a valid header text replaces it (lines 79–90, 1698–1718). On the non-legacy startup
the headers come from `request_version_headers` instead (lines 1239–1248, 1290–1294). Placement:
internal (`pub(crate)`). -/
@[step]
theorem validate_custom_header_spec («name» : http.header.name.HeaderName) :
    validate_custom_header «name» ⦃ (result : core.result.Result Unit String) =>
      result = if isRejectedCustomHeader «name».text.val then .Err (textOf «name».text.val)
        else .Ok () ⦄ := by
  have hany := Proofs.External.SliceIter.sliceIterAny_eq
    validate_custom_header.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2StrBool
    (fun x => decide («name».text.val.map ExtModel.asciiLowercase =
      x.val.map ExtModel.asciiLowercase)) «name» (fun x => by
      simp only [validate_custom_header.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2StrBool.call_mut,
        http.header.name.HeaderName.as_str, core.str.Str.eq_ignore_ascii_case, bind_ok])
  have hlow : Defs.MetadataResolver.asciiToLower = ExtModel.asciiLowercase := rfl
  have hown : ∀ r : String, «name».text.val.map ExtModel.asciiLowercase =
      (ExtModel.utf8 r).map ExtModel.asciiLowercase →
      transport.common.http_header.prim.header_name_string «name» = ok (textOf «name».text.val) := by
    intro r hr
    have hu : ExtModel.IsUtf8 «name».text.val :=
      Proofs.External.MetadataResolver.isUtf8_of_isUtf8_map_asciiLowercase
        (hr ▸ Proofs.External.MetadataResolver.isUtf8_map_asciiLowercase ⟨r, rfl⟩)
    obtain ⟨t, ht⟩ := hu
    simp only [transport.common.http_header.prim.header_name_string, Str.Insts.AllocBorrowToOwnedString.to_owned, ht,
      Proofs.External.Utf8.strOfBytes?_utf8]
    show _ = ok ((ExtModel.strOfBytes? (ExtModel.utf8 t)).getD "")
    rw [Proofs.External.Utf8.strOfBytes?_utf8]; rfl
  unfold validate_custom_header
  simp only [lift, Array.to_slice, Array.make, core.slice.Slice.iter, bind_ok,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any, Slice.from_val,
    Array.from_val, List.drop_zero, hany, http.header.name.HeaderName.as_str,
    core.str.Str.eq_ignore_ascii_case, validate_custom_header.HEADER_ACCEPT, HEADER_SESSION_ID,
    HEADER_MCP_PROTOCOL_VERSION, HEADER_LAST_EVENT_ID, Proofs.External.Utf8.toStr_val,
    isRejectedCustomHeader, eqIgnoreAsciiCase, reservedHeaderNames, protocolVersionHeaderName,
    hlow, Proofs.External.Utf8.utf8Bytes_eq_utf8, List.any_cons, List.any_nil, Bool.or_false,
    uncurry_apply_pair]
  by_cases hc : «name».text.val.map ExtModel.asciiLowercase =
      (ExtModel.utf8 "MCP-Protocol-Version").map ExtModel.asciiLowercase
  · simp [hc, WP.spec_ok]
  by_cases ha : «name».text.val.map ExtModel.asciiLowercase =
      (ExtModel.utf8 "accept").map ExtModel.asciiLowercase
  · simp only [hc, decide_false, Bool.false_or]
    simp [ha, hown _ ha, WP.spec_ok]
  by_cases hs : «name».text.val.map ExtModel.asciiLowercase =
      (ExtModel.utf8 "Mcp-Session-Id").map ExtModel.asciiLowercase
  · simp only [hc, ha, decide_false, Bool.false_or]
    simp [hs, hown _ hs, WP.spec_ok]
  by_cases hl : «name».text.val.map ExtModel.asciiLowercase =
      (ExtModel.utf8 "Last-Event-Id").map ExtModel.asciiLowercase
  · simp only [hc, ha, hs, decide_false, Bool.false_or]
    simp [hl, hown _ hl, WP.spec_ok]
  · simp [hc, ha, hs, hl, WP.spec_ok]

section
open ExtModel Proofs.External.Auth

/-- A nonempty needle does not occur in the empty list. -/
theorem findBytes_nil_of_ne_nil {n : List U8} (hn : n ≠ []) : findBytes n [] = none := by
  cases n with
  | nil => exact absurd rfl hn
  | cons x n => rfl

/-- `ExtModel.findBytes` at the front, then in the tail. -/
theorem findBytes_cons (n : List U8) (x : U8) (l : List U8) :
    findBytes n (x :: l) = if n.isPrefixOf (x :: l) then some 0 else (findBytes n l).map (· + 1) := by
  unfold findBytes
  rw [List.length_cons, List.range_succ_eq_map, List.find?_cons, List.find?_map]
  have hfun : ((fun i => n.isPrefixOf (List.drop i (x :: l))) ∘ Nat.succ) =
      fun i => n.isPrefixOf (List.drop i l) := by
    funext i; simp
  rw [hfun]
  simp only [List.drop_zero]
  cases n.isPrefixOf (x :: l) <;> simp

/-- A needle starting with a lead byte does not occur at continuation bytes. -/
theorem findBytes_append_of_cont (n : List U8) (y : U8) (hy : y.val < 128 ∨ 192 ≤ y.val)
    (hn : n.head? = some y) :
    ∀ (t R : List U8), (∀ b ∈ t, 128 ≤ b.val ∧ b.val < 192) →
      findBytes n (t ++ R) = (findBytes n R).map (· + t.length)
  | [], R, _ => by simp
  | b :: t, R, ht => by
    rw [List.cons_append, findBytes_cons, findBytes_append_of_cont n y hy hn t R
      (fun b hb => ht b (List.mem_cons_of_mem _ hb))]
    have hb := ht b List.mem_cons_self
    have hpre : n.isPrefixOf (b :: (t ++ R)) = false := by
      cases n with
      | nil => simp at hn
      | cons z n =>
        simp only [List.head?_cons, Option.some.injEq] at hn
        subst hn
        have : z ≠ b := by
          intro h; subst h; omega
        simp [List.isPrefixOf, this]
    rw [hpre]
    simp only [Bool.false_eq_true, ite_false, Option.map_map, List.length_cons]
    congr 1

/-- UTF-8 encoding preserves and reflects prefixes of char lists. -/
theorem charUtf8_prefix_iff : ∀ (w ds : List Char),
    w.flatMap charUtf8 <+: ds.flatMap charUtf8 ↔ w <+: ds
  | [], ds => by simp
  | a :: w, [] => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.prefix_nil, List.append_eq_nil_iff,
      charUtf8_ne_nil, false_and, false_iff]
    simp
  | a :: w, c :: ds => by
    simp only [List.flatMap_cons, List.cons_prefix_cons]
    constructor
    · intro h
      have hac : a = c := eq_of_charUtf8_prefix ((List.prefix_append _ _).trans h)
      subst hac
      exact ⟨rfl, (charUtf8_prefix_iff w ds).1 ((List.prefix_append_right_inj _).1 h)⟩
    · rintro ⟨rfl, h⟩
      exact (List.prefix_append_right_inj _).2 ((charUtf8_prefix_iff w ds).2 h)
/-- `List.find?` over `List.range (n + 1)`: at `0`, then shifted. -/
theorem range_find?_succ (n : Nat) (p : Nat → Bool) :
    (List.range (n + 1)).find? p =
      if p 0 then some 0 else ((List.range n).find? (fun i => p (i + 1))).map (· + 1) := by
  rw [List.range_succ_eq_map, List.find?_cons, List.find?_map]
  cases p 0 <;> rfl

/-- The byte search for the encoding of a char list in the encoding of another finds the
encoding of the first char-level occurrence. -/
theorem findBytes_flatMap_charUtf8_eq (w : List Char) (y : U8) (hy : y.val < 128 ∨ 192 ≤ y.val)
    (hw : (w.flatMap charUtf8).head? = some y) :
    ∀ ds : List Char, findBytes (w.flatMap charUtf8) (ds.flatMap charUtf8) =
      ((List.range (ds.length + 1)).find? (fun i => w.isPrefixOf (ds.drop i))).map
        (fun i => ((ds.take i).flatMap charUtf8).length)
  | [] => by
    have hne : w.flatMap charUtf8 ≠ [] := by intro h; rw [h] at hw; simp at hw
    have hw' : w ≠ [] := by intro h; rw [h] at hne; exact hne rfl
    rw [List.flatMap_nil, findBytes_nil_of_ne_nil hne]
    cases w with
    | nil => exact absurd rfl hw'
    | cons a w => rfl
  | c :: ds => by
    have ih := findBytes_flatMap_charUtf8_eq w y hy hw ds
    obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil (charUtf8_ne_nil c)
    have ht : ∀ b ∈ t, 128 ≤ b.val ∧ b.val < 192 := by
      intro b hb
      exact le_and_lt_of_mem_tail_charUtf8 c b (by rw [hxt]; exact hb)
    have hpre : (w.flatMap charUtf8).isPrefixOf ((c :: ds).flatMap charUtf8) =
        w.isPrefixOf (c :: ds) := by
      rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
      exact charUtf8_prefix_iff w (c :: ds)
    rw [List.length_cons, range_find?_succ]
    have hB : (c :: ds).flatMap charUtf8 = x :: (t ++ ds.flatMap charUtf8) := by
      rw [List.flatMap_cons, hxt, List.cons_append]
    rw [hB, findBytes_cons, ← hB, hpre, findBytes_append_of_cont _ y hy hw t _ ht, ih]
    simp only [List.drop_zero, List.drop_succ_cons, Option.map_map]
    split
    · simp
    · rcases List.find? (fun i => w.isPrefixOf (List.drop i ds)) (List.range (ds.length + 1))
        with _ | i
      · rfl
      · simp only [Option.map_some, Function.comp_apply, List.take_succ_cons, List.flatMap_cons,
          List.length_append, hxt, List.length_cons, Option.some.injEq]
        omega
/-- The start of a sequence of char encodings is a char boundary. -/
theorem isCharBoundary_append_flatMap_zero (A : List U8) (cs : List Char) :
    ExtModel.isCharBoundary (A ++ cs.flatMap charUtf8) A.length = true := by
  unfold ExtModel.isCharBoundary
  by_cases hA : A.length = 0
  · simp [hA]
  simp only [hA, ite_false, List.length_append]
  rcases cs with _ | ⟨c, cs⟩
  · simp
  · have hne := charUtf8_ne_nil c
    have hpos : 0 < (charUtf8 c).length := List.length_pos_of_ne_nil hne
    simp only [List.flatMap_cons, List.length_append]
    rw [ite_eq_right (by omega)]
    obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil hne
    have hx := lt_or_le_of_mem_head?_charUtf8 c x (by rw [hxt]; rfl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hxt]
    simpa using hx

/-- The search for the byte of an ASCII char in an encoding finds the encoding of its first
occurrence. -/
theorem findIdx?_flatMap_charUtf8 {d : Char} {b : U8} (hd : charUtf8 d = [b]) (hb : b.val < 128)
    (p : U8 → Bool) (hp : ∀ x, p x = true ↔ x = b) :
    ∀ v : List Char, (v.flatMap charUtf8).findIdx? p =
      (v.findIdx? (· == d)).map (fun i => ((v.take i).flatMap charUtf8).length)
  | [] => rfl
  | c :: v => by
    rw [List.flatMap_cons, List.findIdx?_append, List.findIdx?_cons]
    by_cases hc : c = d
    · subst hc
      have : p b = true := (hp b).2 rfl
      simp [hd, this]
    · have hnone : (charUtf8 c).findIdx? p = none := by
        rw [List.findIdx?_eq_none_iff]
        intro x hx
        cases hpx : p x
        · rfl
        · exact absurd ((hp x).1 hpx ▸ hx)
            (Proofs.External.Auth.notMem_charUtf8_of_ne hd hb hc)
      rw [hnone, findIdx?_flatMap_charUtf8 hd hb p hp v]
      have : (c == d) = false := beq_eq_false_iff_ne.2 hc
      simp only [this, Option.none_or, Option.map_map, Bool.false_eq_true, ite_false]
      rcases List.findIdx? (· == d) v with _ | i
      · rfl
      · simp only [Option.map_some, Function.comp_apply, List.take_succ_cons, List.flatMap_cons,
          List.length_append, Option.some.injEq]
        omega

/-- `ExtModel.findEncoded` at the front, then in the tail. -/
theorem findEncoded_cons (encs : List (List U8)) (x : U8) (l : List U8) :
    findEncoded encs (x :: l) =
      if encs.any (fun w => w.isPrefixOf (x :: l)) then some 0
      else (findEncoded encs l).map (· + 1) := by
  unfold findEncoded
  rw [List.length_cons, range_find?_succ]
  simp only [List.drop_zero, List.drop_succ_cons]

/-- Encodings starting with lead bytes do not occur at continuation bytes. -/
theorem findEncoded_append_of_cont (encs : List (List U8))
    (henc : ∀ w ∈ encs, ∃ y r, w = y :: r ∧ (y.val < 128 ∨ 192 ≤ y.val)) :
    ∀ (t R : List U8), (∀ b ∈ t, 128 ≤ b.val ∧ b.val < 192) →
      findEncoded encs (t ++ R) = (findEncoded encs R).map (· + t.length)
  | [], R, _ => by simp
  | b :: t, R, ht => by
    rw [List.cons_append, findEncoded_cons, findEncoded_append_of_cont encs henc t R
      (fun b hb => ht b (List.mem_cons_of_mem _ hb))]
    have hb := ht b List.mem_cons_self
    have hany : encs.any (fun w => w.isPrefixOf (b :: (t ++ R))) = false := by
      rw [List.any_eq_false]
      intro w hw
      obtain ⟨y, r, rfl, hy⟩ := henc w hw
      have : y ≠ b := by intro h; subst h; omega
      simp [List.isPrefixOf, this]
    rw [hany]
    simp only [Bool.false_eq_true, ite_false, Option.map_map, List.length_cons]
    congr 1

/-- The search for the encodings of a set of chars finds the encoding of the first char in the
set. -/
theorem findEncoded_flatMap_charUtf8 (E : List Char) :
    ∀ v : List Char, findEncoded (E.map charUtf8) (v.flatMap charUtf8) =
      (v.findIdx? (fun c => decide (c ∈ E))).map (fun i => ((v.take i).flatMap charUtf8).length)
  | [] => rfl
  | c :: v => by
    have henc : ∀ w ∈ E.map charUtf8, ∃ y r, w = y :: r ∧ (y.val < 128 ∨ 192 ≤ y.val) := by
      intro w hw
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 hw
      obtain ⟨y, r, hyr⟩ := List.exists_cons_of_ne_nil (charUtf8_ne_nil e)
      exact ⟨y, r, hyr, lt_or_le_of_mem_head?_charUtf8 e y (by rw [hyr]; rfl)⟩
    obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil (charUtf8_ne_nil c)
    have ht : ∀ b ∈ t, 128 ≤ b.val ∧ b.val < 192 := by
      intro b hb
      exact le_and_lt_of_mem_tail_charUtf8 c b (by rw [hxt]; exact hb)
    have hany : (E.map charUtf8).any (fun w => w.isPrefixOf (charUtf8 c ++ v.flatMap charUtf8)) =
        decide (c ∈ E) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨w, hw, hpw⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
        rw [List.isPrefixOf_iff_prefix] at hpw
        rw [← eq_of_charUtf8_prefix hpw]; exact he
      · intro hc
        exact ⟨charUtf8 c, List.mem_map_of_mem hc,
          List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)⟩
    have hB : (c :: v).flatMap charUtf8 = x :: (t ++ v.flatMap charUtf8) := by
      rw [List.flatMap_cons, hxt, List.cons_append]
    rw [hB, findEncoded_cons, ← List.cons_append, ← hxt, hany,
      findEncoded_append_of_cont _ henc t _ ht, findEncoded_flatMap_charUtf8 E v,
      List.findIdx?_cons]
    by_cases hc : c ∈ E
    · simp [hc]
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false, Option.map_map]
      rcases List.findIdx? (fun c => decide (c ∈ E)) v with _ | i
      · rfl
      · simp only [Option.map_some, Function.comp_apply, List.take_succ_cons, List.flatMap_cons,
          List.length_append, hxt, List.length_cons, Option.some.injEq]
        omega
/-- The UTF-8 bytes of a string are the encodings of its chars. -/
theorem utf8_eq_flatMap (t : String) : utf8 t = t.toList.flatMap charUtf8 := by
  conv_lhs => rw [← String.ofList_toList (s := t)]
  exact utf8_ofList_eq_flatMap _

/-- Lowercasing keeps the encoded length. -/
theorem length_flatMap_map_toLower (l : List Char) :
    ((l.map Char.toLower).flatMap charUtf8).length = (l.flatMap charUtf8).length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, ih,
      Proofs.External.Auth.charUtf8_toLower, List.length_map]

/-- The end of the encoding of a prefix of chars is a char boundary. -/
theorem isCharBoundary_flatMap_take (cs : List Char) (j : Nat) :
    ExtModel.isCharBoundary (cs.flatMap charUtf8) ((cs.take j).flatMap charUtf8).length = true := by
  have h := isCharBoundary_append_flatMap_zero ((cs.take j).flatMap charUtf8) (cs.drop j)
  rwa [← List.flatMap_append, List.take_append_drop] at h

/-- Dropping the encoding of a prefix of chars. -/
theorem drop_flatMap_take (cs : List Char) (j : Nat) :
    (cs.flatMap charUtf8).drop ((cs.take j).flatMap charUtf8).length = (cs.drop j).flatMap charUtf8 := by
  have h : cs.flatMap charUtf8 = (cs.take j).flatMap charUtf8 ++ (cs.drop j).flatMap charUtf8 := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [h]
  exact List.drop_left

/-- Taking the encoding of a prefix of chars. -/
theorem take_flatMap_take (cs : List Char) (j : Nat) :
    (cs.flatMap charUtf8).take ((cs.take j).flatMap charUtf8).length = (cs.take j).flatMap charUtf8 := by
  have h : cs.flatMap charUtf8 = (cs.take j).flatMap charUtf8 ++ (cs.drop j).flatMap charUtf8 := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [h]
  exact List.take_left
end

/-- The bytes of the literal `"scope="` encode `scopeKey`. -/
theorem scopeKey_flatMap : ExtModel.utf8 "scope=" = scopeKey.flatMap Proofs.External.Auth.charUtf8 := by
  decide +kernel


/-- **Spec theorem for `rmcp::transport::common::http_header::extract_scope_from_header`** (TR02)

For a UTF-8 header (every Rust `&str`), the result is `Defs.HttpHeader.extractScope` of its
text (upstream lines 50–73; patched 60–82, hunk H2, the `str` pattern calls in `prim`, patched lines
95–109): after the first `scope=` in any ASCII case, a quoted value up to the next `"` (no escape
handling; `none` without a closing quote), else an unquoted value up to the first `,`, `;` or
white space (`none` if empty); `none` without `scope=`. Premise (U): `ExtModel.IsUtf8 header.val`
(rule (ii)(a), a `&str` argument; needed: `to_ascii_lowercase` and `to_owned` fail `undef` off
UTF-8, `extract_scope_from_header_fail`).

Recorded behaviour TRSR-A3: the key is found as a plain substring of the lowercased header, the
first occurrence anywhere, so `xscope=a` or `foo_scope=a` before the real parameter yields `a`
(`Bearer xscope=evil, scope=read` gives `evil`), and `realm="see scope=a"` before it yields `a"`,
the realm's closing quote being part of the unquoted value, which runs to the comma (`Bearer
realm="no scope=x", scope="read"` gives `x"`); a first `scope=` with an empty unquoted value gives
`none` even if a later one has a value.
Recorded behaviour TRSR-A4: a quoted value is returned without unescaping (`scope="a\"b"` gives
`a\`), `scope=""` gives `some ""` while an empty unquoted value gives `none`; the value keeps its
case while the key is matched case-insensitively. Placement: internal (`pub(crate)`). -/
@[step]
theorem extract_scope_from_header_spec (header : Str) (h_utf8 : ExtModel.IsUtf8 header.val) :
    extract_scope_from_header header ⦃ (result : Option String) =>
      result = extractScope (textOf header.val) ⦄ := by
  obtain ⟨t, ht⟩ := h_utf8
  have htext : textOf header.val = t := by
    rw [ht]; show (ExtModel.strOfBytes? (ExtModel.utf8 t)).getD "" = t
    rw [Proofs.External.Utf8.strOfBytes?_utf8]; rfl
  rw [htext]
  have hmax := header.property
  generalize hcs : t.toList = cs
  have hB : header.val = cs.flatMap Proofs.External.Auth.charUtf8 := by
    rw [ht, utf8_eq_flatMap, hcs]
  have hlow : alloc.str.Str.to_ascii_lowercase header = ok (t.map Char.toLower) := by
    simp only [alloc.str.Str.to_ascii_lowercase, ht, ← Proofs.External.Auth.utf8_map_toLower,
      Proofs.External.Utf8.strOfBytes?_utf8]
  have hlowB : ExtModel.utf8 (t.map Char.toLower) =
      (cs.map Char.toLower).flatMap Proofs.External.Auth.charUtf8 := by
    rw [utf8_eq_flatMap, String.toList_map, hcs]
  have hlen : (ExtModel.utf8 (t.map Char.toLower)).length ≤ Usize.max := by
    rw [hlowB, length_flatMap_map_toLower, ← hB]; exact hmax
  obtain ⟨S, hS, hSv⟩ : ∃ S : Str, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
      (t.map Char.toLower) = ok S ∧ S.val = (cs.map Char.toLower).flatMap Proofs.External.Auth.charUtf8 :=
    ⟨Slice.from _ hlen, by simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
      alloc.string.String.as_bytes, hlen, _root_.dite_true]; rfl, by rw [Slice.from_val, hlowB]⟩
  have hfind : transport.common.http_header.prim.find S (toStr "scope=") =
      ok ((scopeKeyIndex cs).map (fun i => ExtModel.usize
        (((cs.map Char.toLower).take i).flatMap Proofs.External.Auth.charUtf8).length)) := by
    simp only [transport.common.http_header.prim.find, Proofs.External.Utf8.toStr_val, hSv,
      scopeKey_flatMap]
    rw [findBytes_flatMap_charUtf8_eq scopeKey (115#u8) (by decide) (by decide +kernel)]
    simp only [scopeKeyIndex, List.length_map, Option.map_map, List.map_drop]
    rfl
  unfold extract_scope_from_header extractScope
  simp only [hlow, hS, hfind, bind_ok]
  rw [hcs]
  rcases hk : scopeKeyIndex cs with _ | i
  · exact (WP.spec_ok _).2 rfl
  have hpre : scopeKey.isPrefixOf ((cs.drop i).map Char.toLower) = true := by
    have := List.find?_some hk
    simpa only [List.map_drop] using this
  have hsk : scopeKey.length = 6 := by decide
  have htake6 : ((cs.drop i).map Char.toLower).take 6 = scopeKey := by
    obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 hpre
    rw [← hr, ← hsk, List.take_left]
  have hP : (((cs.map Char.toLower).take i).flatMap Proofs.External.Auth.charUtf8).length =
      ((cs.take i).flatMap Proofs.External.Auth.charUtf8).length := by
    rw [← List.map_take, length_flatMap_map_toLower]
  have hJ : ((cs.take (i + 6)).flatMap Proofs.External.Auth.charUtf8).length =
      ((cs.take i).flatMap Proofs.External.Auth.charUtf8).length + 6 := by
    rw [List.take_add, List.flatMap_append, List.length_append, ← length_flatMap_map_toLower
      ((cs.drop i).take 6), List.map_take, htake6, ← scopeKey_flatMap,
      show (ExtModel.utf8 "scope=").length = 6 by decide +kernel]
  have hJle : ((cs.take (i + 6)).flatMap Proofs.External.Auth.charUtf8).length ≤ Usize.max := by
    have := congrArg List.length (take_flatMap_take cs (i + 6))
    rw [List.length_take] at this
    rw [← hB] at this
    omega
  have e6 : (ExtModel.utf8 "scope=").length = 6 := by decide +kernel
  have hlen6 : ∀ h, Slice.len (toStr "scope=" h) = 6#usize := by
    intro h
    apply UScalar.eq_of_val_eq
    have := Slice.len_val (toStr "scope=" h)
    rw [this]
    have h2 : (toStr "scope=" h).length = (toStr "scope=" h).val.length := rfl
    rw [h2, Proofs.External.Utf8.toStr_val, e6]; rfl
  obtain ⟨start, hstart, hstartv⟩ : ∃ start : Usize,
      ExtModel.usize ((cs.take i).flatMap Proofs.External.Auth.charUtf8).length + 6#usize =
        ok start ∧
      start.val = ((cs.take (i + 6)).flatMap Proofs.External.Auth.charUtf8).length := by
    have h6 : (6#usize : Usize).val = 6 := rfl
    have hu := Proofs.External.Skill.usize_val (n := ((cs.take i).flatMap
      Proofs.External.Auth.charUtf8).length) (by omega)
    have := Usize.add_spec (x := ExtModel.usize ((cs.take i).flatMap
      Proofs.External.Auth.charUtf8).length)
      (y := 6#usize) (by rw [hu, h6]; omega)
    obtain ⟨z, hz, hzv⟩ := Proofs.External.WP.exists_ok_of_spec this
    exact ⟨z, hz, by rw [hzv, hu, h6, hJ]⟩
  obtain ⟨V, hV, hVv⟩ : ∃ V : Str, Str.Insts.CoreOpsIndexIndex.index
      core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr header { start := start } =
        ok V ∧ V.val = (cs.drop (i + 6)).flatMap Proofs.External.Auth.charUtf8 := by
    have hcb : ExtModel.isCharBoundary header.val start.val = true := by
      rw [hstartv, hB]; exact isCharBoundary_flatMap_take cs (i + 6)
    refine ⟨Slice.from (header.val.drop start.val) (ExtModel.length_drop_le_max header _), ?_, ?_⟩
    · simp only [Str.Insts.CoreOpsIndexIndex.index,
        core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index, hcb, ite_true]
    · rw [Slice.from_val, hstartv, hB, drop_flatMap_take]
  simp only [Option.map_some, core.str.Str.len, hlen6, hP, hstart, hV, bind_ok, hsk]
  generalize cs.drop (i + 6) = v at hVv ⊢
  have hVmax := V.property
  have hown : ∀ (W : Str) (l : List Char), W.val = l.flatMap Proofs.External.Auth.charUtf8 →
      Str.Insts.AllocBorrowToOwnedString.to_owned W = ok (String.ofList l) := by
    intro W l hW
    simp only [Str.Insts.AllocBorrowToOwnedString.to_owned, hW,
      ← Proofs.External.Auth.utf8_ofList_eq_flatMap, Proofs.External.Utf8.strOfBytes?_utf8]
  have hidx : ∀ (W : Str) (l : List Char) (j : Nat), W.val = l.flatMap Proofs.External.Auth.charUtf8 →
      ∃ W' : Str, Str.Insts.CoreOpsIndexIndex.index
        core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr W
          { «end» := ExtModel.usize ((l.take j).flatMap Proofs.External.Auth.charUtf8).length } =
        ok W' ∧ W'.val = (l.take j).flatMap Proofs.External.Auth.charUtf8 := by
    intro W l j hW
    have hle : ((l.take j).flatMap Proofs.External.Auth.charUtf8).length ≤ Usize.max := by
      have := congrArg List.length (take_flatMap_take l j)
      rw [List.length_take, ← hW] at this
      have := W.property
      omega
    have hu := Proofs.External.Skill.usize_val hle
    have hcb : ExtModel.isCharBoundary W.val
        (ExtModel.usize ((l.take j).flatMap Proofs.External.Auth.charUtf8).length).val = true := by
      rw [hu, hW]; exact isCharBoundary_flatMap_take l j
    refine ⟨Slice.from (W.val.take (ExtModel.usize
      ((l.take j).flatMap Proofs.External.Auth.charUtf8).length).val)
      (ExtModel.length_take_le_max W _), ?_, ?_⟩
    · simp only [Str.Insts.CoreOpsIndexIndex.index,
        core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.index, hcb, ite_true]
    · rw [Slice.from_val, hu, hW, take_flatMap_take]
  have hq34 : Proofs.External.Auth.charUtf8 '"' = [34#u8] := by decide +kernel
  rcases v with _ | ⟨c, rest⟩
  · have hlen0 : Slice.len V = 0#usize := by
      apply UScalar.eq_of_val_eq
      have := Slice.len_val V
      rw [this]
      have h2 : V.length = V.val.length := rfl
      rw [h2, hVv]; rfl
    simp only [transport.common.http_header.prim.strip_quote, hVv, List.flatMap_nil, bind_ok,
      transport.common.http_header.prim.find_scope_end, lift, hlen0]
    simp [ExtModel.findEncoded, core.option.Option.unwrap_or, WP.spec_ok]
  by_cases hq : c = '"'
  · subst hq
    have hVv' : V.val = 34#u8 :: rest.flatMap Proofs.External.Auth.charUtf8 := by
      rw [hVv, List.flatMap_cons, hq34, List.singleton_append]
    obtain ⟨W, hW, hWv⟩ : ∃ W : Str, transport.common.http_header.prim.strip_quote V = ok (some W) ∧
        W.val = rest.flatMap Proofs.External.Auth.charUtf8 :=
      ⟨Slice.from (V.val.drop 1) (ExtModel.length_drop_le_max V _), by
        simp only [transport.common.http_header.prim.strip_quote, hVv']; rfl, by
        rw [Slice.from_val, hVv', List.drop_one, List.tail_cons]⟩
    have hfq : transport.common.http_header.prim.find_quote W =
        ok ((rest.findIdx? (· == '"')).map (fun j => ExtModel.usize
          ((rest.take j).flatMap Proofs.External.Auth.charUtf8).length)) := by
      simp only [transport.common.http_header.prim.find_quote, hWv]
      rw [findIdx?_flatMap_charUtf8 hq34 (by decide) _ (fun x => by
        simp only [decide_eq_true_eq]
        exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩)]
      simp only [Option.map_map]; rfl
    simp only [hW, hfq, bind_ok]
    rcases hj : rest.findIdx? (· == '"') with _ | j
    · simp [WP.spec_ok]
    · obtain ⟨W', hW', hW'v⟩ := hidx W rest j hWv
      simp only [Option.map_some, hW', bind_ok, hown W' _ hW'v]
      exact (WP.spec_ok _).2 rfl
  · have hhead : ∀ x ∈ Proofs.External.Auth.charUtf8 c, x ≠ 34#u8 := by
      intro x hx h
      exact Proofs.External.Auth.notMem_charUtf8_of_ne hq34 (by decide) hq (h ▸ hx)
    obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil (Proofs.External.Auth.charUtf8_ne_nil c)
    have hx34 : ¬ x.val = 34 := by
      intro h
      exact hhead x (by rw [hxs]; exact List.mem_cons_self) (UScalar.eq_of_val_eq h)
    have hVv' : V.val = x :: (xs ++ rest.flatMap Proofs.External.Auth.charUtf8) := by
      rw [hVv, List.flatMap_cons, hxs, List.cons_append]
    have hsq : transport.common.http_header.prim.strip_quote V = ok none := by
      simp only [transport.common.http_header.prim.strip_quote, hVv', hx34, ite_false]
    have hencs : ([[44#u8], [59#u8]] ++ ExtModel.whitespaceUtf8) =
        ([',', ';'] ++ ExtModel.whitespaceCodePoints.map Char.ofNat).map
          Proofs.External.Auth.charUtf8 := by
      rw [Proofs.External.Auth.whitespaceUtf8_eq_map_charUtf8, List.map_append, List.map_map]
      congr 1
      decide +kernel
    have hmemE : (fun c => decide (c ∈ [',', ';'] ++ ExtModel.whitespaceCodePoints.map Char.ofNat)) =
        isScopeEnd := by
      funext d
      rw [Bool.eq_iff_iff, decide_eq_true_iff, isScopeEnd]
      simp only [Bool.or_eq_true, beq_iff_eq, Proofs.External.Auth.isUnicodeWhitespace_iff,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, or_assoc]
      apply or_congr_right; apply or_congr_right
      constructor
      · rintro ⟨n, hn, rfl⟩
        rw [Proofs.External.Auth.toNat_ofNat_of_mem_whitespaceCodePoints n hn]; exact hn
      · intro h
        exact ⟨d.toNat, h, Char.ofNat_toNat d⟩
    have hfse : transport.common.http_header.prim.find_scope_end V =
        ok (((c :: rest).findIdx? isScopeEnd).map (fun j => ExtModel.usize
          (((c :: rest).take j).flatMap Proofs.External.Auth.charUtf8).length)) := by
      simp only [transport.common.http_header.prim.find_scope_end, hencs, hVv,
        findEncoded_flatMap_charUtf8, hmemE, Option.map_map]
      rfl
    generalize hv : c :: rest = v at hVv hfse ⊢
    have hvne : v ≠ [] := by rw [← hv]; exact List.cons_ne_nil _ _
    have hlenV : Slice.len V = ExtModel.usize ((v.take v.length).flatMap
        Proofs.External.Auth.charUtf8).length := by
      apply UScalar.eq_of_val_eq
      have := Slice.len_val V
      rw [this, List.take_length, ← hVv, Proofs.External.Skill.usize_val V.property]
    obtain ⟨e, he, hev⟩ : ∃ e, (v.findIdx? isScopeEnd).getD v.length = e ∧ e ≤ v.length := by
      refine ⟨_, rfl, ?_⟩
      rcases hf : v.findIdx? isScopeEnd with _ | j
      · exact le_refl _
      · exact Nat.le_of_lt (List.findIdx?_eq_some_iff_findIdx_eq.1 hf).1
    have hend : lift (core.option.Option.unwrap_or ((v.findIdx? isScopeEnd).map (fun j =>
        ExtModel.usize ((v.take j).flatMap Proofs.External.Auth.charUtf8).length)) (Slice.len V)) =
        ok (ExtModel.usize ((v.take e).flatMap Proofs.External.Auth.charUtf8).length) := by
      rw [← he, hlenV]
      rcases v.findIdx? isScopeEnd with _ | j <;> rfl
    have hLle : ((v.take e).flatMap Proofs.External.Auth.charUtf8).length ≤ Usize.max := by
      have := congrArg List.length (take_flatMap_take v e)
      rw [List.length_take, ← hVv] at this
      have := V.property
      omega
    have hpos : (ExtModel.usize ((v.take e).flatMap Proofs.External.Auth.charUtf8).length > 0#usize) ↔
        0 < e := by
      have hu := Proofs.External.Skill.usize_val hLle
      rw [gt_iff_lt, UScalar.lt_equiv, hu, show (0#usize : Usize).val = 0 from rfl]
      constructor
      · intro h
        rcases Nat.eq_zero_or_pos e with rfl | h'
        · simp at h
        · exact h'
      · intro h
        obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil hvne
        rw [hd]
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
        have := List.length_pos_of_ne_nil (Proofs.External.Auth.charUtf8_ne_nil d)
        omega
    simp only [hsq, hfse, bind_ok, hend]
    by_cases hep : 0 < e
    · obtain ⟨W', hW', hW'v⟩ := hidx V v e hVv
      simp only [(hpos.2 hep), ite_true, hW', bind_ok, hown W' _ hW'v]
      apply (WP.spec_ok _).2
      subst hv
      split
      · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hq
      · simp only [he, hep, ite_true]
    · have hn : ¬ (ExtModel.usize ((v.take e).flatMap Proofs.External.Auth.charUtf8).length >
          0#usize) := fun h => hep (hpos.1 h)
      simp only [hn, ite_false]
      apply (WP.spec_ok _).2
      subst hv
      split
      · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hq
      · simp only [he, hep, ite_false]

/-- **TR02, failure off UTF-8**: for bytes that are not UTF-8 (no Rust `&str`), the call fails
`undef` at `to_ascii_lowercase` (line 51); so premise (U) of `extract_scope_from_header_spec` is
exact. A witnessing input: the byte `0xFF` (witness below). Placement: internal. -/
theorem extract_scope_from_header_fail (header : Str) (h : ¬ ExtModel.IsUtf8 header.val) :
    extract_scope_from_header header = fail .undef := by
  have hn : ExtModel.strOfBytes? (header.val.map ExtModel.asciiLowercase) = none :=
    (Proofs.External.Utf8.strOfBytes?_eq_none_iff _).2 fun t ht =>
      h (Proofs.External.MetadataResolver.isUtf8_of_isUtf8_map_asciiLowercase ⟨t, ht⟩)
  unfold extract_scope_from_header
  simp only [alloc.str.Str.to_ascii_lowercase, hn, bind_fail]

end rmcp.transport.common.http_header

/-! ## `transport/common/server_side_http.rs` (TR03–TR07; top-level) -/

namespace rmcp.transport.common.server_side_http

/-- A hexadecimal digit of `(r &&& m) ||| o` is computed digit by digit. -/
theorem nibble_or_and (r m o k : Nat) :
    ((r &&& m) ||| o) / 16 ^ k % 16 = ((r / 16 ^ k % 16) &&& (m / 16 ^ k % 16)) ||| (o / 16 ^ k % 16) := by
  have h16 : (16 : Nat) ^ k = 2 ^ (4 * k) := by rw [Nat.pow_mul]
  rw [h16, show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_or]
  cases decide (j < 4) <;> simp

/-- The version digit of `Uuid::new_v4` is `4`. -/
theorem uuidV4Bits_nibble_version (r : Nat) : ExtModel.uuidV4Bits r / 16 ^ 19 % 16 = 4 := by
  unfold ExtModel.uuidV4Bits
  rw [nibble_or_and]
  have : r / 16 ^ 19 % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize r / 16 ^ 19 % 16 = a at this
  revert a
  decide

/-- The variant digit of `Uuid::new_v4` is between `8` and `b`. -/
theorem uuidV4Bits_nibble_variant (r : Nat) :
    8 ≤ ExtModel.uuidV4Bits r / 16 ^ 15 % 16 ∧ ExtModel.uuidV4Bits r / 16 ^ 15 % 16 ≤ 11 := by
  unfold ExtModel.uuidV4Bits
  rw [nibble_or_and]
  have : r / 16 ^ 15 % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize r / 16 ^ 15 % 16 = a at this
  revert a
  decide

/-- The byte of the lowercase hexadecimal digit of `n < 16`. -/
def hexByte (n : Nat) : U8 := ExtModel.byte (if n < 10 then 48 + n else 87 + n)

/-- The UTF-8 bytes of a hexadecimal digit. -/
theorem charUtf8_uuidHexDigit : ∀ n < 16,
    Proofs.External.Auth.charUtf8 (ExtModel.uuidHexDigit n) = [hexByte n] := by
  decide +kernel

/-- The byte of a hexadecimal digit is a lowercase hexadecimal digit. -/
theorem isLowerHexDigit_hexByte : ∀ n < 16, Defs.Skill.isLowerHexDigit (hexByte n) = true := by
  decide +kernel

/-- The UTF-8 byte of `-`. -/
theorem charUtf8_hyphen : Proofs.External.Auth.charUtf8 '-' = [45#u8] := by decide +kernel

/-- The hyphenated form of 32 digits with the version and variant digits is a session id text. -/
theorem isSessionIdText_of_nibbles (f : Nat → Nat) (hf : ∀ i, f i < 16) (h12 : f 12 = 4)
    (h16 : 8 ≤ f 16 ∧ f 16 ≤ 11) :
    isSessionIdText (ExtModel.utf8 (String.ofList
      (((List.range 32).map (fun i => ExtModel.uuidHexDigit (f i))).take 8 ++ ['-'] ++
        (((List.range 32).map (fun i => ExtModel.uuidHexDigit (f i))).drop 8).take 4 ++ ['-'] ++
        (((List.range 32).map (fun i => ExtModel.uuidHexDigit (f i))).drop 12).take 4 ++ ['-'] ++
        (((List.range 32).map (fun i => ExtModel.uuidHexDigit (f i))).drop 16).take 4 ++ ['-'] ++
        ((List.range 32).map (fun i => ExtModel.uuidHexDigit (f i))).drop 20))) = true := by
  rw [Proofs.External.Auth.utf8_ofList_eq_flatMap]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.flatMap_cons,
    List.flatMap_nil, charUtf8_uuidHexDigit _ (hf _), charUtf8_hyphen, 
    List.append_nil]
  have hv : (hexByte (f 16)).val = 56 ∨ (hexByte (f 16)).val = 57 ∨ (hexByte (f 16)).val = 97 ∨
      (hexByte (f 16)).val = 98 := by
    have : ∀ n < 16, 8 ≤ n → n ≤ 11 → (hexByte n).val = 56 ∨ (hexByte n).val = 57 ∨
        (hexByte n).val = 97 ∨ (hexByte n).val = 98 := by decide +kernel
    exact this _ (hf 16) h16.1 h16.2
  have h4 : (hexByte 4).val = 52 := by decide +kernel
  unfold isSessionIdText
  simp [List.range_succ, isLowerHexDigit_hexByte _ (hf _), h12, h4, hv]

/-- The text of every `Uuid::new_v4` is a session id text. -/
theorem isSessionIdText_uuidHyphenated (r : Nat) :
    isSessionIdText (ExtModel.utf8 (ExtModel.uuidHyphenated (ExtModel.uuidV4Bits r))) = true :=
  isSessionIdText_of_nibbles (fun i => ExtModel.uuidV4Bits r / 16 ^ (31 - i) % 16)
    (fun _ => Nat.mod_lt _ (by decide)) (uuidV4Bits_nibble_version r) (uuidV4Bits_nibble_variant r)

/-- A session id text has 36 bytes. -/
theorem length_of_isSessionIdText {l : List U8} (h : isSessionIdText l = true) : l.length = 36 := by
  unfold isSessionIdText at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1


/-- **Spec theorem for `rmcp::transport::common::server_side_http::session_id`** (TR03)

The call never fails and the session id is the text of a hyphenated lowercase version-4 UUID: 36
bytes, `-` at positions 8, 13, 18, 23, the version digit `4` at position 14, a variant digit
`8`–`b` at position 19, lowercase hexadecimal digits elsewhere
(`Defs.TransportServer.isSessionIdText`; upstream lines 16–18,
`uuid::Uuid::new_v4().to_string().into()`; patched lines 16–19, hunk U1, `prim::new_v4_string`,
patched lines 25–27). A fact true of every value of the random bits (review
rule "`transport/` values"); nothing is said about which id, and no statement relates two ids (the
model has one random value, `ExtModel.uuidRandomBits`; Rust draws fresh bits per call). Stated
exception, not a premise: Rust panics if the operating system's random source fails; the model
never fails. No premise. Placement: top-level (`pub fn`, no target calls it). -/
@[step]
theorem session_id_spec :
    session_id ⦃ (result : alloc.rcs.arc.Arc Str) =>
      isSessionIdText result.data.val ⦄ := by
  have h := isSessionIdText_uuidHyphenated ExtModel.uuidRandomBits.val
  have hlen : (ExtModel.utf8 (ExtModel.uuidHyphenated
      (ExtModel.uuidV4Bits ExtModel.uuidRandomBits.val))).length ≤ Usize.max := by
    rw [length_of_isSessionIdText h]; scalar_tac
  unfold session_id
  simp only [transport.common.server_side_http.prim.new_v4_string, bind_ok,
    core.convert.IntoFrom.into, alloc.rcs.arc.ArcStr.Insts.CoreConvertFromString.from,
    alloc.string.String.as_bytes, hlen, _root_.dite_true]
  exact (WP.spec_ok _).2 (by rw [Slice.from_val]; exact h)

/-- **Spec theorem for `rmcp::transport::common::server_side_http::ServerSseMessage::new`** (TR04)

Generic in the event-id type `T0` with its `Into<String>` instance (caller code): for a conversion
of `event_id` that returns `s` (premise `h_into`), the message with `event_id = Some(s)`, the
message in an `Arc` and no retry hint (upstream lines 95–101; patched 105–111). Every other outcome
of the conversion is covered by `ServerSseMessage.new_eq`. Placement: top-level. -/
@[step]
theorem ServerSseMessage.new_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (event_id : T0)
    (message : model.JsonRpcMessage model.ServerRequest model.ServerResult
      model.ServerNotification)
    (s : String) (h_into : coreconvertIntoT0StringInst.into event_id = ok s) :
    ServerSseMessage.new coreconvertIntoT0StringInst event_id message ⦃
      (result : ServerSseMessage) =>
      result = { event_id := some s, message := some { data := message }, retry := none } ⦄ := by
  simp only [ServerSseMessage.new, h_into, bind_ok, alloc.rcs.arc.Arc.new, WP.spec_ok]

/-- **TR04 for every outcome of the conversion**: `new` is the conversion of `event_id` followed by
the message of `ServerSseMessage.new_spec` (lines 95–101), so a failing or diverging conversion
fails or diverges the same way. No premise. Placement: top-level. -/
theorem ServerSseMessage.new_eq {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (event_id : T0)
    (message : model.JsonRpcMessage model.ServerRequest model.ServerResult
      model.ServerNotification) :
    ServerSseMessage.new coreconvertIntoT0StringInst event_id message =
      (do
        let s ← coreconvertIntoT0StringInst.into event_id
        ok ({ event_id := some s, message := some { data := message }, retry := none } :
          ServerSseMessage)) := by
  simp only [ServerSseMessage.new, alloc.rcs.arc.Arc.new, bind_ok]

/-- **Spec theorem for `rmcp::transport::common::server_side_http::ServerSseMessage::from_message`**
(TR05)

The message in an `Arc`, with no event id and no retry hint (upstream lines 104–110; patched
114–120). No premise. Placement: top-level. -/
@[step]
theorem ServerSseMessage.from_message_spec
    (message : model.JsonRpcMessage model.ServerRequest model.ServerResult
      model.ServerNotification) :
    ServerSseMessage.from_message message ⦃ (result : ServerSseMessage) =>
      result = { event_id := none, message := some { data := message }, retry := none } ⦄ := by
  simp only [ServerSseMessage.from_message, alloc.rcs.arc.Arc.new, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::transport::common::server_side_http::ServerSseMessage::priming`**
(TR06)

For a conversion of `event_id` that returns `s` (premise `h_into`), the priming event: `event_id =
Some(s)`, no message, the retry hint `retry` unchanged (upstream lines 115–121; patched 125–131;
SEP-1699). Every other outcome of the conversion: `ServerSseMessage.priming_eq`. Placement:
top-level. -/
@[step]
theorem ServerSseMessage.priming_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (event_id : T0)
    (retry : core.time.Duration) (s : String)
    (h_into : coreconvertIntoT0StringInst.into event_id = ok s) :
    ServerSseMessage.priming coreconvertIntoT0StringInst event_id retry ⦃
      (result : ServerSseMessage) =>
      result = { event_id := some s, message := none, retry := some retry } ⦄ := by
  simp only [ServerSseMessage.priming, h_into, bind_ok, WP.spec_ok]

/-- **TR06 for every outcome of the conversion** (lines 115–121). No premise. Placement:
top-level. -/
theorem ServerSseMessage.priming_eq {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (event_id : T0)
    (retry : core.time.Duration) :
    ServerSseMessage.priming coreconvertIntoT0StringInst event_id retry =
      (do
        let s ← coreconvertIntoT0StringInst.into event_id
        ok ({ event_id := some s, message := none, retry := some retry } : ServerSseMessage)) := by
  simp only [ServerSseMessage.priming]

/-- **Spec theorem for `rmcp::transport::common::server_side_http::ServerSseMessage::retry`**
(TR07)

The retry hint alone: no event id (so the client's last event id is unchanged), no message, the
hint `retry` unchanged (upstream lines 124–130; patched 134–140). No premise. Placement:
top-level. -/
@[step]
theorem ServerSseMessage.impl.retry_spec (retry : core.time.Duration) :
    ServerSseMessage.impl.retry retry ⦃ (result : ServerSseMessage) =>
      result = { event_id := none, message := none, retry := some retry } ⦄ := by
  simp only [ServerSseMessage.impl.retry, WP.spec_ok]

end rmcp.transport.common.server_side_http

/-! ## `transport/streamable_http_server/session/local.rs` (TR08, TR09; top-level) -/

namespace rmcp.transport.streamable_http_server.session.local

/-- The decimal fold never decreases its accumulator. -/
theorem le_foldl_digits (acc : Nat) (l : List U8) :
    acc ≤ l.foldl (fun acc c => 10 * acc + (c.val - 48)) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih => simp only [List.foldl_cons]; exact le_trans (by omega) (ih _)

/-- The digit loop of the unsigned `from_str` in terms of the leading digits: overflow of the
leading digits first, then an invalid digit, otherwise the value. -/
theorem unsignedDigitLoop_eq (max : Nat) : ∀ (acc : Nat) (l : List U8), acc ≤ max →
    ExtModel.unsignedDigitLoop max acc l =
      if max < (l.takeWhile Defs.IntParse.isAsciiDigit).foldl
          (fun acc c => 10 * acc + (c.val - 48)) acc then .error .PosOverflow
      else if l.all Defs.IntParse.isAsciiDigit then
        .ok (l.foldl (fun acc c => 10 * acc + (c.val - 48)) acc)
      else .error .InvalidDigit
  | acc, [], h => by
    simp only [ExtModel.unsignedDigitLoop, List.takeWhile_nil, List.foldl_nil, List.all_nil]
    simp [Nat.not_lt.2 h]
  | acc, c :: rest, h => by
    unfold ExtModel.unsignedDigitLoop ExtModel.decDigit?
    by_cases hc : 48 ≤ c.val ∧ c.val ≤ 57
    · have hd : Defs.IntParse.isAsciiDigit c = true := by
        simp [Defs.IntParse.isAsciiDigit, hc]
      simp only [hc, and_self, ite_true, List.takeWhile_cons, hd, List.foldl_cons, List.all_cons,
        Bool.true_and]
      by_cases ho : acc * 10 + (c.val - 48) ≤ max
      · have ho2 : 10 * acc + (c.val - 48) ≤ max := by omega
        rw [Nat.mul_comm acc 10]
        simp only [ho2, ite_true]
        exact unsignedDigitLoop_eq max _ rest ho2
      · have := le_foldl_digits (10 * acc + (c.val - 48))
          (rest.takeWhile Defs.IntParse.isAsciiDigit)
        have ho' : max < (rest.takeWhile Defs.IntParse.isAsciiDigit).foldl
            (fun acc c => 10 * acc + (c.val - 48)) (10 * acc + (c.val - 48)) := by omega
        simp only [ho, ite_false, ho', ite_true]
    · have hd : Defs.IntParse.isAsciiDigit c = false := by
        simp [Defs.IntParse.isAsciiDigit, hc]
      simp only [hc, ite_false, List.takeWhile_cons, hd, List.all_cons, Bool.false_and]
      simp [Nat.not_lt.2 h]

/-- A value returned by the digit loop is at most the maximum. -/
theorem unsignedDigitLoop_le (max : Nat) : ∀ (acc : Nat) (l : List U8) (v : Nat), acc ≤ max →
    ExtModel.unsignedDigitLoop max acc l = .ok v → v ≤ max
  | acc, [], v, h, hv => by
    simp only [ExtModel.unsignedDigitLoop, Except.ok.injEq] at hv; omega
  | acc, c :: rest, v, h, hv => by
    unfold ExtModel.unsignedDigitLoop at hv
    split at hv
    · simp at hv
    · split at hv
      · exact unsignedDigitLoop_le max _ rest v (by omega) hv
      · simp at hv

/-- Bytes are equal exactly when their values are. -/
theorem u8_eq_iff_val (c d : U8) : c = d ↔ c.val = d.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- The trusted unsigned `from_str` model agrees with `Defs.TransportServer.parseUnsigned`. -/
theorem unsignedFromAscii_eq_parseUnsigned (max : Nat) (s : List U8) :
    ExtModel.unsignedFromAscii max s = parseUnsigned max s := by
  have hloop := fun l => unsignedDigitLoop_eq max 0 l (Nat.zero_le _)
  unfold ExtModel.unsignedFromAscii parseUnsigned
  rcases s with _ | ⟨c, _ | ⟨d, rest⟩⟩
  · rfl
  · have hpm : (c = Defs.IntParse.plus ∨ c = Defs.IntParse.minus) ↔ (c.val = 43 ∨ c.val = 45) := by
      simp only [u8_eq_iff_val, Defs.IntParse.plus, Defs.IntParse.minus]; rfl
    simp only [hpm, hloop, Defs.IntParse.digitsValue]
    rfl
  · have hp : (c = Defs.IntParse.plus) ↔ c.val = 43 := by
      simp only [u8_eq_iff_val, Defs.IntParse.plus]; rfl
    simp only [hp, hloop, Defs.IntParse.digitsValue]
    rfl

/-- A number parsed by the unsigned `from_str` model is at most the maximum. -/
theorem unsignedFromAscii_le (max : Nat) (s : List U8) (v : Nat)
    (h : ExtModel.unsignedFromAscii max s = .ok v) : v ≤ max := by
  unfold ExtModel.unsignedFromAscii at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · exact unsignedDigitLoop_le max 0 _ v (Nat.zero_le _) h
  · split at h <;> exact unsignedDigitLoop_le max 0 _ v (Nat.zero_le _) h

/-- `ExtModel.findBytes` with a one-byte needle is the first index of the byte. -/
theorem findBytes_singleton_eq_findIdx? (c : U8) :
    ∀ l : List U8, ExtModel.findBytes [c] l = l.findIdx? (· = c)
  | [] => rfl
  | x :: l => by
    have ih := findBytes_singleton_eq_findIdx? c l
    have hcons : ExtModel.findBytes [c] (x :: l) =
        if x = c then some 0 else (ExtModel.findBytes [c] l).map (· + 1) := by
      unfold ExtModel.findBytes
      rw [List.length_cons, List.range_succ_eq_map, List.find?_cons, List.find?_map]
      have hfun : ((fun i => [c].isPrefixOf (List.drop i (x :: l))) ∘ Nat.succ) =
          fun i => [c].isPrefixOf (List.drop i l) := by
        funext i; simp
      rw [hfun]
      by_cases h : x = c
      · subst h; simp [List.isPrefixOf]
      · have h' : [c].isPrefixOf (List.drop 0 (x :: l)) = false := by
          simp [List.isPrefixOf, Ne.symm h]
        simp only [h', h, ite_false]
    rw [hcons, ih, List.findIdx?_cons]
    by_cases h : x = c <;> simp [h]

/-- The bytes of the literal `"/"`. -/
theorem slash_toStr_val : (toStr "/").val = [slash] := by
  rw [Proofs.External.Utf8.toStr_val]; decide +kernel

/-- `split_once` at `/` without a `/`. -/
theorem split_once_slash_of_none (s : Str) (h : s.val.findIdx? (· = slash) = none) :
    transport.streamable_http_server.session.local.prim.split_once s (toStr "/") = ok none := by
  simp only [transport.streamable_http_server.session.local.prim.split_once, slash_toStr_val,
    findBytes_singleton_eq_findIdx?, h]

/-- `split_once` at `/` splits at the first `/`. -/
theorem split_once_slash_of_some (s : Str) (i : Nat) (h : s.val.findIdx? (· = slash) = some i) :
    ∃ a b : Str, transport.streamable_http_server.session.local.prim.split_once s (toStr "/") =
      ok (some (a, b)) ∧ a.val = s.val.take i ∧ b.val = s.val.drop (i + 1) := by
  simp only [transport.streamable_http_server.session.local.prim.split_once, slash_toStr_val,
    findBytes_singleton_eq_findIdx?, h, List.length_singleton]
  exact ⟨_, _, rfl, Slice.from_val _ _, Slice.from_val _ _⟩

/-- `usize::from_str` on a text the model rejects. -/
theorem usize_from_str_of_error (src : Str) (k : ExtModel.IntErrorKind)
    (h : ExtModel.unsignedFromAscii Usize.max src.val = .error k) :
    Usize.Insts.CoreStrTraitsFromStrParseIntError.from_str src = ok (.Err { kind := k }) := by
  simp only [Usize.Insts.CoreStrTraitsFromStrParseIntError.from_str, h]

/-- `usize::from_str` on a text the model accepts. -/
theorem usize_from_str_of_ok (src : Str) (v : Nat)
    (h : ExtModel.unsignedFromAscii Usize.max src.val = .ok v) :
    ∃ x : Usize, Usize.Insts.CoreStrTraitsFromStrParseIntError.from_str src = ok (.Ok x) ∧
      x.val = v :=
  ⟨_, by simp only [Usize.Insts.CoreStrTraitsFromStrParseIntError.from_str, h],
    Proofs.External.Skill.usize_val (unsignedFromAscii_le _ _ _ h)⟩

/-- `u64::from_str` on a text the model rejects. -/
theorem u64_from_str_of_error (src : Str) (k : ExtModel.IntErrorKind)
    (h : ExtModel.unsignedFromAscii U64.max src.val = .error k) :
    U64.Insts.CoreStrTraitsFromStrParseIntError.from_str src = ok (.Err { kind := k }) := by
  simp only [U64.Insts.CoreStrTraitsFromStrParseIntError.from_str, h]

/-- `u64::from_str` on a text the model accepts. -/
theorem u64_from_str_of_ok (src : Str) (v : Nat)
    (h : ExtModel.unsignedFromAscii U64.max src.val = .ok v) :
    ∃ x : U64, U64.Insts.CoreStrTraitsFromStrParseIntError.from_str src = ok (.Ok x) ∧
      x.val = v := by
  refine ⟨⟨BitVec.ofNat 64 v⟩, by simp only [U64.Insts.CoreStrTraitsFromStrParseIntError.from_str, h], ?_⟩
  have hle := unsignedFromAscii_le _ _ _ h
  have hlt : v < 2 ^ 64 := by
    have : U64.max = 2 ^ 64 - 1 := by simp [U64.max_def, U64.numBits_def]
    omega
  show (BitVec.ofNat 64 v).toNat = v
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]


/-- **Spec theorem for `<EventId as FromStr>::from_str`** (TR08)

The call never fails. `Ok(e)` exactly when `Defs.TransportServer.eventIdOf` succeeds, with the
index and the request id of `e` as the numbers it gives: with a `/`, the text before the first `/`
is the index (`usize`) and the text after it the request id (`u64`); without one, the whole text
is the index and there is no request id. Each part follows Rust's unsigned `from_str` (one optional
leading `+`, decimal digits, leading zeros allowed, no white space). On failure the error is always
`InvalidIndex` with the error kind of the first failing parse (upstream lines 212–230; patched
212–231, hunk E1: `split_once` in `prim`, patched lines 1314–1316). No premise.

Recorded behaviour TRSR-A1: a request id that does not parse is reported as `InvalidIndex`
(line 217, `.map_err(EventIdParseError::InvalidIndex)`), not as `InvalidNumericRequestId`, which no
code path builds (nor `InvalidRequestIdType`, `MissingRequestId`). Recorded behaviour TRSR-A2: the
parser accepts non-canonical texts that `Display` (lines 189–197) never writes: `+5`, `007`,
`+1/+2`, `1/02`; `1/2/3` fails (the request id `2/3` is not a number); `/5` and `5/` fail with
`Empty`. Placement: top-level (`impl FromStr` of a `pub` type; no target calls it). -/
@[step]
theorem EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str_spec (s : Str) :
    EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str s ⦃
      (result : core.result.Result EventId EventIdParseError) =>
      match result with
      | .Ok e => eventIdOf s.val = .ok (e.http_request_id.map (·.val), e.index.val)
      | .Err (.InvalidIndex err) => eventIdOf s.val = .error err.kind
      | .Err _ => False ⦄ := by
  unfold EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str eventIdOf
  simp only [← unsignedFromAscii_eq_parseUnsigned]
  rcases hf : List.findIdx? (fun x => decide (x = slash)) s.val with _ | i
  · simp only [split_once_slash_of_none s hf, bind_ok]
    rcases hp : ExtModel.unsignedFromAscii Usize.max s.val with k | v
    · simp [usize_from_str_of_error s k hp, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        P.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorEventIdParseError.call_once,
        EventIdParseError.InvalidIndex.constructor,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok,
        Except.map]
    · obtain ⟨x, hx, hxv⟩ := usize_from_str_of_ok s v hp
      simp [hx, hxv, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok,
        Except.map]
  · obtain ⟨A, B, hsplit, hAv, hBv⟩ := split_once_slash_of_some s i hf
    simp only [hsplit, bind_ok]
    rw [← hAv, ← hBv]
    rcases hp : ExtModel.unsignedFromAscii Usize.max A.val with k | v
    · simp [usize_from_str_of_error A k hp, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        P.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorEventIdParseError.call_once,
        EventIdParseError.InvalidIndex.constructor,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
      rfl
    obtain ⟨x, hx, hxv⟩ := usize_from_str_of_ok A v hp
    rcases hq : ExtModel.unsignedFromAscii U64.max B.val with k | w
    · simp [hx, u64_from_str_of_error B k hq, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        P.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorEventIdParseError.call_once,
        EventIdParseError.InvalidIndex.constructor,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
      rfl
    · obtain ⟨y, hy, hyv⟩ := u64_from_str_of_ok B w hq
      simp [hx, hy, hxv, hyv, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]
      rfl

/-- **Spec theorem for `<SessionConfig as Default>::default`** (TR09)

The documented defaults: channel capacity 16, keep-alive `Some(300 s)`, SSE retry `Some(3 s)`,
completed-cache TTL 60 s, `init_timeout` `Some(60 s)` (upstream lines 1258–1268 with the
constants of lines 1250–1256; the doc comments of lines 1220–1248: "Default is 16", "Defaults to 5
minutes", "Default is 3 seconds", "Default is 60 seconds" twice). No premise. Placement: top-level
(`impl Default` of a `pub` type). -/
@[step]
theorem SessionConfig.Insts.CoreDefaultDefault.default_spec :
    SessionConfig.Insts.CoreDefaultDefault.default ⦃ (result : SessionConfig) =>
      result =
        { channel_capacity := 16#usize, keep_alive := some (seconds 300#u64),
          sse_retry := some (seconds 3#u64), completed_cache_ttl := seconds 60#u64,
          init_timeout := some (seconds 60#u64) } ⦄ := by
  simp only [SessionConfig.Insts.CoreDefaultDefault.default, SessionConfig.DEFAULT_KEEP_ALIVE,
    SessionConfig.DEFAULT_SSE_RETRY, SessionConfig.DEFAULT_INIT_TIMEOUT,
    SessionConfig.DEFAULT_COMPLETED_CACHE_TTL, SessionConfig.DEFAULT_CHANNEL_CAPACITY,
    core.time.Duration.from_secs, bind_ok, WP.spec_ok, seconds]

end rmcp.transport.streamable_http_server.session.local

/-! ## `transport/streamable_http_server/session/store.rs` (TR10; top-level) -/

namespace rmcp.transport.streamable_http_server.session.store

/-- **Spec theorem for
`rmcp::transport::streamable_http_server::session::store::SessionState::new`** (TR10)

The state holding the given `InitializeRequestParams` unchanged (upstream lines 73–75). No premise.
Placement: top-level. -/
@[step]
theorem SessionState.new_spec (initialize_params : model.InitializeRequestParams) :
    SessionState.new initialize_params ⦃ (result : SessionState) =>
      result = { initialize_params } ⦄ := by
  simp only [SessionState.new, WP.spec_ok]

end rmcp.transport.streamable_http_server.session.store

/-! ## `transport/streamable_http_server/tower.rs` (TR12, TR12a, TR12b, TR13, TR13a, TR13b, TR11,
TR13c, TR14, TR19; internal), in patched source order except that TR11 comes before its caller
TR13c -/

namespace rmcp.transport.streamable_http_server.tower

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::unquoted_step`** (TR12b,
patch-created)

The quoting step of the original closure (`Defs.Tower.unquotedStep`; upstream lines
60–73; patched lines 90–105): `(quoted, escaped, split)` after one character. No premise.
Placement: internal (private, patch-created). -/
@[step]
theorem unquoted_step_spec (quoted escaped : Bool) (character delimiter : Char) :
    unquoted_step quoted escaped character delimiter ⦃ (result : Bool × Bool × Bool) =>
      result = unquotedStep quoted escaped character delimiter ⦄ := by
  have h92 : Char.Insts.CoreConvertFromU8.from 92#u8 = ok '\\' := rfl
  have h34 : Char.Insts.CoreConvertFromU8.from 34#u8 = ok '"' := rfl
  have hb : ∀ a b : Char, decide (a = b) = (a == b) := fun a b => by
    by_cases h : a = b <;> simp [h]
  unfold unquoted_step unquotedStep
  cases escaped <;> cases quoted <;>
    simp only [h92, h34, bind_ok, ite_true, ite_false, Bool.false_eq_true, Bool.true_and,
      Bool.false_and, Bool.not_true, Bool.not_false, Bool.true_and, beq_iff_eq] <;>
    (try split_ifs) <;> simp_all [WP.spec_ok]

section
open ExtModel Proofs.External.Auth

theorem lead_two (x : UInt8) : 128 ≤ (x &&& 31 ||| 192).toNat ∧ (x &&& 31 ||| 192).toNat < 224 := by
  have hx := UInt8.toNat_lt x
  rw [UInt8.toNat_or, UInt8.toNat_and]
  have h : ∀ b < 256, 128 ≤ (b &&& 31 ||| 192) ∧ (b &&& 31 ||| 192) < 224 := by decide +kernel
  exact h _ hx

theorem lead_three (x : UInt8) : 224 ≤ (x &&& 15 ||| 224).toNat ∧ (x &&& 15 ||| 224).toNat < 240 := by
  have hx := UInt8.toNat_lt x
  rw [UInt8.toNat_or, UInt8.toNat_and]
  have h : ∀ b < 256, 224 ≤ (b &&& 15 ||| 224) ∧ (b &&& 15 ||| 224) < 240 := by decide +kernel
  exact h _ hx

theorem lead_four (x : UInt8) : 240 ≤ (x &&& 7 ||| 240).toNat := by
  have hx := UInt8.toNat_lt x
  rw [UInt8.toNat_or, UInt8.toNat_and]
  have h : ∀ b < 256, 240 ≤ (b &&& 7 ||| 240) := by decide +kernel
  exact h _ hx

theorem exists_cons_charUtf8_utf8SeqLength (c : Char) :
    ∃ x t, charUtf8 c = x :: t ∧ utf8SeqLength x = (charUtf8 c).length := by
  have hpos := Char.utf8Size_pos c
  have hle := Char.utf8Size_le_four c
  have hlen : (charUtf8 c).length = c.utf8Size := by
    rw [Proofs.External.Utf8.length_utf8]; simp
  rw [hlen, charUtf8_eq]
  rcases (by omega : c.utf8Size = 1 ∨ c.utf8Size = 2 ∨ c.utf8Size = 3 ∨ c.utf8Size = 4)
    with h | h | h | h
  · rw [String.utf8EncodeChar_eq_singleton h]
    refine ⟨_, _, rfl, ?_⟩
    unfold utf8SeqLength
    rw [Proofs.External.Auth.val_byte_toNat, h]
    have h' := UInt32.le_iff_toNat_le.1 (Char.utf8Size_eq_one_iff.1 h)
    have h127 : (127 : UInt32).toNat = 127 := rfl
    have : (c.val.toUInt8).toNat < 128 := by rw [UInt32.toNat_toUInt8]; omega
    rw [ite_eq_left this]
  · rw [String.utf8EncodeChar_eq_cons_cons h]
    refine ⟨_, _, rfl, ?_⟩
    unfold utf8SeqLength
    rw [Proofs.External.Auth.val_byte_toNat, h]
    have := lead_two ((c.val >>> 6).toUInt8)
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [String.utf8EncodeChar_eq_cons_cons_cons h]
    refine ⟨_, _, rfl, ?_⟩
    unfold utf8SeqLength
    rw [Proofs.External.Auth.val_byte_toNat, h]
    have := lead_three ((c.val >>> 12).toUInt8)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [String.utf8EncodeChar_eq_cons_cons_cons_cons h]
    refine ⟨_, _, rfl, ?_⟩
    unfold utf8SeqLength
    rw [Proofs.External.Auth.val_byte_toNat, h]
    have := lead_four ((c.val >>> 18).toUInt8)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem utf8FirstChar?_charUtf8_append (c : Char) (R : List U8) :
    utf8FirstChar? (charUtf8 c ++ R) = some (c, (charUtf8 c).length) := by
  obtain ⟨x, t, hxt, hl⟩ := exists_cons_charUtf8_utf8SeqLength c
  unfold utf8FirstChar?
  rw [hxt, List.cons_append]
  simp only
  rw [hl, ← List.cons_append, ← hxt, List.take_left, charUtf8,
    Proofs.External.Utf8.strOfBytes?_utf8]
  simp

theorem byteLength_ofList (l : List Char) :
    Defs.Text.byteLength (String.ofList l) = (l.flatMap charUtf8).length := by
  rw [Defs.Text.byteLength, Proofs.External.Utf8.utf8Bytes_eq_utf8, utf8_ofList_eq_flatMap]

theorem char_at_eq (value : Str) (cs : List Char) (hv : value.val = cs.flatMap charUtf8)
    (k : Nat) (c : Char) (rest : List Char) (hk : cs.drop k = c :: rest) (index : Usize)
    (hi : index.val = ((cs.take k).flatMap charUtf8).length) :
    transport.streamable_http_server.tower.prim.char_at value index =
      ok (c, usize (charUtf8 c).length) := by
  have hcb : ExtModel.isCharBoundary value.val index.val = true := by
    rw [hv, hi]; exact transport.common.http_header.isCharBoundary_flatMap_take cs k
  have hdrop : value.val.drop index.val = charUtf8 c ++ rest.flatMap charUtf8 := by
    rw [hv, hi, transport.common.http_header.drop_flatMap_take, hk, List.flatMap_cons]
  obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil (charUtf8_ne_nil c)
  unfold transport.streamable_http_server.tower.prim.char_at
  rw [hcb]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hdrop]
  have hne : charUtf8 c ++ rest.flatMap charUtf8 = x :: (t ++ rest.flatMap charUtf8) := by
    rw [hxt, List.cons_append]
  rw [hne]
  simp only
  rw [← hne, utf8FirstChar?_charUtf8_append]
end

theorem unquoted_step_eq (quoted escaped : Bool) (character delimiter : Char) :
    unquoted_step quoted escaped character delimiter =
      ok (unquotedStep quoted escaped character delimiter) := by
  have h92 : Char.Insts.CoreConvertFromU8.from 92#u8 = ok '\\' := rfl
  have h34 : Char.Insts.CoreConvertFromU8.from 34#u8 = ok '"' := rfl
  have hb : (character == delimiter) = decide (character = delimiter) := rfl
  unfold unquoted_step unquotedStep
  rw [hb]
  cases escaped <;> cases quoted <;>
    simp only [h92, h34, bind_ok, ite_true, ite_false, Bool.false_eq_true, Bool.true_and,
      Bool.false_and, Bool.not_true, Bool.not_false, Bool.true_and, beq_iff_eq] <;>
    split_ifs <;> simp_all

theorem len_val_str (s : Str) : (Slice.len s).val = s.val.length := by
  have := Slice.len_val s
  rw [this]

theorem eq_of_unquotedStep_split {q e : Bool} {c d : Char} {q' e' : Bool}
    (h : unquotedStep q e c d = (q', e', true)) : c = d := by
  unfold unquotedStep at h
  split_ifs at h <;> simp_all

theorem splitUnquotedChars_ne_nil (d : Char) :
    ∀ (q e : Bool) (cur cs : List Char), splitUnquotedChars d q e cur cs ≠ []
  | _, _, cur, [] => by simp [splitUnquotedChars]
  | q, e, cur, c :: cs => by
    unfold splitUnquotedChars
    split
    · simp
    · exact splitUnquotedChars_ne_nil d _ _ _ cs

theorem length_flatMap_reverse (l : List Char) :
    (l.reverse.flatMap Proofs.External.Auth.charUtf8).length =
      (l.flatMap Proofs.External.Auth.charUtf8).length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih]
    omega

theorem flatMap_take_succ (cs : List Char) (k : Nat) (hk : k < cs.length) :
    (cs.take (k + 1)).flatMap Proofs.External.Auth.charUtf8 =
      (cs.take k).flatMap Proofs.External.Auth.charUtf8 ++ Proofs.External.Auth.charUtf8 cs[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.flatMap_append]
  simp

theorem split_unquoted_ranges_loop_eq (value : Str) (delimiter : Char) (cs : List Char)
    (hv : value.val = cs.flatMap Proofs.External.Auth.charUtf8) :
    ∀ n k (ranges : alloc.vec.Vec (Usize × Usize)) (quoted escaped : Bool) (start index : Usize)
      (cur : List Char), cs.length - k = n → k ≤ cs.length →
      index.val = ((cs.take k).flatMap Proofs.External.Auth.charUtf8).length →
      start.val + (cur.flatMap Proofs.External.Auth.charUtf8).length = index.val →
      ranges.val.length + (splitUnquotedChars delimiter quoted escaped cur (cs.drop k)).length ≤
        Usize.max + 1 →
      ∃ (r : alloc.vec.Vec (Usize × Usize)) (s : Usize),
        split_unquoted_ranges_loop value delimiter ranges quoted escaped start index = ok (r, s) ∧
        r.val.map (fun p => (p.1.val, p.2.val)) ++
            [(s.val, (cs.flatMap Proofs.External.Auth.charUtf8).length)] =
          ranges.val.map (fun p => (p.1.val, p.2.val)) ++
            rangesOfPieces (byteLength (String.singleton delimiter)) start.val
              ((splitUnquotedChars delimiter quoted escaped cur (cs.drop k)).map String.ofList) := by
  have hmax := value.property
  intro n
  induction n with
  | zero =>
    intro k ranges quoted escaped start index cur hn hk hi hs _
    have hkl : k = cs.length := by omega
    subst hkl
    rw [List.take_length] at hi
    refine ⟨ranges, start, ?_, ?_⟩
    · rw [split_unquoted_ranges_loop, loop]
      have hlt : ¬ index < Slice.len value := by
        rw [UScalar.lt_equiv, len_val_str, hv]; omega
      simp only [split_unquoted_ranges_loop.body, core.str.Str.len, hlt, ite_false, bind_ok]
    · rw [List.drop_length]
      simp only [splitUnquotedChars, List.map_cons, List.map_nil, rangesOfPieces,
        byteLength_ofList, length_flatMap_reverse]
      congr 3
      omega
  | succ n ih =>
    intro k ranges quoted escaped start index cur hn hk hi hs hcount
    have hkl : k < cs.length := by omega
    have hdrop : cs.drop k = cs[k] :: cs.drop (k + 1) := List.drop_eq_getElem_cons hkl
    have htk := flatMap_take_succ cs k hkl
    have hwpos : 0 < (Proofs.External.Auth.charUtf8 cs[k]).length :=
      List.length_pos_of_ne_nil (Proofs.External.Auth.charUtf8_ne_nil _)
    have htot : ((cs.take (k + 1)).flatMap Proofs.External.Auth.charUtf8).length ≤
        (cs.flatMap Proofs.External.Auth.charUtf8).length := by
      have := congrArg List.length (transport.common.http_header.take_flatMap_take cs (k + 1))
      rw [List.length_take] at this; omega
    have htot' : ((cs.take k).flatMap Proofs.External.Auth.charUtf8).length +
        (Proofs.External.Auth.charUtf8 cs[k]).length ≤ (cs.flatMap Proofs.External.Auth.charUtf8).length := by
      rw [htk, List.length_append] at htot; exact htot
    have hlt : index < Slice.len value := by
      rw [UScalar.lt_equiv, len_val_str, hv, hi]
      rw [htk, List.length_append] at htot; omega
    have hchar := char_at_eq value cs hv k cs[k] (cs.drop (k + 1)) hdrop index hi
    have hw := Proofs.External.Skill.usize_val (n := (Proofs.External.Auth.charUtf8 cs[k]).length)
      (by rw [htk, List.length_append] at htot; rw [hv] at hmax; omega)
    obtain ⟨index1, hidx1, hidx1v⟩ : ∃ index1 : Usize,
        index + ExtModel.usize (Proofs.External.Auth.charUtf8 cs[k]).length = ok index1 ∧
          index1.val = ((cs.take (k + 1)).flatMap Proofs.External.Auth.charUtf8).length := by
      have := Usize.add_spec (x := index)
        (y := ExtModel.usize (Proofs.External.Auth.charUtf8 cs[k]).length)
        (by rw [hw, hi]; rw [hv] at hmax; omega)
      obtain ⟨z, hz, hzv⟩ := Proofs.External.WP.exists_ok_of_spec this
      exact ⟨z, hz, by rw [hzv, hw, hi, htk, List.length_append]⟩
    rcases hstep : unquotedStep quoted escaped cs[k] delimiter with ⟨q', e', sp⟩
    cases sp with
    | true =>
      have hcd := eq_of_unquotedStep_split hstep
      have hsplit : splitUnquotedChars delimiter quoted escaped cur (cs.drop k) =
          cur.reverse :: splitUnquotedChars delimiter q' e' [] (cs.drop (k + 1)) := by
        rw [hdrop, splitUnquotedChars, hstep]
      rw [hsplit] at hcount ⊢
      have hne := splitUnquotedChars_ne_nil delimiter q' e' [] (cs.drop (k + 1))
      have hpos : 0 < (splitUnquotedChars delimiter q' e' [] (cs.drop (k + 1))).length :=
        List.length_pos_of_ne_nil hne
      simp only [List.length_cons] at hcount
      obtain ⟨ranges2, hr2, hr2v⟩ := Proofs.External.WP.exists_ok_of_spec
        (alloc.vec.Vec.push_spec ranges (start, index) (by omega))
      obtain ⟨r, s, hrs, hrsv⟩ := ih (k + 1) ranges2 q' e' index1 index1 [] (by omega) (by omega)
        hidx1v (by simp) (by rw [hr2v, List.length_append]; simp; omega)
      refine ⟨r, s, ?_, ?_⟩
      · rw [split_unquoted_ranges_loop, loop]
        have hb : split_unquoted_ranges_loop.body value delimiter ranges quoted escaped start index =
            ok (.cont (ranges2, q', e', index1, index1)) := by
          simp only [split_unquoted_ranges_loop.body, core.str.Str.len, hlt, ite_true, hchar,
            bind_ok, unquoted_step_eq, hstep, uncurry_apply_pair, hr2, hidx1]
        simp only [hb, bind_ok]
        rw [split_unquoted_ranges_loop] at hrs
        exact hrs
      · rw [hrsv, hr2v]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          rangesOfPieces, List.singleton_append, byteLength_ofList, length_flatMap_reverse]
        congr 2
        · rw [hs]
        · congr 1
          rw [hidx1v, htk, List.length_append, ← hi, ← hs, hcd]
          rw [show String.singleton delimiter = String.ofList [delimiter] from rfl, byteLength_ofList]
          simp
    | false =>
      have hsplit : splitUnquotedChars delimiter quoted escaped cur (cs.drop k) =
          splitUnquotedChars delimiter q' e' (cs[k] :: cur) (cs.drop (k + 1)) := by
        rw [hdrop, splitUnquotedChars, hstep]
      rw [hsplit] at hcount ⊢
      obtain ⟨r, s, hrs, hrsv⟩ := ih (k + 1) ranges q' e' start index1 (cs[k] :: cur) (by omega)
        (by omega) hidx1v (by
          rw [hidx1v, htk, List.length_append, List.flatMap_cons, List.length_append, ← hi, ← hs]
          omega) hcount
      refine ⟨r, s, ?_, hrsv⟩
      rw [split_unquoted_ranges_loop, loop]
      have hb : split_unquoted_ranges_loop.body value delimiter ranges quoted escaped start index =
          ok (.cont (ranges, q', e', start, index1)) := by
        simp only [split_unquoted_ranges_loop.body, core.str.Str.len, hlt, ite_true, hchar,
          bind_ok, unquoted_step_eq, hstep, uncurry_apply_pair, hidx1, Bool.false_eq_true,
          ite_false]
      simp only [hb, bind_ok]
      rw [split_unquoted_ranges_loop] at hrs
      exact hrs

/-- `textOf` of the UTF-8 bytes of a string is the string. -/
theorem textOf_utf8 (t : String) : textOf (ExtModel.utf8 t) = t := by
  show (ExtModel.strOfBytes? (ExtModel.utf8 t)).getD "" = t
  rw [Proofs.External.Utf8.strOfBytes?_utf8]; rfl

theorem length_rangesOfPieces (w : Nat) :
    ∀ (start : Nat) (ps : List String), (rangesOfPieces w start ps).length = ps.length
  | _, [] => rfl
  | start, p :: ps => by
    simp only [rangesOfPieces, List.length_cons, length_rangesOfPieces w _ ps]

theorem split_unquoted_ranges_eq (value : Str) (delimiter : Char) (t : String)
    (ht : value.val = ExtModel.utf8 t) (hcount : (splitUnquoted delimiter t).length ≤ Usize.max) :
    ∃ R : alloc.vec.Vec (Usize × Usize), split_unquoted_ranges value delimiter = ok R ∧
      R.val.map (fun r => (r.1.val, r.2.val)) = splitUnquotedRanges delimiter t := by
  have hv : value.val = t.toList.flatMap Proofs.External.Auth.charUtf8 := by
    rw [ht, transport.common.http_header.utf8_eq_flatMap]
  have hc : (splitUnquotedChars delimiter false false [] t.toList).length ≤ Usize.max := by
    simpa [splitUnquoted] using hcount
  obtain ⟨r, s, hrs, hrsv⟩ := split_unquoted_ranges_loop_eq value delimiter t.toList hv
    t.toList.length 0 (alloc.vec.Vec.new (Usize × Usize)) false false 0#usize 0#usize []
    (by simp) (by simp) (by simp) (by simp) (by simp [alloc.vec.Vec.new]; omega)
  have h0 : (alloc.vec.Vec.new (Usize × Usize)).val = [] := rfl
  simp only [List.drop_zero, h0, List.map_nil, List.nil_append] at hrsv
  have hlen := congrArg List.length hrsv
  simp only [List.length_append, List.length_map, List.length_singleton,
    length_rangesOfPieces] at hlen
  obtain ⟨R, hR, hRv⟩ := Proofs.External.WP.exists_ok_of_spec
    (alloc.vec.Vec.push_spec r (s, Slice.len value) (by omega))
  refine ⟨R, ?_, ?_⟩
  · simp only [split_unquoted_ranges, hrs, bind_ok, uncurry_apply_pair, core.str.Str.len, hR]
  · rw [hRv, List.map_append, List.map_singleton]
    simp only [len_val_str, hv]
    rw [hrsv]
    simp [splitUnquotedRanges, splitUnquoted]

theorem utf8FirstChar?_eq_some {l : List U8} {c : Char} {m : Nat}
    (h : ExtModel.utf8FirstChar? l = some (c, m)) :
    l.take m = Proofs.External.Auth.charUtf8 c ∧ m = (Proofs.External.Auth.charUtf8 c).length := by
  unfold ExtModel.utf8FirstChar? at h
  match l, h with
  | b :: r, h =>
    simp only at h
    split at h
    · rename_i s hs
      split at h
      · rename_i c' hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hu := (Proofs.External.Utf8.strOfBytes?_eq_some_iff _ _).1 hs
        have hcu : (b :: r).take (ExtModel.utf8SeqLength b) = Proofs.External.Auth.charUtf8 c' := by
          rw [hu, transport.common.http_header.utf8_eq_flatMap, hc]; simp
        refine ⟨hcu, ?_⟩
        obtain ⟨x, t, hxt, hl⟩ := exists_cons_charUtf8_utf8SeqLength c'
        have hpos : 0 < ExtModel.utf8SeqLength b := by
          unfold ExtModel.utf8SeqLength; split_ifs <;> omega
        have hbx : b = x := by
          rw [hxt] at hcu
          obtain ⟨k, hk⟩ : ∃ k, ExtModel.utf8SeqLength b = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
          rw [hk, List.take_succ_cons] at hcu
          exact (List.cons.inj hcu).1
        rw [hbx, hl]
      · simp at h
    · simp at h

theorem char_at_cases (value : Str) (index : Usize) :
    (∃ e, transport.streamable_http_server.tower.prim.char_at value index = fail e) ∨
      ∃ c m, transport.streamable_http_server.tower.prim.char_at value index = ok (c, ExtModel.usize m) ∧
        ExtModel.utf8FirstChar? (value.val.drop index.val) = some (c, m) := by
  unfold transport.streamable_http_server.tower.prim.char_at
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · exact Or.inl ⟨_, rfl⟩
    · split
      · rename_i c m hcm
        exact Or.inr ⟨c, m, rfl, hcm⟩
      · exact Or.inl ⟨_, rfl⟩

theorem push_ok_or_fail {α : Type} (v : alloc.vec.Vec α) (x : α) :
    (∃ w, alloc.vec.Vec.push v x = ok w) ∨ ∃ e, alloc.vec.Vec.push v x = fail e := by
  unfold alloc.vec.Vec.push
  simp only
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

theorem split_unquoted_ranges_loop_fail (value : Str) (delimiter : Char)
    (hnu : ¬ ExtModel.IsUtf8 value.val) :
    ∀ n (ranges : alloc.vec.Vec (Usize × Usize)) (quoted escaped : Bool) (start index : Usize)
      (cs : List Char), value.val.length - index.val = n →
      value.val.take index.val = cs.flatMap Proofs.External.Auth.charUtf8 →
      ∃ e, split_unquoted_ranges_loop value delimiter ranges quoted escaped start index = fail e := by
  have hmax := value.property
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ranges quoted escaped start index cs hn htake
  by_cases hlt : index < Slice.len value
  · have hlt' : index.val < value.val.length := by
      rw [UScalar.lt_equiv, len_val_str] at hlt; exact hlt
    rcases char_at_cases value index with ⟨e, he⟩ | ⟨c, m, hca, hfc⟩
    · refine ⟨e, ?_⟩
      rw [split_unquoted_ranges_loop, loop]
      have hb : split_unquoted_ranges_loop.body value delimiter ranges quoted escaped start
          index = fail e := by
        simp only [split_unquoted_ranges_loop.body, core.str.Str.len, bind_ok, hlt, ite_true, he,
          bind_fail]
      simp only [hb, bind_fail]
    · obtain ⟨htk, hm⟩ := utf8FirstChar?_eq_some hfc
      have hmpos : 0 < m := by
        rw [hm]; exact List.length_pos_of_ne_nil (Proofs.External.Auth.charUtf8_ne_nil _)
      have hmle : m ≤ value.val.length - index.val := by
        have := congrArg List.length htk
        rw [List.length_take, List.length_drop, ← hm] at this; omega
      have hw := Proofs.External.Skill.usize_val (n := m) (by omega)
      obtain ⟨index1, hidx1, hidx1v⟩ : ∃ index1 : Usize,
          index + ExtModel.usize m = ok index1 ∧ index1.val = index.val + m := by
        have := Usize.add_spec (x := index) (y := ExtModel.usize m) (by rw [hw]; omega)
        obtain ⟨z, hz, hzv⟩ := Proofs.External.WP.exists_ok_of_spec this
        exact ⟨z, hz, by rw [hzv, hw]⟩
      have htake1 : value.val.take index1.val =
          (cs ++ [c]).flatMap Proofs.External.Auth.charUtf8 := by
        rw [hidx1v, List.take_add, htake, htk]; simp
      have hlt1 : value.val.length - index1.val < n := by omega
      rcases hstep : unquotedStep quoted escaped c delimiter with ⟨q', e', sp⟩
      cases sp with
      | true =>
        rcases push_ok_or_fail ranges (start, index) with ⟨r2, hr2⟩ | ⟨e, he⟩
        · obtain ⟨e, he⟩ := ih _ hlt1 r2 q' e' index1 index1 (cs ++ [c]) rfl htake1
          refine ⟨e, ?_⟩
          rw [split_unquoted_ranges_loop, loop]
          have hb : split_unquoted_ranges_loop.body value delimiter ranges quoted escaped start
              index = ok (.cont (r2, q', e', index1, index1)) := by
            simp only [split_unquoted_ranges_loop.body, core.str.Str.len, hlt, ite_true, hca,
              bind_ok, unquoted_step_eq, hstep, uncurry_apply_pair, hr2, hidx1]
          simp only [hb, bind_ok]
          rw [split_unquoted_ranges_loop] at he
          exact he
        · refine ⟨e, ?_⟩
          rw [split_unquoted_ranges_loop, loop]
          have hb : split_unquoted_ranges_loop.body value delimiter ranges quoted escaped start
              index = fail e := by
            simp only [split_unquoted_ranges_loop.body, core.str.Str.len, hlt, ite_true, hca,
              bind_ok, unquoted_step_eq, hstep, uncurry_apply_pair, he, bind_fail]
          simp only [hb, bind_fail]
      | false =>
        obtain ⟨e, he⟩ := ih _ hlt1 ranges q' e' start index1 (cs ++ [c]) rfl htake1
        refine ⟨e, ?_⟩
        rw [split_unquoted_ranges_loop, loop]
        have hb : split_unquoted_ranges_loop.body value delimiter ranges quoted escaped start
            index = ok (.cont (ranges, q', e', start, index1)) := by
          simp only [split_unquoted_ranges_loop.body, core.str.Str.len, hlt, ite_true, hca,
            bind_ok, unquoted_step_eq, hstep, uncurry_apply_pair, hidx1, Bool.false_eq_true,
            ite_false]
        simp only [hb, bind_ok]
        rw [split_unquoted_ranges_loop] at he
        exact he
  · exfalso
    have hge : value.val.length ≤ index.val := by
      rw [UScalar.lt_equiv, len_val_str] at hlt; omega
    rw [List.take_of_length_le hge] at htake
    exact hnu ⟨String.ofList cs, by rw [Proofs.External.Auth.utf8_ofList_eq_flatMap]; exact htake⟩

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::split_unquoted_ranges`**
(TR12a, patch-created)

For a UTF-8 value, the byte ranges of the pieces of `splitUnquoted` in order
(`Defs.Tower.splitUnquotedRanges`; patched lines 68–88: the `while` loop over the chars
with `prim::char_at`, patched lines 191–197, and `unquoted_step`). Premises: (U) as TR12; (N) the
number of pieces is at most `usize::MAX` (the Aeneas `Vec::push`; every Rust `&str` meets it, having
at most `isize::MAX` bytes). Placement: internal (private, patch-created). -/
@[step]
theorem split_unquoted_ranges_spec (value : Str) (delimiter : Char)
    (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_count : (splitUnquoted delimiter (textOf value.val)).length ≤ Usize.max) :
    split_unquoted_ranges value delimiter ⦃ (result : alloc.vec.Vec (Usize × Usize)) =>
      result.val.map (fun r => (r.1.val, r.2.val)) =
        splitUnquotedRanges delimiter (textOf value.val) ⦄ := by
  obtain ⟨t, ht⟩ := h_utf8
  have htext : textOf value.val = t := by rw [ht, textOf_utf8]
  rw [htext] at h_count ⊢
  obtain ⟨R, hR, hRv⟩ := split_unquoted_ranges_eq value delimiter t ht h_count
  rw [hR, WP.spec_ok]
  exact hRv

/-- **TR12a, failure off UTF-8**: for bytes that are not UTF-8 the call fails (`prim::char_at`
panics at an index that is not a char boundary or fails `undef` where no char is encoded), so (U)
is needed. A witnessing input: the byte `0xFF` (witness below). Placement: internal. -/
theorem split_unquoted_ranges_fail (value : Str) (delimiter : Char)
    (h : ¬ ExtModel.IsUtf8 value.val) :
    ∃ e, split_unquoted_ranges value delimiter = fail e := by
  obtain ⟨e, he⟩ := split_unquoted_ranges_loop_fail value delimiter h _
    (alloc.vec.Vec.new (Usize × Usize)) false false 0#usize 0#usize [] rfl (by simp)
  exact ⟨e, by simp only [split_unquoted_ranges, he, bind_fail]⟩

/-- The characters of pieces joined with the separator `d`. -/
def joinWith (d : Char) : List (List Char) → List Char
  | [] => []
  | [p] => p
  | p :: q :: r => p ++ d :: joinWith d (q :: r)

theorem splitUnquotedChars_joinWith (d : Char) :
    ∀ (q e : Bool) (cur cs : List Char),
      cur.reverse ++ cs = joinWith d (splitUnquotedChars d q e cur cs)
  | _, _, cur, [] => by simp [splitUnquotedChars, joinWith]
  | q, e, cur, c :: cs => by
    rw [splitUnquotedChars]
    rcases hstep : unquotedStep q e c d with ⟨q', e', sp⟩
    cases sp with
    | true =>
      have hcd := eq_of_unquotedStep_split hstep
      simp only
      obtain ⟨x, r, hxr⟩ := List.exists_cons_of_ne_nil (splitUnquotedChars_ne_nil d q' e' [] cs)
      have ih := splitUnquotedChars_joinWith d q' e' [] cs
      rw [hxr] at ih ⊢
      rw [joinWith, ← ih, hcd]
      simp
    | false =>
      simp only
      rw [← splitUnquotedChars_joinWith d q' e' (c :: cur) cs]
      simp

/-- `&value[x..y]` at char boundaries `x ≤ y`: the bytes between them. -/
theorem range_index_eq (value : Str) (x y : Usize) (hxy : x.val ≤ y.val)
    (hx : ExtModel.isCharBoundary value.val x.val = true)
    (hy : ExtModel.isCharBoundary value.val y.val = true) :
    ∃ S : Str, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
        { start := x, «end» := y } value = ok S ∧ S.val = (value.val.take y.val).drop x.val := by
  unfold core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  simp only [hxy, hx, hy, and_self, ite_true, bind_ok]
  exact ⟨_, rfl, Slice.from_val _ _⟩

/-- `&value[x..y]` at the byte offsets of the `k₁`-th and `k₂`-th characters. -/
theorem range_index_flatMap (value : Str) (A : List Char)
    (hv : value.val = A.flatMap Proofs.External.Auth.charUtf8) (k₁ k₂ : Nat) (hk : k₁ ≤ k₂)
    (x y : Usize) (hx : x.val = ((A.take k₁).flatMap Proofs.External.Auth.charUtf8).length)
    (hy : y.val = ((A.take k₂).flatMap Proofs.External.Auth.charUtf8).length) :
    ∃ S : Str, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
        { start := x, «end» := y } value = ok S ∧
      S.val = ((A.take k₂).drop k₁).flatMap Proofs.External.Auth.charUtf8 := by
  have hle : x.val ≤ y.val := by
    rw [hx, hy]
    have := congrArg List.length (transport.common.http_header.take_flatMap_take (A.take k₂) k₁)
    rw [List.take_take, Nat.min_eq_left hk, List.length_take] at this
    omega
  obtain ⟨S, hS, hSv⟩ := range_index_eq value x y hle
    (by rw [hv, hx]; exact transport.common.http_header.isCharBoundary_flatMap_take A k₁)
    (by rw [hv, hy]; exact transport.common.http_header.isCharBoundary_flatMap_take A k₂)
  refine ⟨S, hS, ?_⟩
  rw [hSv, hv, hy, transport.common.http_header.take_flatMap_take, hx]
  have h1 : ((A.take k₁).flatMap Proofs.External.Auth.charUtf8).length =
      (((A.take k₂).take k₁).flatMap Proofs.External.Auth.charUtf8).length := by
    rw [List.take_take, Nat.min_eq_left hk]
  rw [h1, transport.common.http_header.drop_flatMap_take]

theorem slices_mapM_eq (value : Str) (d : Char) (A : List Char)
    (hv : value.val = A.flatMap Proofs.External.Auth.charUtf8) :
    ∀ (ps : List (List Char)) (pc : List Char) (Rl : List (Usize × Usize)), ps ≠ [] →
      A = pc ++ joinWith d ps →
      Rl.map (fun r => (r.1.val, r.2.val)) =
        rangesOfPieces (byteLength (String.singleton d))
          (pc.flatMap Proofs.External.Auth.charUtf8).length (ps.map String.ofList) →
      ∃ parts : List Str, Rl.mapM (fun r =>
          core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
            { start := r.1, «end» := r.2 } value) = ok parts ∧
        parts.map (·.val) = ps.map (fun p => p.flatMap Proofs.External.Auth.charUtf8)
  | [], _, _, h, _, _ => absurd rfl h
  | p :: rest, pc, Rl, _, hA, hR => by
    have hw : byteLength (String.singleton d) = (Proofs.External.Auth.charUtf8 d).length := by
      rw [show String.singleton d = String.ofList [d] from rfl, byteLength_ofList]; simp
    cases Rl with
    | nil => simp [rangesOfPieces] at hR
    | cons r Rl' =>
      simp only [List.map_cons, rangesOfPieces, List.cons.injEq, Prod.mk.injEq,
        byteLength_ofList] at hR
      obtain ⟨⟨hr1, hr2⟩, hR'⟩ := hR
      have hpre : A.take pc.length = pc := by rw [hA, List.take_left]
      have hA2 : ∃ tl, A = pc ++ p ++ tl := by
        cases rest with
        | nil => exact ⟨[], by rw [hA]; simp [joinWith]⟩
        | cons q r' => exact ⟨d :: joinWith d (q :: r'), by rw [hA, joinWith]; simp⟩
      obtain ⟨tl, htl⟩ := hA2
      have hpre2 : A.take (pc ++ p).length = pc ++ p := by rw [htl, List.take_left]
      obtain ⟨S, hS, hSv⟩ := range_index_flatMap value A hv pc.length (pc ++ p).length
        (by simp) r.1 r.2 (by rw [hr1, hpre]) (by rw [hr2, hpre2]; simp)
      have hSv' : S.val = p.flatMap Proofs.External.Auth.charUtf8 := by
        rw [hSv, hpre2]; simp
      cases rest with
      | nil =>
        cases Rl' with
        | nil =>
          refine ⟨[S], ?_, by simp [hSv']⟩
          simp only [List.mapM_cons, List.mapM_nil, hS, bind_tc_ok, pure_tc_eq]
        | cons _ _ => simp [rangesOfPieces] at hR'
      | cons q r' =>
        have hA' : A = (pc ++ p ++ [d]) ++ joinWith d (q :: r') := by
          rw [hA, joinWith]; simp
        obtain ⟨parts, hparts, hpv⟩ := slices_mapM_eq value d A hv (q :: r') (pc ++ p ++ [d]) Rl'
          (by simp) hA' (by rw [hR', hw]; simp only [List.flatMap_append, List.length_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil])
        refine ⟨S :: parts, ?_, ?_⟩
        · simp only [List.mapM_cons, hS, hparts, bind_tc_ok, pure_tc_eq]
        · rw [List.map_cons, hpv, hSv']
          rfl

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
@[step]
theorem split_unquoted_spec (value : Str) (delimiter : Char)
    (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_fit : 16 * (splitUnquoted delimiter (textOf value.val)).length ≤ ExtModel.maxStringBytes) :
    split_unquoted value delimiter ⦃ (result : alloc.vec.into_iter.IntoIter Str) =>
      (result : alloc.vec.Vec Str).val.map (·.val) =
        (splitUnquoted delimiter (textOf value.val)).map utf8Bytes ⦄ := by
  obtain ⟨t, ht⟩ := h_utf8
  have htext : textOf value.val = t := by rw [ht, textOf_utf8]
  rw [htext] at h_fit ⊢
  have hms := Proofs.External.Utf8.maxStringBytes_le_usize_max
  have h_count : (splitUnquoted delimiter t).length ≤ Usize.max := by omega
  obtain ⟨R, hR, hRv⟩ := split_unquoted_ranges_eq value delimiter t ht h_count
  have hv : value.val = t.toList.flatMap Proofs.External.Auth.charUtf8 := by
    rw [ht, transport.common.http_header.utf8_eq_flatMap]
  have hA : t.toList = [] ++ joinWith delimiter
      (splitUnquotedChars delimiter false false [] t.toList) := by
    rw [← splitUnquotedChars_joinWith]; rfl
  obtain ⟨parts, hparts, hpv⟩ := slices_mapM_eq value delimiter t.toList hv
    (splitUnquotedChars delimiter false false [] t.toList) [] R.val
    (splitUnquotedChars_ne_nil _ _ _ _ _) hA (by rw [hRv]; rfl)
  have hplen : parts.length = (splitUnquoted delimiter t).length := by
    have := congrArg List.length hpv
    simp only [List.length_map] at this
    simp only [splitUnquoted, List.length_map, this]
  have hfit : 16 * parts.length ≤ ExtModel.maxStringBytes ∧ parts.length ≤ Usize.max := by
    rw [hplen]; exact ⟨h_fit, h_count⟩
  simp only [split_unquoted, hR, bind_ok, transport.streamable_http_server.tower.prim.slices,
    alloc.vec.Vec.deref, Slice.from_val, hparts, ExtModel.collectVec, hfit, and_self, _root_.dite_true,
    alloc.vec.IntoIteratorVec.into_iter]
  refine (WP.spec_ok _).2 ?_
  rw [alloc.vec.Vec.from_val, hpv, splitUnquoted, List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, Proofs.External.Utf8.utf8Bytes_eq_utf8,
    Proofs.External.Auth.utf8_ofList_eq_flatMap]

theorem length_splitUnquotedChars_le (d : Char) :
    ∀ (q e : Bool) (cur cs : List Char), (splitUnquotedChars d q e cur cs).length ≤ cs.length + 1
  | _, _, cur, [] => by simp [splitUnquotedChars]
  | q, e, cur, c :: cs => by
    rw [splitUnquotedChars]
    rcases unquotedStep q e c d with ⟨q', e', sp⟩
    cases sp with
    | true =>
      have := length_splitUnquotedChars_le d q' e' [] cs
      simp only [List.length_cons]; omega
    | false =>
      have := length_splitUnquotedChars_le d q' e' (c :: cur) cs
      simp only [List.length_cons]; omega

theorem length_le_length_flatMap_charUtf8 :
    ∀ cs : List Char, cs.length ≤ (cs.flatMap Proofs.External.Auth.charUtf8).length
  | [] => le_refl _
  | c :: cs => by
    have := length_le_length_flatMap_charUtf8 cs
    have hpos : 0 < (Proofs.External.Auth.charUtf8 c).length :=
      List.length_pos_of_ne_nil (Proofs.External.Auth.charUtf8_ne_nil _)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- With `usize::MAX + 1` pieces the final push of `split_unquoted_ranges` fails. -/
theorem split_unquoted_ranges_fail_of_count (value : Str) (delimiter : Char) (t : String)
    (ht : value.val = ExtModel.utf8 t) (hcount : Usize.max < (splitUnquoted delimiter t).length) :
    ∃ e, split_unquoted_ranges value delimiter = fail e := by
  have hmax := value.property
  have hv : value.val = t.toList.flatMap Proofs.External.Auth.charUtf8 := by
    rw [ht, transport.common.http_header.utf8_eq_flatMap]
  have hle := length_splitUnquotedChars_le delimiter false false [] t.toList
  have hle2 := length_le_length_flatMap_charUtf8 t.toList
  have hc : (splitUnquotedChars delimiter false false [] t.toList).length = Usize.max + 1 := by
    simp only [splitUnquoted, List.length_map] at hcount
    rw [← hv] at hle2; omega
  obtain ⟨r, s, hrs, hrsv⟩ := split_unquoted_ranges_loop_eq value delimiter t.toList hv
    t.toList.length 0 (alloc.vec.Vec.new (Usize × Usize)) false false 0#usize 0#usize []
    (by simp) (by simp) (by simp) (by simp) (by simp [hc])
  have h0 : (alloc.vec.Vec.new (Usize × Usize)).val = [] := rfl
  simp only [List.drop_zero, h0, List.map_nil, List.nil_append] at hrsv
  have hlen := congrArg List.length hrsv
  simp only [List.length_append, List.length_map, List.length_singleton,
    length_rangesOfPieces, hc] at hlen
  refine ⟨.maximumSizeExceeded, ?_⟩
  simp only [split_unquoted_ranges, hrs, bind_ok, uncurry_apply_pair, core.str.Str.len,
    Proofs.External.WP.push_eq_fail r _ (by omega)]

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
theorem split_unquoted_fail (value : Str) (delimiter : Char)
    (h_over : ExtModel.maxStringBytes < 16 * (splitUnquoted delimiter (textOf value.val)).length) :
    ∃ e, split_unquoted value delimiter = fail e := by
  by_cases hu : ExtModel.IsUtf8 value.val
  · obtain ⟨t, ht⟩ := hu
    have htext : textOf value.val = t := by rw [ht, textOf_utf8]
    rw [htext] at h_over
    by_cases h_count : (splitUnquoted delimiter t).length ≤ Usize.max
    · obtain ⟨R, hR, hRv⟩ := split_unquoted_ranges_eq value delimiter t ht h_count
      have hv : value.val = t.toList.flatMap Proofs.External.Auth.charUtf8 := by
        rw [ht, transport.common.http_header.utf8_eq_flatMap]
      have hA : t.toList = [] ++ joinWith delimiter
          (splitUnquotedChars delimiter false false [] t.toList) := by
        rw [← splitUnquotedChars_joinWith]; rfl
      obtain ⟨parts, hparts, hpv⟩ := slices_mapM_eq value delimiter t.toList hv
        (splitUnquotedChars delimiter false false [] t.toList) [] R.val
        (splitUnquotedChars_ne_nil _ _ _ _ _) hA (by rw [hRv]; rfl)
      have hplen : parts.length = (splitUnquoted delimiter t).length := by
        have := congrArg List.length hpv
        simp only [List.length_map] at this
        simp only [splitUnquoted, List.length_map, this]
      have hnfit : ¬ (16 * parts.length ≤ ExtModel.maxStringBytes ∧ parts.length ≤ Usize.max) := by
        rw [hplen]; omega
      refine ⟨.panic, ?_⟩
      simp only [split_unquoted, hR, bind_ok, transport.streamable_http_server.tower.prim.slices,
        alloc.vec.Vec.deref, Slice.from_val, hparts, ExtModel.collectVec, hnfit, _root_.dite_false,
        bind_fail]
    · obtain ⟨e, he⟩ := split_unquoted_ranges_fail_of_count value delimiter t ht (by omega)
      exact ⟨e, by simp only [split_unquoted, he, bind_fail]⟩
  · obtain ⟨e, he⟩ := split_unquoted_ranges_fail value delimiter hu
    exact ⟨e, by simp only [split_unquoted, he, bind_fail]⟩

/-- `ExtModel.sliceIterAll` with a closure that computes `p` without changing its state returns
`List.all p` (and some count of consumed elements). -/
theorem sliceIterAll_eq_ok {T F : Type} (inst : core.ops.function.FnMut F T Bool) (p : T → Bool)
    (f : F) (hp : ∀ x, inst.call_mut f x = ok (p x, f)) :
    ∀ l : List T, ∃ n, ExtModel.sliceIterAll inst l f = ok (l.all p, n)
  | [] => ⟨0, rfl⟩
  | x :: rest => by
    obtain ⟨n, hn⟩ := sliceIterAll_eq_ok inst p f hp rest
    cases hpx : p x
    · exact ⟨1, by simp [ExtModel.sliceIterAll, hp, hpx]⟩
    · exact ⟨n + 1, by simp [ExtModel.sliceIterAll, hp, hpx, hn]⟩

/-- `ExtModel.findBytes` with a one-byte needle on an empty list. -/
theorem findBytes_singleton_nil (c : U8) : ExtModel.findBytes [c] [] = none := rfl

/-- `ExtModel.findBytes` with a one-byte needle: the first position of the byte. -/
theorem findBytes_singleton_cons (c x : U8) (l : List U8) :
    ExtModel.findBytes [c] (x :: l) =
      if x = c then some 0 else (ExtModel.findBytes [c] l).map (· + 1) := by
  unfold ExtModel.findBytes
  rw [List.length_cons, List.range_succ_eq_map, List.find?_cons, List.find?_map]
  have hfun : ((fun i => [c].isPrefixOf (List.drop i (x :: l))) ∘ Nat.succ) =
      fun i => [c].isPrefixOf (List.drop i l) := by
    funext i; simp
  rw [hfun]
  by_cases h : x = c
  · subst h; simp [List.isPrefixOf]
  · have h' : [c].isPrefixOf (List.drop 0 (x :: l)) = false := by
      simp [List.isPrefixOf, Ne.symm h]
    simp only [h', h, ite_false]

/-- The fractions of at most three bytes that are all `0`. -/
theorem zero_fraction_iff (r : List U8) :
    (r.length ≤ 3 ∧ ∀ b ∈ r, b = 48#u8) ↔
      r = [] ∨ r = [48#u8] ∨ r = [48#u8, 48#u8] ∨ r = [48#u8, 48#u8, 48#u8] := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩ <;> simp

/-- The byte-level content of `quality_is_acceptable`: the split at the first `.` and the test of
the whole part and the fraction give `qualityIsAcceptable`. -/
theorem quality_bytes_eq (q w fr : List U8)
    (h : (match ExtModel.findBytes [46#u8] q with
      | none => (q, ([] : List U8))
      | some i => (q.take i, q.drop (i + 1))) = (w, fr)) :
    (if 3 < fr.length then true
      else if (fr.all fun b => decide (48 ≤ b.val ∧ b.val ≤ 57)) = true then
        if w = [48#u8] then fr.any (fun b => b != 48#u8) else true
      else true) = qualityIsAcceptable q := by
  have hz : (zeroQualities.map utf8Bytes) = [[48#u8], [48#u8, 46#u8], [48#u8, 46#u8, 48#u8],
      [48#u8, 46#u8, 48#u8, 48#u8], [48#u8, 46#u8, 48#u8, 48#u8, 48#u8]] := by
    decide +kernel
  have hE : (if 3 < fr.length then true
      else if (fr.all fun b => decide (48 ≤ b.val ∧ b.val ≤ 57)) = true then
        if w = [48#u8] then fr.any (fun b => b != 48#u8) else true
      else true) = !(decide ((fr.length ≤ 3 ∧ ∀ b ∈ fr, b = 48#u8) ∧ w = [48#u8])) := by
    by_cases hl : 3 < fr.length
    · have hl' : ¬ fr.length ≤ 3 := by omega
      simp [hl, hl']
    · have hl' : fr.length ≤ 3 := by omega
      by_cases hall : ∀ b ∈ fr, b = 48#u8
      · have hd : (fr.all fun b => decide (48 ≤ b.val ∧ b.val ≤ 57)) = true := by
          simp only [List.all_eq_true, decide_eq_true_eq]
          intro b hb; rw [hall b hb]; decide
        have ha : fr.any (fun b => b != 48#u8) = false := by
          simp only [List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not]; exact hall
        rw [ite_eq_right hl, ite_eq_left hd]
        by_cases hw : w = [48#u8]
        · simp [hl', ha, hw]; exact hall
        · simp [hw]
      · have ha : fr.any (fun b => b != 48#u8) = true := by
          simp only [List.any_eq_true, bne_iff_ne, ne_eq]
          obtain ⟨b, hb⟩ := Classical.not_forall.1 hall
          exact ⟨b, (Classical.not_imp.1 hb).1, (Classical.not_imp.1 hb).2⟩
        simp [hl, ha, hall]
  rw [hE, qualityIsAcceptable, hz]
  congr 1
  simp only [List.contains_eq_mem, decide_eq_decide, zero_fraction_iff]
  rcases q with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp only [findBytes_singleton_nil, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  · by_cases hx : x = 46#u8
    · subst hx
      simp only [findBytes_singleton_cons, findBytes_singleton_nil, ite_true, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · simp only [findBytes_singleton_cons, findBytes_singleton_nil, hx, ite_false,
        Option.map_none, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  · by_cases hx : x = 46#u8
    · subst hx
      simp only [findBytes_singleton_cons, ite_true, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    by_cases hy : y = 46#u8
    · subst hy
      simp only [findBytes_singleton_cons, hx, ite_true, ite_false, Option.map_some,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons.injEq, and_true, List.mem_cons, List.not_mem_nil,
        or_false, reduceCtorEq, and_false]
      tauto
    cases hr : ExtModel.findBytes [46#u8] r with
    | none =>
      simp only [findBytes_singleton_cons, hx, hy, hr, ite_false, Option.map_none,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hy]
    | some k =>
      simp only [findBytes_singleton_cons, hx, hy, hr, ite_false, Option.map_some,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hy]

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::quality_is_acceptable`**
(TR11)

`false` exactly for the weights `0`, `0.`, `0.0`, `0.00`, `0.000`
(`Defs.Tower.qualityIsAcceptable`; upstream lines 101–107; patched 171–177, hunk Q1:
`prim::split_once`, patched lines 240–242, and `!(whole == "0")`). No premise (the bytes are
compared as bytes).

Recorded behaviour TRSR-A6: every other text is acceptable, also a malformed or out-of-range weight
(`0.0000`, `00`, `+0`, `-0`, `0e0`, `.0`, `2`, `abc`), as the comment of lines 97–100 intends ("a
weight that fails that grammar is ignored"). Placement: internal (private; called by TR13c). -/
@[step]
theorem quality_is_acceptable_spec (quality : Str) :
    quality_is_acceptable quality ⦃ (result : Bool) =>
      result = qualityIsAcceptable quality.val ⦄ := by
  have hall := sliceIterAll_eq_ok
    transport.streamable_http_server.tower.quality_is_acceptable.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool
    (fun b => decide (48 ≤ b.val ∧ b.val ≤ 57)) () (fun x => by
      simp [transport.streamable_http_server.tower.quality_is_acceptable.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool.call_mut,
        core.num.U8.is_ascii_digit])
  have hany := Proofs.External.SliceIter.sliceIterAny_eq
    transport.streamable_http_server.tower.quality_is_acceptable.closure_1.Insts.CoreOpsFunctionFnMutTupleU8Bool
    (fun b => b != 48#u8) () (fun x => rfl)
  have hdot : ExtModel.utf8OfChar '.' = [46#u8] := by decide +kernel
  have h0 : (toStr "0").val = [48#u8] := by rw [Proofs.External.Utf8.toStr_val]; decide +kernel
  have he : (toStr "").val = [] := by rw [Proofs.External.Utf8.toStr_val]; decide +kernel
  generalize hR : qualityIsAcceptable quality.val = R
  unfold quality_is_acceptable
  obtain ⟨o, ho⟩ : ∃ o, transport.streamable_http_server.tower.prim.split_once quality '.' =
      ok o := by
    simp only [transport.streamable_http_server.tower.prim.split_once]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  rw [ho, bind_ok]
  generalize hp : core.option.Option.unwrap_or o (quality, toStr "") = p
  obtain ⟨w, fr⟩ := p
  obtain ⟨n, hn⟩ := hall fr.val
  simp only [lift, bind_ok, uncurry_apply_pair, core.str.Str.len, core.str.Str.bytes,
    core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all,
    core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.any, List.drop_zero, hn, hany,
    Str.Insts.CoreCmpPartialEqStr.eq, h0]
  have hwf : (match ExtModel.findBytes [46#u8] quality.val with
      | none => (quality.val, ([] : List U8))
      | some i => (quality.val.take i, quality.val.drop (i + 1))) = (w.val, fr.val) := by
    simp only [transport.streamable_http_server.tower.prim.split_once, hdot] at ho
    cases hf : ExtModel.findBytes [46#u8] quality.val with
    | none =>
      simp only [hf, ok.injEq] at ho
      subst ho
      simp only [core.option.Option.unwrap_or_none, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp [he]
    | some i =>
      simp only [hf, ok.injEq] at ho
      subst ho
      simp only [core.option.Option.unwrap_or_some] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp [Slice.from_val]
  have key := quality_bytes_eq quality.val w.val fr.val hwf
  rw [hR] at key
  by_cases hl : 3 < fr.val.length
  · have hl' : Slice.len fr > 3#usize := by scalar_tac
    simp only [hl', ite_true, WP.spec_ok]
    rw [← key, ite_eq_left hl]
  · have hl' : ¬ Slice.len fr > 3#usize := by scalar_tac
    rw [ite_eq_right hl] at key
    simp only [hl', ite_false]
    split_ifs at key ⊢ <;> simp_all [WP.spec_ok]


/-- `ExtModel.findBytes` with a one-byte needle that does not occur in a prefix. -/
theorem findBytes_singleton_append_of_notMem (c : U8) :
    ∀ (a l : List U8), c ∉ a →
      ExtModel.findBytes [c] (a ++ l) = (ExtModel.findBytes [c] l).map (· + a.length)
  | [], l, _ => by simp
  | x :: a, l, h => by
    have hx : x ≠ c := fun hx => h (hx ▸ List.mem_cons_self)
    rw [List.cons_append, findBytes_singleton_cons, ite_eq_right hx,
      findBytes_singleton_append_of_notMem c a l (fun hm => h (List.mem_cons_of_mem _ hm)),
      Option.map_map]
    congr 1

/-- The byte search for an ASCII delimiter in the encoding of a list of chars finds the encoding
of the first occurrence of the delimiter. -/
theorem findBytes_flatMap_charUtf8 {d : Char} {b : U8}
    (hd : Proofs.External.Auth.charUtf8 d = [b]) (hb : b.val < 128) :
    ∀ cs : List Char, ExtModel.findBytes [b] (cs.flatMap Proofs.External.Auth.charUtf8) =
      (cs.findIdx? (· == d)).map
        (fun i => ((cs.take i).flatMap Proofs.External.Auth.charUtf8).length)
  | [] => rfl
  | c :: cs => by
    rw [List.flatMap_cons, List.findIdx?_cons]
    by_cases hc : c = d
    · subst hc
      rw [hd, List.singleton_append, findBytes_singleton_cons]
      simp
    · rw [findBytes_singleton_append_of_notMem b _ _
          (Proofs.External.Auth.notMem_charUtf8_of_ne hd hb hc),
        findBytes_flatMap_charUtf8 hd hb cs]
      have : (c == d) = false := beq_eq_false_iff_ne.2 hc
      simp only [this, Option.map_map, Bool.false_eq_true, ite_false]
      congr 1
      funext i
      simp only [Function.comp_apply, List.take_succ_cons, List.flatMap_cons, List.length_append]
      omega

/-- `prim::split_once` with an ASCII delimiter on the UTF-8 bytes of a string is the char-level
split `splitOnceChar`, encoded. -/
theorem split_once_utf8 (v : Str) (t : String) (hv : v.val = ExtModel.utf8 t) {d : Char} {b : U8}
    (hd : Proofs.External.Auth.charUtf8 d = [b]) (hb : b.val < 128) :
    ∃ o, transport.streamable_http_server.tower.prim.split_once v d = ok o ∧
      o.map (fun p => (p.1.val, p.2.val)) =
        (splitOnceChar d t).map (fun p => (ExtModel.utf8 p.1, ExtModel.utf8 p.2)) := by
  have hd' : ExtModel.utf8OfChar d = [b] := hd
  have ht : ExtModel.utf8 t = t.toList.flatMap Proofs.External.Auth.charUtf8 := by
    conv_lhs => rw [← String.ofList_toList (s := t)]
    exact Proofs.External.Auth.utf8_ofList_eq_flatMap _
  have hf := findBytes_flatMap_charUtf8 hd hb t.toList
  rw [← ht, ← hv] at hf
  simp only [transport.streamable_http_server.tower.prim.split_once, hd', hf, splitOnceChar]
  cases hi : t.toList.findIdx? (· == d) with
  | none => exact ⟨none, rfl, rfl⟩
  | some i =>
    refine ⟨_, rfl, ?_⟩
    obtain ⟨hlt, hdi, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    have hdi' : t.toList[i] = d := by simpa using hdi
    have hsplit : t.toList = t.toList.take i ++ d :: t.toList.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i t.toList]
      rw [List.drop_eq_getElem_cons hlt, hdi']
    have hbytes : v.val = (t.toList.take i).flatMap Proofs.External.Auth.charUtf8 ++
        b :: (t.toList.drop (i + 1)).flatMap Proofs.External.Auth.charUtf8 := by
      rw [hv, ht]
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons, hd]
      rfl
    simp only [Option.map_some, Slice.from_val, List.length_singleton, Option.some.injEq,
      Prod.mk.injEq, Proofs.External.Auth.utf8_ofList_eq_flatMap]
    rw [hbytes]
    constructor
    · simp
    · have hdrop : ∀ (A B : List U8), List.drop (A.length + 1) (A ++ b :: B) = B := by
        intro A B
        induction A with
        | nil => rfl
        | cons x A ih => exact ih
      exact hdrop _ _

/-- A string equals `q` up to ASCII case exactly when it is `q` or `Q`. -/
theorem map_asciiLowercase_utf8_eq_q_iff (u : String) :
    (ExtModel.utf8 u).map ExtModel.asciiLowercase = (ExtModel.utf8 "q").map ExtModel.asciiLowercase ↔
      (u == "q" || u == "Q") = true := by
  have hq : (ExtModel.utf8 "q").map ExtModel.asciiLowercase = [113#u8] := by decide +kernel
  have hq1 : ExtModel.utf8 "q" = [113#u8] := by decide +kernel
  have hQ1 : ExtModel.utf8 "Q" = [81#u8] := by decide +kernel
  rw [hq]
  constructor
  · intro h
    cases hu : ExtModel.utf8 u with
    | nil => rw [hu] at h; simp at h
    | cons x xs =>
      rw [hu] at h
      simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at h
      obtain ⟨hx, rfl⟩ := h
      have hx' : x = 113#u8 ∨ x = 81#u8 := by
        unfold ExtModel.asciiLowercase at hx
        split at hx
        · right
          have := congrArg UScalar.val hx
          rw [Proofs.External.Byte.byte_val, show (113#u8 : U8).val = 113 from rfl] at this
          apply UScalar.eq_of_val_eq
          rw [show (81#u8 : U8).val = 81 from rfl]
          omega
        · left; exact hx
      rcases hx' with rfl | rfl
      · have := Proofs.External.Utf8.utf8_injective (hu.trans hq1.symm)
        simp [this]
      · have := Proofs.External.Utf8.utf8_injective (hu.trans hQ1.symm)
        simp [this]
  · intro h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> decide +kernel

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
@[step]
theorem parameter_is_acceptable_spec (parameter : Str) :
    parameter_is_acceptable parameter ⦃ (result : Bool) =>
      ExtModel.IsUtf8 parameter.val → result = parameterIsAcceptable (textOf parameter.val) ⦄ := by
  have heq : Proofs.External.Auth.charUtf8 '=' = [61#u8] := by decide +kernel
  have htw : ∀ x, ExtModel.trimWhitespace (ExtModel.utf8 x) = ExtModel.utf8 (Defs.AuthMetadata.trimUnicodeWhitespace x) :=
    fun x => Proofs.External.Auth.trimWhitespace_utf8Bytes x
  have hq : (toStr "q").val = ExtModel.utf8 "q" := Proofs.External.Utf8.toStr_val _ _
  generalize hR : parameterIsAcceptable (textOf parameter.val) = R
  generalize hU : ExtModel.IsUtf8 parameter.val = U
  unfold parameter_is_acceptable
  obtain ⟨o, ho⟩ : ∃ o, transport.streamable_http_server.tower.prim.split_once parameter '=' =
      ok o := by
    simp only [transport.streamable_http_server.tower.prim.split_once]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only [WP.spec_ok]
    intro hu
    subst hU
    obtain ⟨t, ht⟩ := hu
    obtain ⟨o', ho', hmap⟩ := split_once_utf8 parameter t ht heq (by decide)
    rw [ho] at ho'
    simp only [ok.injEq] at ho'
    subst ho'
    rw [← hR, ht, textOf_utf8, parameterIsAcceptable]
    cases hs : splitOnceChar '=' t with
    | none => rfl
    | some p => rw [hs] at hmap; simp at hmap
  | some p =>
    obtain ⟨nm, vl⟩ := p
    obtain ⟨sn, hsn, hsnv⟩ : ∃ s, transport.streamable_http_server.tower.prim.trim nm = ok s ∧
        s.val = ExtModel.trimWhitespace nm.val := ⟨_, rfl, Slice.from_val _ _⟩
    obtain ⟨sv, hsv, hsvv⟩ : ∃ s, transport.streamable_http_server.tower.prim.trim vl = ok s ∧
        s.val = ExtModel.trimWhitespace vl.val := ⟨_, rfl, Slice.from_val _ _⟩
    simp only [uncurry_apply_pair, hsn, hsv, bind_ok, core.str.Str.eq_ignore_ascii_case, hq, hsnv]
    -- the facts needed when the bytes are UTF-8
    have hfacts : U → ∃ k w : String, nm.val = ExtModel.utf8 k ∧ vl.val = ExtModel.utf8 w ∧
        R = (!(Defs.AuthMetadata.trimUnicodeWhitespace k == "q" ||
          Defs.AuthMetadata.trimUnicodeWhitespace k == "Q") ||
          qualityIsAcceptable (utf8Bytes (Defs.AuthMetadata.trimUnicodeWhitespace w))) := by
      intro hu
      subst hU
      obtain ⟨t, ht⟩ := hu
      obtain ⟨o', ho', hmap⟩ := split_once_utf8 parameter t ht heq (by decide)
      rw [ho] at ho'
      simp only [ok.injEq] at ho'
      subst ho'
      cases hs : splitOnceChar '=' t with
      | none => rw [hs] at hmap; simp at hmap
      | some kw =>
        obtain ⟨k, w⟩ := kw
        rw [hs] at hmap
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
        refine ⟨k, w, hmap.1, hmap.2, ?_⟩
        rw [← hR, ht, textOf_utf8, parameterIsAcceptable, hs]
    split_ifs with hb
    · refine WP.spec_mono (quality_is_acceptable_spec _) ?_
      intro r hr hu
      obtain ⟨k, w, hk, hw, hRkw⟩ := hfacts hu
      rw [hr, hRkw, hsvv, hw, htw]
      rw [hk, htw, decide_eq_true_eq, map_asciiLowercase_utf8_eq_q_iff] at hb
      simp [hb, Proofs.External.Utf8.utf8Bytes_eq_utf8]
    · simp only [WP.spec_ok]
      intro hu
      obtain ⟨k, w, hk, hw, hRkw⟩ := hfacts hu
      rw [hk, htw, decide_eq_true_eq, map_asciiLowercase_utf8_eq_q_iff] at hb
      simp [hRkw, hb]

theorem tower_isCharBoundary_eq (l : List U8) (i : Nat) :
    Defs.Tower.isCharBoundary l i = ExtModel.isCharBoundary l i := by
  unfold Defs.Tower.isCharBoundary ExtModel.isCharBoundary
  by_cases h0 : i = 0
  · simp [h0]
  · have h0' : (i == 0) = false := by simpa using h0
    rw [ite_eq_right h0, h0', Bool.false_or]
    by_cases hl : l.length ≤ i
    · rw [ite_eq_left hl, List.getElem?_eq_none hl]
      by_cases h : i = l.length <;> simp [h]
    · rw [ite_eq_right hl, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl

theorem isCharBoundary_take {l : List U8} {i n : Nat} (hin : i ≤ n) (hn : n ≤ l.length)
    (h : ExtModel.isCharBoundary l i = true) : ExtModel.isCharBoundary (l.take n) i = true := by
  unfold ExtModel.isCharBoundary at h ⊢
  rw [List.length_take, Nat.min_eq_left hn]
  by_cases h0 : i = 0
  · simp [h0]
  · rw [ite_eq_right h0] at h ⊢
    by_cases hni : n ≤ i
    · have hi : i = n := by omega
      subst hi
      simp
    · rw [ite_eq_right hni]
      rw [ite_eq_right (by omega)] at h
      rwa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
        ← List.getD_eq_getElem?_getD]

theorem mapM_eq_ok_getElem {α β : Type} (f : α → Result β) :
    ∀ (l : List α) (ps : List β), l.mapM f = ok ps →
      ps.length = l.length ∧ ∀ k (h1 : k < l.length) (h2 : k < ps.length), f l[k] = ok ps[k]
  | [], ps, h => by
    rw [List.mapM_nil] at h
    have h' : ([] : List β) = ps := Result.ok_injective h
    subst h'
    exact ⟨rfl, fun k h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | a :: l, ps, h => by
    rw [List.mapM_cons, bind_tc_eq] at h
    obtain ⟨b, hb, h⟩ := Proofs.External.WP.bind_eq_ok_iff.1 h
    rw [bind_tc_eq] at h
    obtain ⟨bs, hbs, h⟩ := Proofs.External.WP.bind_eq_ok_iff.1 h
    have h' : b :: bs = ps := Result.ok_injective h
    subst h'
    obtain ⟨hlen, hk⟩ := mapM_eq_ok_getElem f l bs hbs
    refine ⟨by simp [hlen], ?_⟩
    intro k h1 h2
    cases k with
    | zero => exact hb
    | succ k => exact hk k (by simpa using h1) (by simpa using h2)

theorem str_index_eq (s : Str) (r : core.ops.range.Range Usize) :
    Str.Insts.CoreOpsIndexIndex.index core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr
      s r = core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index r s := rfl

theorem vec_index_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]'h) := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxv⟩ := Proofs.External.WP.exists_ok_of_spec
    (alloc.vec.Vec.index_usize_spec v i (by simpa using h))
  rw [hx, hxv]

theorem accepted_essence_range_loop_eq (entry : Str) (parts : alloc.vec.Vec (Usize × Usize))
    (Q : List Bool) (hQ : Q.length = parts.val.length)
    (hk : ∀ k (h1 : k < parts.val.length) (h2 : k < Q.length), ∃ s : Str,
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
        { start := (parts.val[k]'h1).1, «end» := (parts.val[k]'h1).2 } entry = ok s ∧
      parameter_is_acceptable s = ok (Q[k]'h2)) :
    ∀ n (acceptable : Bool) (i : Usize), parts.val.length - i.val = n → i.val ≤ parts.val.length →
      accepted_essence_range_loop entry parts acceptable i =
        ok (acceptable && (Q.drop i.val).all id) := by
  have hmax : parts.val.length ≤ Usize.max := parts.property
  intro n
  induction n with
  | zero =>
    intro acceptable i hn hi
    have hil : i.val = parts.val.length := by omega
    rw [accepted_essence_range_loop, loop]
    have hlt : ¬ i < alloc.vec.Vec.len parts := by
      rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    have hdrop : Q.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    cases acceptable <;>
      simp [accepted_essence_range_loop.body, hlt, hdrop]
  | succ n ih =>
    intro acceptable i hn hi
    cases acceptable with
    | false =>
      rw [accepted_essence_range_loop, loop]
      simp [accepted_essence_range_loop.body]
    | true =>
      have hil : i.val < parts.val.length := by omega
      have hlt : i < alloc.vec.Vec.len parts := by
        rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; exact hil
      obtain ⟨s, hs, hps⟩ := hk i.val hil (by omega)
      obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
        have := Usize.add_spec (x := i) (y := 1#usize)
          (by rw [show (1#usize).val = 1 from rfl]; omega)
        obtain ⟨z, hz, hzv⟩ := Proofs.External.WP.exists_ok_of_spec this
        exact ⟨z, hz, by rw [hzv]; rfl⟩
      have hrec := ih (Q[i.val]'(by omega)) i1 (by omega) (by omega)
      rw [accepted_essence_range_loop, loop]
      have hb : accepted_essence_range_loop.body entry parts true i =
          ok (.cont (Q[i.val]'(by omega), i1)) := by
        rcases hpi : parts.val[i.val]'hil with ⟨a, b⟩
        rw [hpi] at hs
        simp only at hs
        simp only [accepted_essence_range_loop.body, hlt, ite_true, vec_index_eq parts i hil, hpi,
          bind_ok]
        simp [str_index_eq, hs, hps, hi1]
      simp only [hb, bind_ok]
      rw [accepted_essence_range_loop] at hrec
      have hd := List.drop_eq_getElem_cons (show i.val < Q.length by omega)
      rw [hrec, hi1v]
      simp only [Bool.true_and]
      rw [hd, List.all_cons]
      rfl

theorem length_flatMap_rdropWhile_le (p : Char → Bool) (l : List Char) :
    ((l.rdropWhile p).flatMap Proofs.External.Auth.charUtf8).length ≤
      (l.flatMap Proofs.External.Auth.charUtf8).length := by
  obtain ⟨r, hr⟩ := List.rdropWhile_prefix (p := p) (l := l)
  conv_rhs => rw [← hr]
  simp

theorem str_len_from (l : List U8) (h : l.length ≤ Usize.max) :
    (Slice.len (Slice.from l h : Str)).val = l.length := by
  have := Slice.len_val (Slice.from l h : Str)
  rw [this]
  exact congrArg List.length (Slice.from_val _ _)

theorem exists_usize_add {x y : Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzv⟩ := Proofs.External.WP.exists_ok_of_spec (Usize.add_spec h)
  exact ⟨z, hz, hzv⟩

theorem exists_usize_sub {x y : Usize} (h : y.val ≤ x.val) :
    ∃ z : Usize, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv, _⟩ := Proofs.External.WP.exists_ok_of_spec (UScalar.sub_spec (ty := .Usize) h)
  exact ⟨z, hz, hzv⟩

theorem accepted_essence_range_entry (value : Str) (start «end» : Usize)
    (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_range : start.val ≤ «end».val ∧ «end».val ≤ value.val.length)
    (h_boundary : isCharBoundary value.val start.val ∧ isCharBoundary value.val «end».val) :
    ∃ (E : Str) (e : String), core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
        { start := start, «end» := «end» } value = ok E ∧ E.val = ExtModel.utf8 e ∧
      sliceText value.val start.val «end».val = e ∧ E.val.length = «end».val - start.val := by
  obtain ⟨t, ht⟩ := h_utf8
  obtain ⟨hse, hel⟩ := h_range
  have hbS : ExtModel.isCharBoundary value.val start.val = true := by
    rw [← tower_isCharBoundary_eq]; exact h_boundary.1
  have hbE : ExtModel.isCharBoundary value.val «end».val = true := by
    rw [← tower_isCharBoundary_eq]; exact h_boundary.2
  obtain ⟨E, hE, hEv⟩ := range_index_eq value start «end» hse hbS hbE
  obtain ⟨u, hu⟩ := Proofs.External.Skill.exists_eq_utf8_take_of_isCharBoundary (t := t)
    (i := «end».val) (by rw [← ht]; exact hbE)
  have hbS' : ExtModel.isCharBoundary (ExtModel.utf8 u) start.val = true := by
    rw [← hu, ← ht]; exact isCharBoundary_take hse hel hbS
  obtain ⟨e, he⟩ := Proofs.External.Skill.exists_eq_utf8_drop_of_isCharBoundary hbS'
  have hEu : E.val = ExtModel.utf8 e := by rw [hEv, ht, hu, he]
  refine ⟨E, e, hE, hEu, ?_, ?_⟩
  · rw [sliceText, ← List.drop_take, ← hEv, hEu, textOf_utf8]
  · rw [hEv, List.length_drop, List.length_take]; omega

theorem accepted_essence_range_of_count (value : Str) (start «end» : Usize)
    (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_range : start.val ≤ «end».val ∧ «end».val ≤ value.val.length)
    (h_boundary : isCharBoundary value.val start.val ∧ isCharBoundary value.val «end».val)
    (h_count : (splitUnquoted ';' (sliceText value.val start.val «end».val)).length ≤ Usize.max) :
    accepted_essence_range value start «end» ⦃ (result : Option (Usize × Usize)) =>
      result.map (fun r => (r.1.val, r.2.val)) =
        (essenceRange (sliceText value.val start.val «end».val)).map
          (fun r => (start.val + r.1, start.val + r.2)) ⦄ := by
  obtain ⟨t, ht⟩ := h_utf8
  obtain ⟨hse, hel⟩ := h_range
  have hmaxv : value.val.length ≤ Usize.max := value.property
  have hbS : ExtModel.isCharBoundary value.val start.val = true := by
    rw [← tower_isCharBoundary_eq]; exact h_boundary.1
  have hbE : ExtModel.isCharBoundary value.val «end».val = true := by
    rw [← tower_isCharBoundary_eq]; exact h_boundary.2
  obtain ⟨E, hE, hEv⟩ := range_index_eq value start «end» hse hbS hbE
  obtain ⟨u, hu⟩ := Proofs.External.Skill.exists_eq_utf8_take_of_isCharBoundary (t := t)
    (i := «end».val) (by rw [← ht]; exact hbE)
  have hbS' : ExtModel.isCharBoundary (ExtModel.utf8 u) start.val = true := by
    rw [← hu, ← ht]; exact isCharBoundary_take hse hel hbS
  obtain ⟨e, he⟩ := Proofs.External.Skill.exists_eq_utf8_drop_of_isCharBoundary hbS'
  have hEu : E.val = ExtModel.utf8 e := by rw [hEv, ht, hu, he]
  have hslice : sliceText value.val start.val «end».val = e := by
    rw [sliceText, ← List.drop_take, ← hEv, hEu, textOf_utf8]
  rw [hslice] at h_count ⊢
  have hElen : E.val.length = «end».val - start.val := by
    rw [hEv, List.length_drop, List.length_take]; omega
  have hEB : E.val = e.toList.flatMap Proofs.External.Auth.charUtf8 := by
    rw [hEu, transport.common.http_header.utf8_eq_flatMap]
  have hcount := h_count
  obtain ⟨R, hR, hRv⟩ := split_unquoted_ranges_eq E ';' e hEu hcount
  have hA : e.toList = [] ++ joinWith ';' (splitUnquotedChars ';' false false [] e.toList) := by
    rw [← splitUnquotedChars_joinWith]; rfl
  obtain ⟨parts, hparts, hpv⟩ := slices_mapM_eq E ';' e.toList hEB
    (splitUnquotedChars ';' false false [] e.toList) [] R.val
    (splitUnquotedChars_ne_nil _ _ _ _ _) hA (by rw [hRv]; rfl)
  obtain ⟨hplen, hpk⟩ := mapM_eq_ok_getElem _ R.val parts hparts
  generalize hps : splitUnquotedChars ';' false false [] e.toList = ps at hA hpv
  have hsu : splitUnquoted ';' e = ps.map String.ofList := by rw [splitUnquoted, hps]
  rw [splitUnquotedRanges, hsu] at hRv
  obtain ⟨p0, rest, hps0⟩ := List.exists_cons_of_ne_nil
    (show ps ≠ [] from hps ▸ splitUnquotedChars_ne_nil ';' false false [] e.toList)
  subst hps0
  have hRlen : R.val.length = rest.length + 1 := by
    have := congrArg List.length hRv
    simp only [List.length_map, length_rangesOfPieces, List.length_cons] at this
    exact this
  obtain ⟨r0, R', hR'⟩ := List.exists_cons_of_ne_nil
    (show R.val ≠ [] from fun h => by rw [h] at hRlen; simp at hRlen)
  have hRv' := hRv
  rw [hR', List.map_cons, List.map_cons, rangesOfPieces] at hRv'
  simp only [List.cons.injEq, Prod.mk.injEq, byteLength_ofList, Nat.zero_add] at hRv'
  obtain ⟨⟨hr01, hr02⟩, -⟩ := hRv'
  rcases parts with _ | ⟨F, P'⟩
  · simp at hpv
  simp only [List.map_cons, List.cons.injEq] at hpv
  obtain ⟨hFv, hP'v⟩ := hpv
  have hF : core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
      { start := r0.1, «end» := r0.2 } E = ok F := by
    have := hpk 0 (by rw [hRlen]; omega) (by simp)
    simp only [hR', List.getElem_cons_zero] at this
    exact this
  -- byte facts
  have hp0le : (p0.flatMap Proofs.External.Auth.charUtf8).length ≤ «end».val - start.val := by
    have hpre : ∃ X, e.toList = p0 ++ X := by
      cases rest with
      | nil => exact ⟨[], by rw [hA]; simp [joinWith]⟩
      | cons q r' => exact ⟨';' :: joinWith ';' (q :: r'), by rw [hA, joinWith]; simp⟩
    obtain ⟨X, hX⟩ := hpre
    rw [← hElen, hEB, hX, List.flatMap_append, List.length_append]
    omega
  generalize hW : p0.takeWhile Defs.AuthMetadata.isUnicodeWhitespace = W
  generalize hD : p0.dropWhile Defs.AuthMetadata.isUnicodeWhitespace = D
  have hWD : p0 = W ++ D := by rw [← hW, ← hD, List.takeWhile_append_dropWhile]
  have hBWD : (p0.flatMap Proofs.External.Auth.charUtf8).length =
      (W.flatMap Proofs.External.Auth.charUtf8).length +
        (D.flatMap Proofs.External.Auth.charUtf8).length := by
    rw [hWD, List.flatMap_append, List.length_append]
  generalize hT : D.rdropWhile Defs.AuthMetadata.isUnicodeWhitespace = T
  have hTle : (T.flatMap Proofs.External.Auth.charUtf8).length ≤
      (D.flatMap Proofs.External.Auth.charUtf8).length := by
    rw [← hT]; exact length_flatMap_rdropWhile_le _ _
  -- the computation
  have hlenF : (Slice.len F).val = (p0.flatMap Proofs.External.Auth.charUtf8).length := by
    rw [len_val_str, hFv]
  have hdrop : ExtModel.dropEncodedPrefixes ExtModel.whitespaceUtf8 F.val.length F.val =
      D.flatMap Proofs.External.Auth.charUtf8 := by
    rw [hFv, Proofs.External.Auth.dropEncodedPrefixes_whitespaceUtf8_flatMap _ _ le_rfl, hD]
  obtain ⟨T1, hts, hT1v⟩ : ∃ T1 : Str, transport.streamable_http_server.tower.prim.trim_start F =
      ok T1 ∧ T1.val = D.flatMap Proofs.External.Auth.charUtf8 :=
    ⟨_, rfl, (Slice.from_val _ _).trans hdrop⟩
  have hlenT1 : (Slice.len T1).val = (D.flatMap Proofs.External.Auth.charUtf8).length := by
    rw [len_val_str, hT1v]
  obtain ⟨T2, hT2, hT2v⟩ := Proofs.External.WP.exists_ok_of_spec (transport.auth.prim.trim_spec F)
  have hT2B : T2.val = T.flatMap Proofs.External.Auth.charUtf8 := by
    rw [hT2v, hFv, ← Proofs.External.Auth.utf8_ofList_eq_flatMap,
      ← Proofs.External.Utf8.utf8Bytes_eq_utf8, Proofs.External.Auth.trimWhitespace_utf8Bytes,
      Proofs.External.Utf8.utf8Bytes_eq_utf8, Defs.AuthMetadata.trimUnicodeWhitespace,
      String.toList_ofList, hD, hT, Proofs.External.Auth.utf8_ofList_eq_flatMap]
  have hlenT2 : (Slice.len T2).val = (T.flatMap Proofs.External.Auth.charUtf8).length := by
    rw [len_val_str, hT2B]
  obtain ⟨I, hI, hIv⟩ := exists_usize_add (x := start) (y := r0.1) (by rw [hr01]; omega)
  obtain ⟨I3, hI3, hI3v⟩ := exists_usize_sub (x := Slice.len F) (y := Slice.len T1)
    (by rw [hlenF, hlenT1]; omega)
  obtain ⟨ES, hES, hESv⟩ := exists_usize_add (x := I) (y := I3)
    (by rw [hIv, hI3v, hlenF, hlenT1, hr01]; omega)
  obtain ⟨I5, hI5, hI5v⟩ := exists_usize_add (x := ES) (y := Slice.len T2)
    (by rw [hESv, hIv, hI3v, hlenF, hlenT1, hr01, hlenT2]; omega)
  -- the loop
  have hloop := accepted_essence_range_loop_eq E R
    ((p0 :: rest).map (fun p => parameterIsAcceptable (String.ofList p)))
    (by rw [List.length_map, hRlen]; rfl)
    (by
      intro k h1 h2
      have h3 : k < (F :: P').length := by rw [hplen]; exact h1
      refine ⟨(F :: P')[k], hpk k h1 h3, ?_⟩
      have h4 : k < (p0 :: rest).length := by simpa using h2
      have hval : ((F :: P')[k]).val =
          ((p0 :: rest)[k]'h4).flatMap Proofs.External.Auth.charUtf8 := by
        cases k with
        | zero => exact hFv
        | succ k =>
          have := List.getElem_of_eq hP'v (i := k) (by simp at h3 ⊢; omega)
          simpa using this
      obtain ⟨b, hb, hbv⟩ := Proofs.External.WP.exists_ok_of_spec
        (parameter_is_acceptable_spec ((F :: P')[k]))
      rw [hb, hbv ⟨String.ofList _, by rw [hval, Proofs.External.Auth.utf8_ofList_eq_flatMap]⟩, hval,
        ← Proofs.External.Auth.utf8_ofList_eq_flatMap, textOf_utf8]
      rw [List.getElem_map])
    _ true 1#usize rfl (by rw [hRlen]; show 1 ≤ _; omega)
  have hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × Usize)) R 0#usize =
      ok r0 := by
    rw [vec_index_eq R 0#usize (by rw [hRlen]; show 0 < _; omega)]
    simp [hR']
  obtain ⟨a, b⟩ := r0
  simp only at hr01 hr02 hF hI
  unfold accepted_essence_range
  simp only [str_index_eq, hE, bind_ok, hR, hidx0]
  simp [hF]
  simp only [hI, bind_ok, core.str.Str.len, hts, hI3, hES,
    transport.streamable_http_server.tower.prim.trim, hT2, hI5, hloop]
  simp only [core.bool.Bool.then_some, Bool.true_and]
  have hdrop1 : (List.drop (1#usize).val
      ((p0 :: rest).map (fun p => parameterIsAcceptable (String.ofList p)))).all id =
      (rest.map String.ofList).all parameterIsAcceptable := by
    show (List.drop 1 _).all id = _
    rw [List.map_cons, List.drop_one, List.tail_cons, List.all_map, List.all_map]
    rfl
  have hlw : byteLength (leadingWhitespace (String.ofList p0)) =
      (W.flatMap Proofs.External.Auth.charUtf8).length := by
    rw [leadingWhitespace, String.toList_ofList, hW, byteLength_ofList]
  have htr : byteLength (Defs.AuthMetadata.trimUnicodeWhitespace (String.ofList p0)) =
      (T.flatMap Proofs.External.Auth.charUtf8).length := by
    rw [Defs.AuthMetadata.trimUnicodeWhitespace, String.toList_ofList, hD, hT, byteLength_ofList]
  rw [hdrop1, essenceRange, hsu, List.map_cons]
  simp only
  by_cases hall : (rest.map String.ofList).all parameterIsAcceptable = true
  · rw [ite_eq_left hall, ite_eq_left hall, WP.spec_ok]
    simp only [Option.map_some, hlw, htr, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rw [hESv, hIv, hI3v, hlenF, hlenT1, hr01]; omega
    · rw [hI5v, hESv, hIv, hI3v, hlenF, hlenT1, hr01, hlenT2]; omega
  · rw [ite_eq_right hall, ite_eq_right hall, WP.spec_ok]
    rfl

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::accepted_essence_range`**
(TR13b, patch-created)

For a UTF-8 value and char boundaries `start ≤ end` (the range of one entry), the byte range of the
entry's essence shifted by `start`, `none` if the entry has an unacceptable parameter
(`Defs.Tower.essenceRange`; patched lines 141–156). Premises: (U) as TR13a; (R) `start ≤
end ≤ value.len()` and both are char boundaries (`&value[start..end]`, patched line 142, panics
otherwise); (N) the entry has fewer than `usize::MAX` bytes (the Aeneas `Vec::push`). Placement:
internal (private, patch-created). -/
@[step]
theorem accepted_essence_range_spec (value : Str) (start «end» : Usize)
    (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_range : start.val ≤ «end».val ∧ «end».val ≤ value.val.length)
    (h_boundary : isCharBoundary value.val start.val ∧ isCharBoundary value.val «end».val)
    (h_len : «end».val - start.val < Usize.max) :
    accepted_essence_range value start «end» ⦃ (result : Option (Usize × Usize)) =>
      result.map (fun r => (r.1.val, r.2.val)) =
        (essenceRange (sliceText value.val start.val «end».val)).map
          (fun r => (start.val + r.1, start.val + r.2)) ⦄ := by
  apply accepted_essence_range_of_count value start «end» h_utf8 h_range h_boundary
  obtain ⟨E, e, -, hEu, hslice, hElen⟩ :=
    accepted_essence_range_entry value start «end» h_utf8 h_range h_boundary
  rw [hslice]
  have h1 := length_splitUnquotedChars_le ';' false false [] e.toList
  have h2 := length_le_length_flatMap_charUtf8 e.toList
  rw [← transport.common.http_header.utf8_eq_flatMap, ← hEu, hElen] at h2
  simp only [splitUnquoted, List.length_map]
  omega

section
open Proofs.External.Auth (charUtf8)

theorem length_flatMap_take_le_of_le (A : List Char) {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    ((A.take k₁).flatMap charUtf8).length ≤ ((A.take k₂).flatMap charUtf8).length := by
  have := congrArg List.length (transport.common.http_header.take_flatMap_take (A.take k₂) k₁)
  rw [List.take_take, Nat.min_eq_left hk, List.length_take] at this
  omega

theorem length_flatMap_take_le (A : List Char) (k : Nat) :
    ((A.take k).flatMap charUtf8).length ≤ (A.flatMap charUtf8).length := by
  have := congrArg List.length (transport.common.http_header.take_flatMap_take A k)
  rw [List.length_take] at this
  omega

/-- Each range of `rangesOfPieces` is the byte range of its piece at some character offset. -/
theorem forall₂_rangesOfPieces (d : Char) (A : List Char) :
    ∀ (ps : List (List Char)) (pc : List Char), ps ≠ [] → A = pc ++ joinWith d ps →
      List.Forall₂ (fun (r : Nat × Nat) (p : List Char) => ∃ c, c ≤ A.length ∧
          r = (((A.take c).flatMap charUtf8).length,
            ((A.take (c + p.length)).flatMap charUtf8).length) ∧
          (A.drop c).take p.length = p)
        (rangesOfPieces (byteLength (String.singleton d)) (pc.flatMap charUtf8).length
          (ps.map String.ofList)) ps
  | [], _, h, _ => absurd rfl h
  | p :: rest, pc, _, hA => by
    have hw : byteLength (String.singleton d) = (charUtf8 d).length := by
      rw [show String.singleton d = String.ofList [d] from rfl, byteLength_ofList]; simp
    rw [List.map_cons, rangesOfPieces]
    obtain ⟨tl, htl⟩ : ∃ tl, A = pc ++ p ++ tl := by
      cases rest with
      | nil => exact ⟨[], by rw [hA]; simp [joinWith]⟩
      | cons q r' => exact ⟨d :: joinWith d (q :: r'), by rw [hA, joinWith]; simp⟩
    have h1 : A.take pc.length = pc := by rw [htl, List.append_assoc, List.take_left]
    have h2 : A.take (pc.length + p.length) = pc ++ p := by
      rw [htl, ← List.length_append, List.take_left]
    refine List.Forall₂.cons ⟨pc.length, by rw [htl]; simp, ?_, ?_⟩ ?_
    · rw [byteLength_ofList, h1, h2, List.flatMap_append, List.length_append]
    · rw [htl, List.append_assoc, List.drop_left, List.take_left]
    · cases rest with
      | nil => exact List.Forall₂.nil
      | cons q r' =>
        have hA' : A = (pc ++ p ++ [d]) ++ joinWith d (q :: r') := by
          rw [hA, joinWith]; simp
        have := forall₂_rangesOfPieces d A (q :: r') (pc ++ p ++ [d]) (by simp) hA'
        have hst : (pc.flatMap charUtf8).length + byteLength (String.ofList p) +
            byteLength (String.singleton d) = ((pc ++ p ++ [d]).flatMap charUtf8).length := by
          rw [byteLength_ofList, hw]; simp; omega
        rw [hst]
        exact this

/-- The essence range and the essence of one entry agree: both absent, or the range is that of the
trimmed first part `T`, after the leading white space `W`. -/
theorem essence_cases (p : List Char) :
    (essenceRange (String.ofList p) = none ∧ essenceOf (String.ofList p) = none) ∨
      ∃ W T, W ++ T <+: p ∧
        essenceRange (String.ofList p) =
          some ((W.flatMap charUtf8).length,
            (W.flatMap charUtf8).length + (T.flatMap charUtf8).length) ∧
        essenceOf (String.ofList p) = some (String.ofList T) := by
  have hsu : splitUnquoted ';' (String.ofList p) =
      (splitUnquotedChars ';' false false [] p).map String.ofList := by
    rw [splitUnquoted, String.toList_ofList]
  have hj := splitUnquotedChars_joinWith ';' false false [] p
  obtain ⟨q0, qs, hq⟩ := List.exists_cons_of_ne_nil (splitUnquotedChars_ne_nil ';' false false [] p)
  rw [hq] at hsu hj
  simp only [List.reverse_nil, List.nil_append] at hj
  unfold essenceRange essenceOf
  rw [hsu, List.map_cons]
  simp only
  by_cases hall : (qs.map String.ofList).all parameterIsAcceptable = true
  · right
    rw [ite_eq_left hall, ite_eq_left hall]
    refine ⟨q0.takeWhile Defs.AuthMetadata.isUnicodeWhitespace,
      (q0.dropWhile Defs.AuthMetadata.isUnicodeWhitespace).rdropWhile
        Defs.AuthMetadata.isUnicodeWhitespace, ?_, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := List.rdropWhile_prefix (p := Defs.AuthMetadata.isUnicodeWhitespace)
        (l := q0.dropWhile Defs.AuthMetadata.isUnicodeWhitespace)
      have hq0 : q0 <+: p := by
        rw [hj]
        cases qs with
        | nil => exact List.prefix_refl _
        | cons q r' => rw [joinWith]; exact List.prefix_append _ _
      refine List.IsPrefix.trans ⟨u, ?_⟩ hq0
      rw [List.append_assoc, hu, List.takeWhile_append_dropWhile]
    · rw [leadingWhitespace, String.toList_ofList, byteLength_ofList,
        Defs.AuthMetadata.trimUnicodeWhitespace, String.toList_ofList, byteLength_ofList]
    · rw [Defs.AuthMetadata.trimUnicodeWhitespace, String.toList_ofList]
  · left
    rw [ite_eq_right hall, ite_eq_right hall]
    exact ⟨rfl, rfl⟩

theorem take_length_eq_of_prefix {l p q : List Char} (hl : l.take p.length = p) (hq : q <+: p) :
    l.take q.length = q := by
  obtain ⟨u, rfl⟩ := hq
  have h := congrArg (List.take q.length) hl
  rw [List.take_take, Nat.min_eq_left (by simp), List.take_left] at h
  exact h

/-- The kept essences and their byte ranges correspond: each range is that of the essence's
characters at a character offset of the value. -/
theorem forall₂_acceptedRanges (t : String) :
    List.Forall₂ (fun (r : Nat × Nat) (ess : String) => ∃ k₁ k₂, k₁ ≤ k₂ ∧
        r = (((t.toList.take k₁).flatMap charUtf8).length,
          ((t.toList.take k₂).flatMap charUtf8).length) ∧
        (t.toList.take k₂).drop k₁ = ess.toList)
      (acceptedRanges t) (acceptedEssences t) := by
  have hA : t.toList = [] ++ joinWith ',' (splitUnquotedChars ',' false false [] t.toList) := by
    rw [← splitUnquotedChars_joinWith]; rfl
  have hF := forall₂_rangesOfPieces ',' t.toList _ [] (splitUnquotedChars_ne_nil _ _ _ _ _) hA
  unfold acceptedRanges acceptedEssences splitUnquotedRanges splitUnquoted
  simp only [List.flatMap_nil, List.length_nil] at hF
  generalize rangesOfPieces (byteLength (String.singleton ',')) 0
    ((splitUnquotedChars ',' false false [] t.toList).map String.ofList) = rs at hF ⊢
  generalize splitUnquotedChars ',' false false [] t.toList = ps at hF ⊢
  induction hF with
  | nil => exact List.Forall₂.nil
  | @cons r p rs ps hrp _ ih =>
    rw [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.filterMap_cons]
    obtain ⟨c, hc, hr, hp⟩ := hrp
    rcases essence_cases p with ⟨hn1, hn2⟩ | ⟨W, T, hWT, hs1, hs2⟩
    · simp only [hn1, hn2, Option.map_none]
      exact ih
    · simp only [hs1, hs2, Option.map_some]
      refine List.Forall₂.cons ⟨c + W.length, c + (W ++ T).length, by simp, ?_, ?_⟩ ih
      · have hW := take_length_eq_of_prefix hp (List.IsPrefix.trans (List.prefix_append W T) hWT)
        have hWT' := take_length_eq_of_prefix hp hWT
        rw [hr, Prod.mk.injEq]
        constructor
        · rw [List.take_add (l := t.toList) (i := c) (j := W.length), hW, List.flatMap_append,
            List.length_append]
        · rw [List.take_add (l := t.toList) (i := c) (j := (W ++ T).length), hWT',
            List.flatMap_append, List.length_append, List.flatMap_append, List.length_append]
      · have hWT' := take_length_eq_of_prefix hp hWT
        rw [List.take_add (l := t.toList) (i := c) (j := (W ++ T).length), hWT',
          String.toList_ofList]
        have hlen : (t.toList.take c).length = c := by simp [hc]
        have h := List.drop_length_add_append (l₁ := t.toList.take c) (l₂ := W ++ T) W.length
        rw [hlen] at h
        rw [h, List.drop_left]

end

theorem push_accepted_essences_loop_eq (value_index : Usize) (value : Str)
    (entries : alloc.vec.Vec (Usize × Usize)) (G : List (Option (Nat × Nat)))
    (hG : G.length = entries.val.length)
    (hk : ∀ k (h1 : k < entries.val.length) (h2 : k < G.length), ∃ o,
      accepted_essence_range value (entries.val[k]'h1).1 (entries.val[k]'h1).2 = ok o ∧
        o.map (fun r => (r.1.val, r.2.val)) = G[k]'h2) :
    ∀ n (essences : alloc.vec.Vec (Usize × Usize × Usize)) (i : Usize),
      entries.val.length - i.val = n → i.val ≤ entries.val.length →
      essences.val.length + ((G.drop i.val).filterMap id).length ≤ Usize.max →
      ∃ r : alloc.vec.Vec (Usize × Usize × Usize),
        push_accepted_essences_loop essences value_index value entries i = ok r ∧
        r.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) =
          essences.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) ++
            ((G.drop i.val).filterMap id).map (fun r => (value_index.val, r.1, r.2)) := by
  have hmax : entries.val.length ≤ Usize.max := entries.property
  intro n
  induction n with
  | zero =>
    intro essences i hn hi _
    have hlt : ¬ i < alloc.vec.Vec.len entries := by
      rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    have hdrop : G.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨essences, ?_, by simp [hdrop]⟩
    rw [push_accepted_essences_loop, loop]
    simp [push_accepted_essences_loop.body, hlt]
  | succ n ih =>
    intro essences i hn hi hcount
    have hil : i.val < entries.val.length := by omega
    have hlt : i < alloc.vec.Vec.len entries := by
      rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; exact hil
    have hGi : i.val < G.length := by omega
    have hd : G.drop i.val = G[i.val] :: G.drop (i.val + 1) := List.drop_eq_getElem_cons hGi
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
      have := Usize.add_spec (x := i) (y := 1#usize)
        (by rw [show (1#usize).val = 1 from rfl]; omega)
      obtain ⟨z, hz, hzv⟩ := Proofs.External.WP.exists_ok_of_spec this
      exact ⟨z, hz, by rw [hzv]; rfl⟩
    obtain ⟨o, ho, hov⟩ := hk i.val hil hGi
    rcases hpi : entries.val[i.val]'hil with ⟨a, b⟩
    rw [hpi] at ho
    simp only at ho
    rw [hd] at hcount ⊢
    cases o with
    | none =>
      rw [← hov] at hcount ⊢
      simp only [Option.map_none, List.filterMap_cons, id] at hcount ⊢
      obtain ⟨r, hr, hrv⟩ := ih essences i1 (by omega) (by omega) (by rw [hi1v]; exact hcount)
      refine ⟨r, ?_, by rw [hrv, hi1v]; rfl⟩
      rw [push_accepted_essences_loop, loop]
      have hb : push_accepted_essences_loop.body value_index value entries essences i =
          ok (.cont (essences, i1)) := by
        simp only [push_accepted_essences_loop.body, hlt, ite_true, vec_index_eq entries i hil, hpi,
          bind_ok]
        simp [ho, hi1]
      simp only [hb, bind_ok]
      rw [push_accepted_essences_loop] at hr
      exact hr
    | some p =>
      obtain ⟨s, e⟩ := p
      rw [← hov] at hcount ⊢
      simp only [Option.map_some, List.filterMap_cons, id, List.length_cons] at hcount ⊢
      obtain ⟨w, hw, hwv⟩ := Proofs.External.WP.exists_ok_of_spec
        (alloc.vec.Vec.push_spec essences (value_index, s, e) (by omega))
      obtain ⟨r, hr, hrv⟩ := ih w i1 (by omega) (by omega)
        (by rw [hi1v, hwv, List.length_append]; simp; omega)
      refine ⟨r, ?_, ?_⟩
      · rw [push_accepted_essences_loop, loop]
        have hb : push_accepted_essences_loop.body value_index value entries essences i =
            ok (.cont (w, i1)) := by
          simp only [push_accepted_essences_loop.body, hlt, ite_true, vec_index_eq entries i hil,
            hpi, bind_ok]
          simp [ho, hi1, hw]
        simp only [hb, bind_ok]
        rw [push_accepted_essences_loop] at hr
        exact hr
      · rw [hrv, hwv, hi1v]
        simp

/-- **Spec theorem for `rmcp::transport::streamable_http_server::tower::push_accepted_essences`**
(TR13a, patch-created)

For a UTF-8 value, `essences` followed by `(value_index, start, end)` for the byte range of each
kept essence of the value, in order (`Defs.Tower.acceptedRanges`; patched lines 125–139).
Premises: (U) `ExtModel.IsUtf8 value.val` (a `&str` argument); (N) the value has fewer than
`usize::MAX` bytes and the result has at most `usize::MAX` triples (the Aeneas `Vec::push`).
Placement: internal (private, patch-created). -/
@[step]
theorem push_accepted_essences_spec (essences : alloc.vec.Vec (Usize × Usize × Usize))
    (value_index : Usize) (value : Str) (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_len : value.val.length < Usize.max)
    (h_count : essences.val.length + (acceptedRanges (textOf value.val)).length ≤ Usize.max) :
    push_accepted_essences essences value_index value ⦃
      (result : alloc.vec.Vec (Usize × Usize × Usize)) =>
      result.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) =
        essences.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) ++
          (acceptedRanges (textOf value.val)).map (fun r => (value_index.val, r.1, r.2)) ⦄ := by
  obtain ⟨t, ht⟩ := h_utf8
  have htext : textOf value.val = t := by rw [ht, textOf_utf8]
  rw [htext] at h_count ⊢
  have hv : value.val = t.toList.flatMap Proofs.External.Auth.charUtf8 := by
    rw [ht, transport.common.http_header.utf8_eq_flatMap]
  generalize hps : splitUnquotedChars ',' false false [] t.toList = ps
  have hsu : splitUnquoted ',' t = ps.map String.ofList := by rw [splitUnquoted, hps]
  have hcount : (splitUnquoted ',' t).length ≤ Usize.max := by
    have h1 := length_splitUnquotedChars_le ',' false false [] t.toList
    have h2 := length_le_length_flatMap_charUtf8 t.toList
    rw [← hv] at h2
    simp only [splitUnquoted, List.length_map]
    omega
  obtain ⟨R, hR, hRv⟩ := split_unquoted_ranges_eq value ',' t ht hcount
  have hA : t.toList = [] ++ joinWith ',' ps := by
    rw [← hps, ← splitUnquotedChars_joinWith]; rfl
  have hne : ps ≠ [] := hps ▸ splitUnquotedChars_ne_nil _ _ _ _ _
  have hF := forall₂_rangesOfPieces ',' t.toList ps [] hne hA
  simp only [List.flatMap_nil, List.length_nil] at hF
  have hsr : splitUnquotedRanges ',' t =
      rangesOfPieces (byteLength (String.singleton ',')) 0 (ps.map String.ofList) := by
    rw [splitUnquotedRanges, hsu]
  rw [hsr] at hRv
  have hlen := hF.length_eq
  have hRlen : R.val.length = ps.length := by
    rw [← hlen, ← hRv, List.length_map]
  let g : (Nat × Nat) × String → Option (Nat × Nat) :=
    fun (r, entry) => (essenceRange entry).map (fun (a, b) => (r.1 + a, r.1 + b))
  have hacc : acceptedRanges t =
      (((rangesOfPieces (byteLength (String.singleton ',')) 0 (ps.map String.ofList)).zip
        (ps.map String.ofList)).map g).filterMap id := by
    rw [List.filterMap_map, acceptedRanges, hsr, hsu]
    rfl
  rw [hacc] at h_count ⊢
  generalize hrs : rangesOfPieces (byteLength (String.singleton ',')) 0 (ps.map String.ofList) = rs
    at hRv hF hlen hacc h_count ⊢
  have hG : ((rs.zip (ps.map String.ofList)).map g).length = R.val.length := by
    simp [hRlen, hlen]
  have hk : ∀ k (h1 : k < R.val.length) (h2 : k < ((rs.zip (ps.map String.ofList)).map g).length),
      ∃ o, accepted_essence_range value (R.val[k]'h1).1 (R.val[k]'h1).2 = ok o ∧
        o.map (fun r => (r.1.val, r.2.val)) = ((rs.zip (ps.map String.ofList)).map g)[k]'h2 := by
    intro k h1 h2
    have hkp : k < ps.length := by omega
    have hkr : k < rs.length := by omega
    obtain ⟨c, hc, hrk, hpk⟩ := hF.get hkr hkp
    simp only [List.get_eq_getElem] at hrk hpk
    have hRk : ((R.val[k]'h1).1.val, (R.val[k]'h1).2.val) = rs[k] := by
      have := List.getElem_of_eq hRv (i := k) (by simpa using h1)
      simpa using this
    rw [hrk, Prod.mk.injEq] at hRk
    obtain ⟨ha, hb⟩ := hRk
    have hab := length_flatMap_take_le_of_le t.toList (Nat.le_add_right c (ps[k]).length)
    have hbl := length_flatMap_take_le t.toList (c + (ps[k]).length)
    rw [← hv] at hbl
    have hmaxv : value.val.length ≤ Usize.max := value.property
    have hba : isCharBoundary value.val (R.val[k]'h1).1.val = true := by
      rw [tower_isCharBoundary_eq, hv, ha]
      exact transport.common.http_header.isCharBoundary_flatMap_take _ _
    have hbb : isCharBoundary value.val (R.val[k]'h1).2.val = true := by
      rw [tower_isCharBoundary_eq, hv, hb]
      exact transport.common.http_header.isCharBoundary_flatMap_take _ _
    obtain ⟨o, ho, hov⟩ := Proofs.External.WP.exists_ok_of_spec
      (accepted_essence_range_spec value (R.val[k]'h1).1 (R.val[k]'h1).2 ⟨t, ht⟩
        ⟨by rw [ha, hb]; exact hab, by rw [hb]; exact hbl⟩ ⟨hba, hbb⟩ (by omega))
    refine ⟨o, ho, ?_⟩
    rw [hov]
    have hslice : sliceText value.val (R.val[k]'h1).1.val (R.val[k]'h1).2.val =
        String.ofList ps[k] := by
      have h2 : t.toList.take (c + (ps[k]).length) = t.toList.take c ++ ps[k] := by
        rw [List.take_add, hpk]
      have h3 : t.toList.drop c = ps[k] ++ (t.toList.drop c).drop (ps[k]).length := by
        conv_lhs => rw [← List.take_append_drop (ps[k]).length (t.toList.drop c)]
        rw [hpk]
      rw [sliceText, ha, hb, hv, transport.common.http_header.drop_flatMap_take, h2, h3,
        List.flatMap_append, List.flatMap_append, List.length_append]
      rw [Nat.add_sub_cancel_left, List.take_left, ← Proofs.External.Auth.utf8_ofList_eq_flatMap,
        textOf_utf8]
    rw [hslice, ha]
    simp only [List.getElem_map, List.getElem_zip, g]
    rw [hrk]
  obtain ⟨r, hr, hrv⟩ := push_accepted_essences_loop_eq value_index value R _ hG hk _ essences
    0#usize rfl (Nat.zero_le _) (by simpa using h_count)
  simp only [push_accepted_essences, hR, bind_ok, hr, WP.spec_ok]
  simpa using hrv

/-- The text of the `j`-th `Accept` value, if it is valid header text (`prim::accept_value`). -/
def acceptText? (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (j : Nat) :
    Option Str :=
  match (ExtModel.acceptValues headers)[j]? with
  | some v => ExtModel.headerValueText? v
  | none => none

/-- The essence ranges of the `j`-th `Accept` value, tagged with `j`. -/
def acceptTriples (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (j : Nat) :
    List (Nat × Nat × Nat) :=
  match acceptText? headers j with
  | some s => (acceptedRanges (textOf s.val)).map (fun r => (j, r.1, r.2))
  | none => []

/-- The essences of the `j`-th `Accept` value. -/
def acceptEssences (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (j : Nat) :
    List String :=
  match acceptText? headers j with
  | some s => acceptedEssences (textOf s.val)
  | none => []

theorem accept_value_eq (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (i : Usize) :
    transport.streamable_http_server.tower.prim.accept_value headers i =
      ok (acceptText? headers i.val) := by
  unfold transport.streamable_http_server.tower.prim.accept_value acceptText?
  cases (ExtModel.acceptValues headers)[i.val]? <;> rfl

theorem utf8_of_headerValueText? {v : http.header.value.HeaderValue} {s : Str}
    (h : ExtModel.headerValueText? v = some s) : s.val = ExtModel.utf8 (textOf s.val) := by
  unfold ExtModel.headerValueText? at h
  split at h
  · rename_i hv
    obtain rfl := Option.some.inj h
    have hasc : ∀ b ∈ v.inner.data.val, b.val < 128 := by
      intro b hb
      have := List.all_eq_true.1 hv b hb
      simp only [ExtModel.isValidHeaderAscii, decide_eq_true_eq] at this
      omega
    have := Proofs.External.Utf8.utf8_ofList_ascii _ hasc
    rw [← this, textOf_utf8]
  · cases h

theorem utf8_of_acceptText? {headers : http.header.map.HeaderMap http.header.value.HeaderValue}
    {j : Nat} {s : Str} (h : acceptText? headers j = some s) :
    s.val = ExtModel.utf8 (textOf s.val) := by
  unfold acceptText? at h
  split at h
  · exact utf8_of_headerValueText? h
  · cases h

theorem flatMap_range_getElem? {α β : Type} (h : α → List β) :
    ∀ V : List α, (List.range V.length).flatMap (fun j =>
      match V[j]? with
      | some v => h v
      | none => []) = V.flatMap h
  | [] => rfl
  | a :: V => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]
    congr 1
    exact flatMap_range_getElem? h V

theorem flatMap_acceptEssences (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    (List.range (ExtModel.acceptValues headers).length).flatMap (acceptEssences headers) =
      acceptedMediaTypes (acceptTexts headers) := by
  have h1 : (List.range (ExtModel.acceptValues headers).length).flatMap (acceptEssences headers) =
      (ExtModel.acceptValues headers).flatMap (fun v =>
        match ExtModel.headerValueText? v with
        | some s => acceptedEssences (textOf s.val)
        | none => []) := by
    refine Eq.trans (congrArg (fun f => List.flatMap f (List.range _)) (funext fun j => ?_))
      (flatMap_range_getElem? _ _)
    unfold acceptEssences acceptText?
    cases (ExtModel.acceptValues headers)[j]? <;> rfl
  have hn : ExtModel.acceptName = utf8Bytes "accept" := rfl
  have hb : ExtModel.isValidHeaderAscii = isValidHeaderByte := rfl
  rw [h1, acceptedMediaTypes, acceptTexts, ExtModel.acceptValues, hn]
  simp only [ExtModel.headerValueText?, hb]
  generalize headers.entries = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.filter_cons, List.filterMap_cons]
    by_cases ha : e.1.text.val = utf8Bytes "accept"
    · by_cases hv : e.2.inner.data.val.all isValidHeaderByte = true
      · simp only [ha, hv, decide_true, ite_true, List.map_cons, List.flatMap_cons, and_self, ih]
      · simp only [ha, hv, decide_true, ite_true, ite_false, List.map_cons, List.flatMap_cons,
          and_false, ih, List.nil_append, Bool.false_eq_true]
    · simp only [ha, decide_false, Bool.false_eq_true, ite_false, false_and, ih]

theorem mem_acceptTexts {headers : http.header.map.HeaderMap http.header.value.HeaderValue}
    {j : Nat} {s : Str} (h : acceptText? headers j = some s) :
    textOf s.val ∈ acceptTexts headers := by
  unfold acceptText? at h
  split at h
  · rename_i v hv
    have hmem : v ∈ ExtModel.acceptValues headers := List.mem_of_getElem? hv
    unfold ExtModel.headerValueText? at h
    split at h
    · rename_i hval
      obtain rfl := Option.some.inj h
      rw [ExtModel.acceptValues, List.mem_map] at hmem
      obtain ⟨e, he, rfl⟩ := hmem
      rw [List.mem_filter] at he
      rw [acceptTexts, List.mem_filterMap]
      refine ⟨e, he.1, ?_⟩
      have ha : e.1.text.val = utf8Bytes "accept" := of_decide_eq_true he.2
      have hv' : e.2.inner.data.val.all isValidHeaderByte = true := hval
      simp [ha, hv']
    · cases h
  · cases h

theorem accepted_media_types_loop_eq
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (count : Usize)
    (hlenT : ∀ j s, acceptText? headers j = some s → s.val.length < Usize.max) :
    ∀ m (essences : alloc.vec.Vec (Usize × Usize × Usize)) (i : Usize),
      count.val - i.val = m → i.val ≤ count.val →
      essences.val.length +
          ((List.range' i.val (count.val - i.val)).flatMap (acceptTriples headers)).length ≤
        Usize.max →
      ∃ r : alloc.vec.Vec (Usize × Usize × Usize),
        accepted_media_types_loop headers count essences i = ok r ∧
        r.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) =
          essences.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) ++
            (List.range' i.val (count.val - i.val)).flatMap (acceptTriples headers) := by
  have hcmax : count.val ≤ Usize.max := by scalar_tac
  intro m
  induction m with
  | zero =>
    intro essences i hm hi _
    have hlt : ¬ i < count := by rw [UScalar.lt_equiv]; omega
    have hz : count.val - i.val = 0 := hm
    refine ⟨essences, ?_, by simp [hz]⟩
    rw [accepted_media_types_loop, loop]
    simp [accepted_media_types_loop.body, hlt]
  | succ m ih =>
    intro essences i hm hi hcount
    have hlt : i < count := by rw [UScalar.lt_equiv]; omega
    have hr : List.range' i.val (count.val - i.val) =
        i.val :: List.range' (i.val + 1) (count.val - (i.val + 1)) := by
      rw [hm, List.range'_succ]
      congr 2
      omega
    rw [hr, List.flatMap_cons] at hcount ⊢
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
      have := Usize.add_spec (x := i) (y := 1#usize)
        (by rw [show (1#usize).val = 1 from rfl]; omega)
      obtain ⟨z, hz, hzv⟩ := Proofs.External.WP.exists_ok_of_spec this
      exact ⟨z, hz, by rw [hzv]; rfl⟩
    cases ht : acceptText? headers i.val with
    | none =>
      have htr : acceptTriples headers i.val = [] := by rw [acceptTriples, ht]
      rw [htr, List.nil_append] at hcount ⊢
      obtain ⟨r, hr, hrv⟩ := ih essences i1 (by omega) (by omega) (by rw [hi1v]; exact hcount)
      refine ⟨r, ?_, by rw [hrv, hi1v]⟩
      rw [accepted_media_types_loop, loop]
      have hb : accepted_media_types_loop.body headers count essences i =
          ok (.cont (essences, i1)) := by
        simp only [accepted_media_types_loop.body, hlt, ite_true, accept_value_eq, ht, bind_ok, hi1]
      simp only [hb, bind_ok]
      rw [accepted_media_types_loop] at hr
      exact hr
    | some s =>
      have htr : acceptTriples headers i.val =
          (acceptedRanges (textOf s.val)).map (fun r => (i.val, r.1, r.2)) := by
        rw [acceptTriples, ht]
      rw [htr] at hcount ⊢
      simp only [List.length_append, List.length_map] at hcount
      obtain ⟨w, hw, hwv⟩ := Proofs.External.WP.exists_ok_of_spec
        (push_accepted_essences_spec essences i s ⟨textOf s.val, utf8_of_acceptText? ht⟩
          (hlenT _ _ ht) (by omega))
      obtain ⟨r, hr, hrv⟩ := ih w i1 (by omega) (by omega)
        (by
          have hl := congrArg List.length hwv
          simp only [List.length_map, List.length_append] at hl
          rw [hi1v, hl]; omega)
      refine ⟨r, ?_, ?_⟩
      · rw [accepted_media_types_loop, loop]
        have hb : accepted_media_types_loop.body headers count essences i =
            ok (.cont (w, i1)) := by
          simp only [accepted_media_types_loop.body, hlt, ite_true, accept_value_eq, ht, bind_ok,
            hw, hi1]
        simp only [hb, bind_ok]
        rw [accepted_media_types_loop] at hr
        exact hr
      · rw [hrv, hwv, hi1v, List.append_assoc]

/-- The tagged range of a kept essence and the essence: the range slices the essence out of the
text of the tagged `Accept` value. -/
def EssenceSlice (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (x : Nat × Nat × Nat) (ess : String) : Prop :=
  ∃ s, acceptText? headers x.1 = some s ∧ ∃ k₁ k₂, k₁ ≤ k₂ ∧
    (x.2.1, x.2.2) = ((((textOf s.val).toList.take k₁).flatMap Proofs.External.Auth.charUtf8).length,
      (((textOf s.val).toList.take k₂).flatMap Proofs.External.Auth.charUtf8).length) ∧
    ((textOf s.val).toList.take k₂).drop k₁ = ess.toList

theorem forall₂_acceptTriples (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    ∀ L : List Nat, List.Forall₂ (EssenceSlice headers)
      (L.flatMap (acceptTriples headers)) (L.flatMap (acceptEssences headers))
  | [] => List.Forall₂.nil
  | j :: L => by
    rw [List.flatMap_cons, List.flatMap_cons]
    refine List.rel_append ?_ (forall₂_acceptTriples headers L)
    unfold acceptTriples acceptEssences
    cases ht : acceptText? headers j with
    | none => exact List.Forall₂.nil
    | some s =>
      simp only
      rw [List.forall₂_map_left_iff]
      refine (forall₂_acceptedRanges (textOf s.val)).imp ?_
      intro r ess ⟨k₁, k₂, hk, hr, hd⟩
      exact ⟨s, ht, k₁, k₂, hk, hr, hd⟩

theorem mapM_eq_ok_of_forall₂ {α : Type} (f : α → Result Str) :
    ∀ (xs : List α) (es : List String),
      List.Forall₂ (fun x ess => ∃ S : Str, f x = ok S ∧ S.val = utf8Bytes ess) xs es →
      ∃ parts : List Str, xs.mapM f = ok parts ∧ parts.map (·.val) = es.map utf8Bytes
  | [], [], _ => ⟨[], rfl, rfl⟩
  | x :: xs, e :: es, List.Forall₂.cons ⟨S, hS, hSv⟩ h => by
    obtain ⟨parts, hp, hpv⟩ := mapM_eq_ok_of_forall₂ f xs es h
    refine ⟨S :: parts, ?_, ?_⟩
    · simp only [List.mapM_cons, hS, hp, bind_tc_ok, pure_tc_eq]
    · rw [List.map_cons, List.map_cons, hSv, hpv]

theorem essence_slice_eq (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (x : Usize × Usize × Usize) (ess : String)
    (h : EssenceSlice headers (x.1.val, x.2.1.val, x.2.2.val) ess) :
    ∃ S : Str, (do
        let v ← transport.streamable_http_server.tower.prim.accept_value headers x.1
        match v with
        | some text =>
          core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
            { start := x.2.1, «end» := x.2.2 } text
        | none => fail .panic) = ok S ∧ S.val = utf8Bytes ess := by
  obtain ⟨s, hs, k₁, k₂, hk, hr, hd⟩ := h
  simp only [Prod.mk.injEq] at hr
  have hv : s.val = (textOf s.val).toList.flatMap Proofs.External.Auth.charUtf8 := by
    conv_lhs => rw [utf8_of_acceptText? hs]
    rw [transport.common.http_header.utf8_eq_flatMap]
  obtain ⟨S, hS, hSv⟩ := range_index_flatMap s (textOf s.val).toList hv k₁ k₂ hk x.2.1 x.2.2
    hr.1 hr.2
  refine ⟨S, ?_, ?_⟩
  · rw [accept_value_eq, bind_ok, hs]
    exact hS
  · rw [hSv, hd, Proofs.External.Utf8.utf8Bytes_eq_utf8,
      transport.common.http_header.utf8_eq_flatMap]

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
@[step]
theorem accepted_media_types_spec
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (h_fit : AcceptFits headers) :
    accepted_media_types headers ⦃ (result : alloc.vec.into_iter.IntoIter Str) =>
      (result : alloc.vec.Vec Str).val.map (·.val) =
        (acceptedMediaTypes (acceptTexts headers)).map utf8Bytes ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h_fit
  have hms := Proofs.External.Utf8.maxStringBytes_le_usize_max
  have hn : (ExtModel.acceptValues headers).length ≤ Usize.max := by
    rw [ExtModel.acceptValues, List.length_map]; exact h3
  have hcount := Proofs.External.Skill.usize_val hn
  have hlenT : ∀ j s, acceptText? headers j = some s → s.val.length < Usize.max := by
    intro j s hs
    have := h2 _ (mem_acceptTexts hs)
    rwa [byteLength, Proofs.External.Utf8.utf8Bytes_eq_utf8, ← utf8_of_acceptText? hs] at this
  have hF := forall₂_acceptTriples headers (List.range (ExtModel.acceptValues headers).length)
  rw [flatMap_acceptEssences] at hF
  have htot := hF.length_eq
  obtain ⟨r, hr, hrv⟩ := accepted_media_types_loop_eq headers
    (ExtModel.usize (ExtModel.acceptValues headers).length) hlenT _
    (alloc.vec.Vec.new (Usize × Usize × Usize)) 0#usize rfl (Nat.zero_le _)
    (by
      rw [hcount, show (0#usize).val = 0 from rfl, Nat.sub_zero, ← List.range_eq_range', htot]
      simp; omega)
  rw [hcount, show (0#usize).val = 0 from rfl, Nat.sub_zero, ← List.range_eq_range'] at hrv
  simp only [Proofs.External.WP.vec_new_val, List.map_nil, List.nil_append] at hrv
  rw [← hrv, List.forall₂_map_left_iff] at hF
  obtain ⟨parts, hparts, hpv⟩ := mapM_eq_ok_of_forall₂ _ r.val _
    (hF.imp fun x ess h => essence_slice_eq headers x ess h)
  have hplen : parts.length = (acceptedMediaTypes (acceptTexts headers)).length := by
    have := congrArg List.length hpv
    simpa using this
  have hfit : 16 * parts.length ≤ ExtModel.maxStringBytes ∧ parts.length ≤ Usize.max := by
    rw [hplen]; exact ⟨h1, by omega⟩
  simp only [accepted_media_types, transport.streamable_http_server.tower.prim.accept_count,
    bind_ok, hr, alloc.vec.Vec.deref, transport.streamable_http_server.tower.prim.essence_slices,
    Slice.from_val, alloc.vec.IntoIteratorVec.into_iter]
  erw [hparts]
  simp only [bind_ok, ExtModel.collectVec, hfit, and_self, _root_.dite_true]
  refine (WP.spec_ok _).2 ?_
  rw [alloc.vec.Vec.from_val, hpv]

/-- A computation that fails or returns a value satisfying `P`. -/
def OkOr {α : Type} (P : α → Prop) (x : Result α) : Prop :=
  (∃ e, x = fail e) ∨ ∃ a, x = ok a ∧ P a

theorem OkOr.imp {α : Type} {P Q : α → Prop} {x : Result α} (h : ∀ a, P a → Q a) (hx : OkOr P x) :
    OkOr Q x := by
  rcases hx with ⟨e, he⟩ | ⟨a, ha, hp⟩
  · exact Or.inl ⟨e, he⟩
  · exact Or.inr ⟨a, ha, h a hp⟩


theorem accepted_essence_range_okOr (value : Str) (start «end» : Usize)
    (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_range : start.val ≤ «end».val ∧ «end».val ≤ value.val.length)
    (h_boundary : isCharBoundary value.val start.val ∧ isCharBoundary value.val «end».val) :
    OkOr (fun (o : Option (Usize × Usize)) => o.map (fun r => (r.1.val, r.2.val)) =
        (essenceRange (sliceText value.val start.val «end».val)).map
          (fun r => (start.val + r.1, start.val + r.2)))
      (accepted_essence_range value start «end») := by
  by_cases hc : (splitUnquoted ';' (sliceText value.val start.val «end».val)).length ≤ Usize.max
  · exact Or.inr (Proofs.External.WP.exists_ok_of_spec
      (accepted_essence_range_of_count value start «end» h_utf8 h_range h_boundary hc))
  · left
    obtain ⟨E, e, hE, hEu, hslice, -⟩ :=
      accepted_essence_range_entry value start «end» h_utf8 h_range h_boundary
    rw [hslice] at hc
    obtain ⟨err, herr⟩ := split_unquoted_ranges_fail_of_count E ';' e hEu (by omega)
    refine ⟨err, ?_⟩
    unfold accepted_essence_range
    simp only [str_index_eq, hE, bind_ok, herr, bind_fail]

theorem push_accepted_essences_loop_okOr (value_index : Usize) (value : Str)
    (entries : alloc.vec.Vec (Usize × Usize)) (G : List (Option (Nat × Nat)))
    (hG : G.length = entries.val.length)
    (hk : ∀ k (h1 : k < entries.val.length) (h2 : k < G.length),
      OkOr (fun (o : Option (Usize × Usize)) => o.map (fun r => (r.1.val, r.2.val)) = G[k]'h2)
        (accepted_essence_range value (entries.val[k]'h1).1 (entries.val[k]'h1).2)) :
    ∀ n (essences : alloc.vec.Vec (Usize × Usize × Usize)) (i : Usize),
      entries.val.length - i.val = n → i.val ≤ entries.val.length →
      OkOr (fun (r : alloc.vec.Vec (Usize × Usize × Usize)) =>
          r.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) =
            essences.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) ++
              ((G.drop i.val).filterMap id).map (fun r => (value_index.val, r.1, r.2)))
        (push_accepted_essences_loop essences value_index value entries i) := by
  have hmax : entries.val.length ≤ Usize.max := entries.property
  intro n
  induction n with
  | zero =>
    intro essences i hn hi
    have hlt : ¬ i < alloc.vec.Vec.len entries := by
      rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    have hdrop : G.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    refine Or.inr ⟨essences, ?_, by simp [hdrop]⟩
    rw [push_accepted_essences_loop, loop]
    simp [push_accepted_essences_loop.body, hlt]
  | succ n ih =>
    intro essences i hn hi
    have hil : i.val < entries.val.length := by omega
    have hlt : i < alloc.vec.Vec.len entries := by
      rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; exact hil
    have hGi : i.val < G.length := by omega
    have hd : G.drop i.val = G[i.val] :: G.drop (i.val + 1) := List.drop_eq_getElem_cons hGi
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
      have := Usize.add_spec (x := i) (y := 1#usize)
        (by rw [show (1#usize).val = 1 from rfl]; omega)
      obtain ⟨z, hz, hzv⟩ := Proofs.External.WP.exists_ok_of_spec this
      exact ⟨z, hz, by rw [hzv]; rfl⟩
    rcases hpi : entries.val[i.val]'hil with ⟨a, b⟩
    rcases hk i.val hil hGi with ⟨err, herr⟩ | ⟨o, ho, hov⟩
    · rw [hpi] at herr
      simp only at herr
      refine Or.inl ⟨err, ?_⟩
      rw [push_accepted_essences_loop, loop]
      have hb : push_accepted_essences_loop.body value_index value entries essences i =
          fail err := by
        simp only [push_accepted_essences_loop.body, hlt, ite_true, vec_index_eq entries i hil, hpi,
          bind_ok]
        simp [herr]
      simp only [hb, bind_fail]
    rw [hpi] at ho
    simp only at ho
    rw [hd]
    cases o with
    | none =>
      rw [← hov]
      rcases ih essences i1 (by omega) (by omega) with ⟨err, hr⟩ | ⟨r, hr, hrv⟩
      · refine Or.inl ⟨err, ?_⟩
        rw [push_accepted_essences_loop, loop]
        have hb : push_accepted_essences_loop.body value_index value entries essences i =
            ok (.cont (essences, i1)) := by
          simp only [push_accepted_essences_loop.body, hlt, ite_true, vec_index_eq entries i hil,
            hpi, bind_ok]
          simp [ho, hi1]
        simp only [hb, bind_ok]
        rw [push_accepted_essences_loop] at hr
        exact hr
      · refine Or.inr ⟨r, ?_, by beta_reduce; rw [hrv, hi1v]; rfl⟩
        rw [push_accepted_essences_loop, loop]
        have hb : push_accepted_essences_loop.body value_index value entries essences i =
            ok (.cont (essences, i1)) := by
          simp only [push_accepted_essences_loop.body, hlt, ite_true, vec_index_eq entries i hil,
            hpi, bind_ok]
          simp [ho, hi1]
        simp only [hb, bind_ok]
        rw [push_accepted_essences_loop] at hr
        exact hr
    | some p =>
      obtain ⟨s, e⟩ := p
      rw [← hov]
      rcases push_ok_or_fail essences (value_index, s, e) with ⟨w, hw⟩ | ⟨err, herr⟩
      · have hwv := Proofs.External.WP.val_eq_of_push_eq_ok hw
        rcases ih w i1 (by omega) (by omega) with ⟨err, hr⟩ | ⟨r, hr, hrv⟩
        · refine Or.inl ⟨err, ?_⟩
          rw [push_accepted_essences_loop, loop]
          have hb : push_accepted_essences_loop.body value_index value entries essences i =
              ok (.cont (w, i1)) := by
            simp only [push_accepted_essences_loop.body, hlt, ite_true, vec_index_eq entries i hil,
              hpi, bind_ok]
            simp [ho, hi1, hw]
          simp only [hb, bind_ok]
          rw [push_accepted_essences_loop] at hr
          exact hr
        · refine Or.inr ⟨r, ?_, ?_⟩
          · rw [push_accepted_essences_loop, loop]
            have hb : push_accepted_essences_loop.body value_index value entries essences i =
                ok (.cont (w, i1)) := by
              simp only [push_accepted_essences_loop.body, hlt, ite_true,
                vec_index_eq entries i hil, hpi, bind_ok]
              simp [ho, hi1, hw]
            simp only [hb, bind_ok]
            rw [push_accepted_essences_loop] at hr
            exact hr
          · beta_reduce
            rw [hrv, hwv, hi1v]
            simp
      · refine Or.inl ⟨err, ?_⟩
        rw [push_accepted_essences_loop, loop]
        have hb : push_accepted_essences_loop.body value_index value entries essences i =
            fail err := by
          simp only [push_accepted_essences_loop.body, hlt, ite_true, vec_index_eq entries i hil,
            hpi, bind_ok]
          simp [ho, herr]
        simp only [hb, bind_fail]

theorem push_accepted_essences_okOr (essences : alloc.vec.Vec (Usize × Usize × Usize))
    (value_index : Usize) (value : Str) (h_utf8 : ExtModel.IsUtf8 value.val) :
    OkOr (fun (result : alloc.vec.Vec (Usize × Usize × Usize)) =>
        result.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) =
          essences.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) ++
            (acceptedRanges (textOf value.val)).map (fun r => (value_index.val, r.1, r.2)))
      (push_accepted_essences essences value_index value) := by
  obtain ⟨t, ht⟩ := h_utf8
  have htext : textOf value.val = t := by rw [ht, textOf_utf8]
  rw [htext]
  have hv : value.val = t.toList.flatMap Proofs.External.Auth.charUtf8 := by
    rw [ht, transport.common.http_header.utf8_eq_flatMap]
  generalize hps : splitUnquotedChars ',' false false [] t.toList = ps
  have hsu : splitUnquoted ',' t = ps.map String.ofList := by rw [splitUnquoted, hps]
  by_cases hcount : (splitUnquoted ',' t).length ≤ Usize.max
  swap
  · obtain ⟨err, herr⟩ := split_unquoted_ranges_fail_of_count value ',' t ht (by omega)
    exact Or.inl ⟨err, by simp only [push_accepted_essences, herr, bind_fail]⟩
  obtain ⟨R, hR, hRv⟩ := split_unquoted_ranges_eq value ',' t ht hcount
  have hA : t.toList = [] ++ joinWith ',' ps := by
    rw [← hps, ← splitUnquotedChars_joinWith]; rfl
  have hne : ps ≠ [] := hps ▸ splitUnquotedChars_ne_nil _ _ _ _ _
  have hF := forall₂_rangesOfPieces ',' t.toList ps [] hne hA
  simp only [List.flatMap_nil, List.length_nil] at hF
  have hsr : splitUnquotedRanges ',' t =
      rangesOfPieces (byteLength (String.singleton ',')) 0 (ps.map String.ofList) := by
    rw [splitUnquotedRanges, hsu]
  rw [hsr] at hRv
  have hlen := hF.length_eq
  have hRlen : R.val.length = ps.length := by
    rw [← hlen, ← hRv, List.length_map]
  let g : (Nat × Nat) × String → Option (Nat × Nat) :=
    fun (r, entry) => (essenceRange entry).map (fun (a, b) => (r.1 + a, r.1 + b))
  have hacc : acceptedRanges t =
      (((rangesOfPieces (byteLength (String.singleton ',')) 0 (ps.map String.ofList)).zip
        (ps.map String.ofList)).map g).filterMap id := by
    rw [List.filterMap_map, acceptedRanges, hsr, hsu]
    rfl
  rw [hacc]
  generalize hrs : rangesOfPieces (byteLength (String.singleton ',')) 0 (ps.map String.ofList) = rs
    at hRv hF hlen hacc ⊢
  have hG : ((rs.zip (ps.map String.ofList)).map g).length = R.val.length := by
    simp [hRlen, hlen]
  have hk : ∀ k (h1 : k < R.val.length) (h2 : k < ((rs.zip (ps.map String.ofList)).map g).length),
      OkOr (fun (o : Option (Usize × Usize)) =>
          o.map (fun r => (r.1.val, r.2.val)) = ((rs.zip (ps.map String.ofList)).map g)[k]'h2)
        (accepted_essence_range value (R.val[k]'h1).1 (R.val[k]'h1).2) := by
    intro k h1 h2
    have hkp : k < ps.length := by omega
    have hkr : k < rs.length := by omega
    obtain ⟨c, hc, hrk, hpk⟩ := hF.get hkr hkp
    simp only [List.get_eq_getElem] at hrk hpk
    have hRk : ((R.val[k]'h1).1.val, (R.val[k]'h1).2.val) = rs[k] := by
      have := List.getElem_of_eq hRv (i := k) (by simpa using h1)
      simpa using this
    rw [hrk, Prod.mk.injEq] at hRk
    obtain ⟨ha, hb⟩ := hRk
    have hab := length_flatMap_take_le_of_le t.toList (Nat.le_add_right c (ps[k]).length)
    have hbl := length_flatMap_take_le t.toList (c + (ps[k]).length)
    rw [← hv] at hbl
    have hmaxv : value.val.length ≤ Usize.max := value.property
    have hba : isCharBoundary value.val (R.val[k]'h1).1.val = true := by
      rw [tower_isCharBoundary_eq, hv, ha]
      exact transport.common.http_header.isCharBoundary_flatMap_take _ _
    have hbb : isCharBoundary value.val (R.val[k]'h1).2.val = true := by
      rw [tower_isCharBoundary_eq, hv, hb]
      exact transport.common.http_header.isCharBoundary_flatMap_take _ _
    have hok := accepted_essence_range_okOr value (R.val[k]'h1).1 (R.val[k]'h1).2 ⟨t, ht⟩
      ⟨by rw [ha, hb]; exact hab, by rw [hb]; exact hbl⟩ ⟨hba, hbb⟩
    refine OkOr.imp (fun o hov => ?_) hok
    rw [hov]
    have hslice : sliceText value.val (R.val[k]'h1).1.val (R.val[k]'h1).2.val =
        String.ofList ps[k] := by
      have h2 : t.toList.take (c + (ps[k]).length) = t.toList.take c ++ ps[k] := by
        rw [List.take_add, hpk]
      have h3 : t.toList.drop c = ps[k] ++ (t.toList.drop c).drop (ps[k]).length := by
        conv_lhs => rw [← List.take_append_drop (ps[k]).length (t.toList.drop c)]
        rw [hpk]
      rw [sliceText, ha, hb, hv, transport.common.http_header.drop_flatMap_take, h2, h3,
        List.flatMap_append, List.flatMap_append, List.length_append]
      rw [Nat.add_sub_cancel_left, List.take_left, ← Proofs.External.Auth.utf8_ofList_eq_flatMap,
        textOf_utf8]
    rw [hslice, ha]
    simp only [List.getElem_map, List.getElem_zip, g]
    rw [hrk]
  rcases push_accepted_essences_loop_okOr value_index value R _ hG hk _ essences 0#usize rfl
    (Nat.zero_le _) with ⟨err, hr⟩ | ⟨r, hr, hrv⟩
  · exact Or.inl ⟨err, by simp only [push_accepted_essences, hR, bind_ok, hr]⟩
  · exact Or.inr ⟨r, by simp only [push_accepted_essences, hR, bind_ok, hr], by simpa using hrv⟩

theorem accepted_media_types_loop_okOr
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (count : Usize) :
    ∀ m (essences : alloc.vec.Vec (Usize × Usize × Usize)) (i : Usize),
      count.val - i.val = m → i.val ≤ count.val →
      OkOr (fun (r : alloc.vec.Vec (Usize × Usize × Usize)) =>
          r.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) =
            essences.val.map (fun e => (e.1.val, e.2.1.val, e.2.2.val)) ++
              (List.range' i.val (count.val - i.val)).flatMap (acceptTriples headers))
        (accepted_media_types_loop headers count essences i) := by
  have hcmax : count.val ≤ Usize.max := by scalar_tac
  intro m
  induction m with
  | zero =>
    intro essences i hm hi
    have hlt : ¬ i < count := by rw [UScalar.lt_equiv]; omega
    have hz : count.val - i.val = 0 := hm
    refine Or.inr ⟨essences, ?_, by simp [hz]⟩
    rw [accepted_media_types_loop, loop]
    simp [accepted_media_types_loop.body, hlt]
  | succ m ih =>
    intro essences i hm hi
    have hlt : i < count := by rw [UScalar.lt_equiv]; omega
    have hr : List.range' i.val (count.val - i.val) =
        i.val :: List.range' (i.val + 1) (count.val - (i.val + 1)) := by
      rw [hm, List.range'_succ]
      congr 2
      omega
    rw [hr, List.flatMap_cons]
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
      have := Usize.add_spec (x := i) (y := 1#usize)
        (by rw [show (1#usize).val = 1 from rfl]; omega)
      obtain ⟨z, hz, hzv⟩ := Proofs.External.WP.exists_ok_of_spec this
      exact ⟨z, hz, by rw [hzv]; rfl⟩
    cases ht : acceptText? headers i.val with
    | none =>
      have htr : acceptTriples headers i.val = [] := by rw [acceptTriples, ht]
      rw [htr, List.nil_append]
      have hb : accepted_media_types_loop.body headers count essences i =
          ok (.cont (essences, i1)) := by
        simp only [accepted_media_types_loop.body, hlt, ite_true, accept_value_eq, ht, bind_ok, hi1]
      rcases ih essences i1 (by omega) (by omega) with ⟨err, hr⟩ | ⟨r, hr, hrv⟩
      · refine Or.inl ⟨err, ?_⟩
        rw [accepted_media_types_loop, loop]
        simp only [hb, bind_ok]
        rw [accepted_media_types_loop] at hr
        exact hr
      · refine Or.inr ⟨r, ?_, by beta_reduce; rw [hrv, hi1v]⟩
        rw [accepted_media_types_loop, loop]
        simp only [hb, bind_ok]
        rw [accepted_media_types_loop] at hr
        exact hr
    | some s =>
      have htr : acceptTriples headers i.val =
          (acceptedRanges (textOf s.val)).map (fun r => (i.val, r.1, r.2)) := by
        rw [acceptTriples, ht]
      rw [htr]
      rcases push_accepted_essences_okOr essences i s ⟨textOf s.val, utf8_of_acceptText? ht⟩ with
        ⟨err, hw⟩ | ⟨w, hw, hwv⟩
      · refine Or.inl ⟨err, ?_⟩
        rw [accepted_media_types_loop, loop]
        have hb : accepted_media_types_loop.body headers count essences i = fail err := by
          simp only [accepted_media_types_loop.body, hlt, ite_true, accept_value_eq, ht, bind_ok,
            hw, bind_fail]
        simp only [hb, bind_fail]
      · have hb : accepted_media_types_loop.body headers count essences i =
            ok (.cont (w, i1)) := by
          simp only [accepted_media_types_loop.body, hlt, ite_true, accept_value_eq, ht, bind_ok,
            hw, hi1]
        rcases ih w i1 (by omega) (by omega) with ⟨err, hr⟩ | ⟨r, hr, hrv⟩
        · refine Or.inl ⟨err, ?_⟩
          rw [accepted_media_types_loop, loop]
          simp only [hb, bind_ok]
          rw [accepted_media_types_loop] at hr
          exact hr
        · refine Or.inr ⟨r, ?_, ?_⟩
          · rw [accepted_media_types_loop, loop]
            simp only [hb, bind_ok]
            rw [accepted_media_types_loop] at hr
            exact hr
          · beta_reduce
            rw [hrv, hwv, hi1v, List.append_assoc]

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
theorem accepted_media_types_fail
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (h_count :
      (headers.entries.filter (fun e => decide (e.1.text.val = utf8Bytes "accept"))).length ≤
        Usize.max)
    (h_over : ExtModel.maxStringBytes < 16 * (acceptedMediaTypes (acceptTexts headers)).length) :
    ∃ e, accepted_media_types headers = fail e := by
  have hms := Proofs.External.Utf8.maxStringBytes_le_usize_max
  have hn : (ExtModel.acceptValues headers).length ≤ Usize.max := by
    rw [ExtModel.acceptValues, List.length_map]; exact h_count
  have hcount := Proofs.External.Skill.usize_val hn
  rcases accepted_media_types_loop_okOr headers
      (ExtModel.usize (ExtModel.acceptValues headers).length) _
      (alloc.vec.Vec.new (Usize × Usize × Usize)) 0#usize rfl (Nat.zero_le _) with
    ⟨err, hr⟩ | ⟨r, hr, hrv⟩
  · exact ⟨err, by simp only [accepted_media_types,
      transport.streamable_http_server.tower.prim.accept_count, bind_ok, hr, bind_fail]⟩
  have hF := forall₂_acceptTriples headers (List.range (ExtModel.acceptValues headers).length)
  rw [flatMap_acceptEssences] at hF
  rw [hcount, show (0#usize).val = 0 from rfl, Nat.sub_zero, ← List.range_eq_range'] at hrv
  simp only [Proofs.External.WP.vec_new_val, List.map_nil, List.nil_append] at hrv
  rw [← hrv, List.forall₂_map_left_iff] at hF
  obtain ⟨parts, hparts, hpv⟩ := mapM_eq_ok_of_forall₂ _ r.val _
    (hF.imp fun x ess h => essence_slice_eq headers x ess h)
  have hplen : parts.length = (acceptedMediaTypes (acceptTexts headers)).length := by
    have := congrArg List.length hpv
    simpa using this
  have hnfit : ¬ (16 * parts.length ≤ ExtModel.maxStringBytes ∧ parts.length ≤ Usize.max) := by
    rw [hplen]; omega
  refine ⟨.panic, ?_⟩
  simp only [accepted_media_types, transport.streamable_http_server.tower.prim.accept_count,
    bind_ok, hr, alloc.vec.Vec.deref, transport.streamable_http_server.tower.prim.essence_slices,
    Slice.from_val]
  erw [hparts]
  simp only [bind_ok, ExtModel.collectVec, hnfit, _root_.dite_false, bind_fail]

/-- The header-map key of `HEADER_MCP_PROTOCOL_VERSION` is `protocolVersionKey`. -/
theorem headerNameOf?_protocolVersion :
    ExtModel.headerNameOf? transport.common.http_header.HEADER_MCP_PROTOCOL_VERSION.val =
      some protocolVersionKey := by
  unfold transport.common.http_header.HEADER_MCP_PROTOCOL_VERSION
  rw [Proofs.External.Utf8.toStr_val]
  decide +kernel

/-- The `any` over `KNOWN_VERSIONS` of TR14 returns whether the value is a known version. -/
theorem knownVersions_any (val : Str) : ∃ it,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      validate_protocol_version_header.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1ProtocolVersionBool
      ⟨model.ProtocolVersion.KNOWN_VERSIONS, 0⟩ val =
      ok ((knownVersions.map utf8Bytes).contains val.val, it) := by
  have hc : (knownVersions.map utf8Bytes).contains val.val =
      (decide (val.val = ExtModel.utf8 "2024-11-05") || (decide (val.val = ExtModel.utf8 "2025-03-26") ||
        (decide (val.val = ExtModel.utf8 "2025-06-18") || (decide (val.val = ExtModel.utf8 "2025-11-25") ||
          decide (val.val = ExtModel.utf8 "2026-07-28"))))) := by
    simp [knownVersions, Proofs.External.Utf8.utf8Bytes_eq_utf8]
  rw [hc]
  simp only [Array.to_slice, Array.make,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any, Slice.from_val,
      Array.from_val, List.drop_zero, model.ProtocolVersion.KNOWN_VERSIONS, ExtModel.sliceIterAny,
      validate_protocol_version_header.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1ProtocolVersionBool.call_mut,
      model.ProtocolVersion.as_str, alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
      Str.Insts.CoreCmpPartialEqStr.eq, model.ProtocolVersion.V_2024_11_05,
      model.ProtocolVersion.V_2025_03_26, model.ProtocolVersion.V_2025_06_18,
      model.ProtocolVersion.V_2025_11_25, model.ProtocolVersion.V_2026_07_28, uncurry_apply_pair,
      Proofs.External.Utf8.toStr_val, bind_ok]
  by_cases h1 : val.val = ExtModel.utf8 "2024-11-05"
  · simp [h1.symm]
  by_cases h2 : val.val = ExtModel.utf8 "2025-03-26"
  · simp [Ne.symm h1, h2.symm]
  by_cases h3 : val.val = ExtModel.utf8 "2025-06-18"
  · simp [Ne.symm h1, Ne.symm h2, h3.symm]
  by_cases h4 : val.val = ExtModel.utf8 "2025-11-25"
  · simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, h4.symm]
  by_cases h5 : val.val = ExtModel.utf8 "2026-07-28"
  · simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, h5.symm]
  simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, h1, h2, h3, h4, h5]

/-- The invalid-encoding body fits in a `String`. -/
theorem length_utf8Bytes_invalidEncodingBody_le :
    (utf8Bytes invalidEncodingBody).length ≤ ExtModel.maxStringBytes := by
  rw [show (utf8Bytes invalidEncodingBody).length = 57 by decide +kernel]
  unfold ExtModel.maxStringBytes
  scalar_tac

/-- `validate_protocol_version_header` as a function of `protocolVersionRejection`: the rejection
response, or the panic of the `format!` when the body exceeds `isize::MAX` bytes. -/
theorem validate_protocol_version_header_eq
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (allow_unknown : Bool) :
    validate_protocol_version_header headers allow_unknown =
      match protocolVersionRejection headers allow_unknown with
      | none => ok (.Ok ())
      | some body =>
        if body.length ≤ ExtModel.maxStringBytes then
          ok (.Err ({ head := badRequestHead, bodyValue := ExtModel.textBody body } :
            http.response.Response
              (http_body_util.combinators.box_body.BoxBody bytes.bytes.Bytes Never)))
        else fail .panic := by
  unfold validate_protocol_version_header protocolVersionRejection firstHeaderValue
  simp only [transport.streamable_http_server.tower.prim.get_header,
    headerNameOf?_protocolVersion, bind_ok]
  generalize (headers.entries.find? (fun e => decide (e.1.text.val = protocolVersionKey))).map
    Prod.snd = o
  rcases o with _ | v
  · rfl
  have hiv : ExtModel.isValidHeaderAscii = isValidHeaderByte := rfl
  simp only [http.header.value.HeaderValue.to_str, ExtModel.headerValueText?, hiv]
  by_cases hb : v.inner.data.val.all isValidHeaderByte
  · obtain ⟨it, hit⟩ := knownVersions_any v.inner.data
    simp only [hb, ite_true, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, core.slice.Slice.iter, hit, uncurry_apply_pair, Bool.not_true, Bool.false_eq_true]
    have hascii : ∀ b ∈ v.inner.data.val, b.val < 128 := by
      intro b hm
      have := List.all_eq_true.mp hb b hm
      simp only [isValidHeaderByte, decide_eq_true_eq] at this
      omega
    have hu := Proofs.External.Utf8.utf8_ofList_ascii _ hascii
    generalize String.ofList (v.inner.data.val.map (fun b => Char.ofNat b.val)) = t at hu
    have hmsg : transport.streamable_http_server.tower.prim.unsupported_version_message v.inner.data =
        ExtModel.growString (unsupportedVersionPrefix ++ t) := by
      simp only [transport.streamable_http_server.tower.prim.unsupported_version_message, ← hu,
        Proofs.External.Utf8.strOfBytes?_utf8]
      rfl
    have hlen : (unsupportedVersionPrefix ++ t).utf8ByteSize =
        (utf8Bytes unsupportedVersionPrefix ++ v.inner.data.val).length := by
      rw [← Proofs.External.Utf8.length_utf8, Proofs.External.Utf8.utf8_append, hu]; rfl
    cases allow_unknown
    · cases hk : (List.map utf8Bytes knownVersions).contains v.inner.data.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, hmsg,
          ExtModel.growString, hlen]
        split
        · simp only [http.response.ResponseTuple.builder, http.status.StatusCode.BAD_REQUEST,
            http.response.Builder.status, core.convert.TryInto.Blanket.try_into,
            core.convert.TryFromTUNever.Blanket.try_from, bind_ok,
            transport.streamable_http_server.tower.prim.text_body, http.response.Builder.body,
            core.result.Result.expect, core.convert.IntoFrom.into,
            ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from,
            Proofs.External.Utf8.utf8_append, hu]
          rfl
        · simp only [http.response.ResponseTuple.builder, http.status.StatusCode.BAD_REQUEST,
            http.response.Builder.status, core.convert.TryInto.Blanket.try_into,
            core.convert.TryFromTUNever.Blanket.try_from, bind_ok, bind_fail,
            core.convert.IntoFrom.into]
      · simp
    · simp
  · simp only [hb, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
      validate_protocol_version_header.closure.Insts.CoreOpsFunctionFnOnceTupleToStrErrorResponseBoxBodyBytesNever.call_once,
      http.response.ResponseTuple.builder, http.status.StatusCode.BAD_REQUEST,
      http.response.Builder.status, transport.streamable_http_server.tower.prim.static_text_body,
      http.response.Builder.body, core.result.Result.expect,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      ErrorResponse.Insts.CoreConvertFromResponseBoxBodyBytesNever.from,
      Proofs.External.Utf8.toStr_val, length_utf8Bytes_invalidEncodingBody_le,
      core.convert.TryInto.Blanket.try_into, core.convert.TryFromTUNever.Blanket.try_from,
      core.convert.IntoFrom.into]
    simp
    exact ⟨rfl, rfl⟩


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
@[step]
theorem validate_protocol_version_header_spec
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
              (http_body_util.combinators.box_body.BoxBody bytes.bytes.Bytes Never)) ⦄ := by
  rw [validate_protocol_version_header_eq]
  rcases h : protocolVersionRejection headers allow_unknown with _ | body
  · exact (WP.spec_ok _).2 rfl
  · simp only
    rw [ite_eq_left (h_fit body h)]
    exact (WP.spec_ok _).2 rfl

/-- **TR14, failure beyond the size bound**: if the rejection body would exceed `isize::MAX` bytes,
the call panics (the "capacity overflow" of the `format!`, `ExtModel.growString`), so (F) is exact.
The bound is shared with Rust (upstream's `format!`, `tower.rs` lines 457–459, has it). A
witnessing input: `allow_unknown = false` and one `MCP-Protocol-Version` value of `2^63 − 47`
bytes `a` (the prefix `unsupportedVersionPrefix` has 47 bytes, so the body has `2^63` bytes), a
Lean value only. Placement: internal. -/
theorem validate_protocol_version_header_fail
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (allow_unknown : Bool)
    (body : List U8) (h_body : protocolVersionRejection headers allow_unknown = some body)
    (h_over : ExtModel.maxStringBytes < body.length) :
    validate_protocol_version_header headers allow_unknown = fail .panic := by
  rw [validate_protocol_version_header_eq, h_body]
  simp only
  exact ite_eq_right (by omega)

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
@[step]
theorem jsonrpc_http_status_spec
    (message : model.JsonRpcMessage model.ServerRequest model.ServerResult
      model.ServerNotification)
    (request_meta_malformed : Bool) :
    jsonrpc_http_status message request_meta_malformed ⦃ (result : http.status.StatusCode) =>
      result.code.val = match message with
        | .Error e => statusOfErrorCode (e.error.code : I32).val request_meta_malformed
        | _ => 200 ⦄ := by
  unfold jsonrpc_http_status
  cases message with
  | Request _ => simp [http.status.StatusCode.OK, WP.spec_ok]
  | Response _ => simp [http.status.StatusCode.OK, WP.spec_ok]
  | Notification _ => simp [http.status.StatusCode.OK, WP.spec_ok]
  | Error e =>
    have v1 : (4294935274#32#iscalar : I32).val = -32022 := by decide
    have v2 : (4294935275#32#iscalar : I32).val = -32021 := by decide
    have v3 : (4294935276#32#iscalar : I32).val = -32020 := by decide
    have v4 : (4294934694#32#iscalar : I32).val = -32602 := by decide
    have v5 : (4294934695#32#iscalar : I32).val = -32601 := by decide
    simp only [statusOfErrorCode]
    split <;> rename_i h
    · simp [h, v1, http.status.StatusCode.BAD_REQUEST, WP.spec_ok]
    · simp [h, v2, http.status.StatusCode.BAD_REQUEST, WP.spec_ok]
    · simp [h, v3, http.status.StatusCode.BAD_REQUEST, WP.spec_ok]
    · cases request_meta_malformed <;>
        simp [h, v4, http.status.StatusCode.BAD_REQUEST, http.status.StatusCode.OK, WP.spec_ok]
    · simp [h, v5, http.status.StatusCode.NOT_FOUND, WP.spec_ok]
    · rename_i n1 n2 n3 n4
      have m1 : (e.error.code : I32).val ≠ -32022 := fun h' => n1 (IScalar.eq_of_val_eq (by rw [h']; decide))
      have m2 : (e.error.code : I32).val ≠ -32021 := fun h' => n2 (IScalar.eq_of_val_eq (by rw [h']; decide))
      have m3 : (e.error.code : I32).val ≠ -32020 := fun h' => n3 (IScalar.eq_of_val_eq (by rw [h']; decide))
      have m4 : (e.error.code : I32).val ≠ -32602 := fun h' => n4 (IScalar.eq_of_val_eq (by rw [h']; decide))
      have m5 : (e.error.code : I32).val ≠ -32601 := fun h' => h (IScalar.eq_of_val_eq (by rw [h']; decide))
      simp [m1, m2, m3, m4, m5, http.status.StatusCode.OK, WP.spec_ok]

end rmcp.transport.streamable_http_server.tower

/-! ## Witnesses of the premises and regression checks of the definitions

Each statement with premises has a witness: concrete inputs that meet its whole premise set (each
`example` names the inputs; for a `Str` argument, the `Str` whose bytes are the given text). The
non-UTF-8 premise of the `_fail` companions of TR02 and TR12a has a witness here, the byte `0xFF`;
the size premises of the `_fail` companions of TR12, TR13 and TR14 need inputs of at least `2^59`
bytes or `2^59` pieces, so their witnessing inputs are named in their docstrings instead. The
regression checks evaluate the definitions on the upstream test vectors and on the recorded
behaviours, by `decide +kernel`. -/

section Witnesses

/-- A `Str` with the bytes of a short text (at most `2^32 - 1` bytes, below `usize::MAX`). -/
private theorem short_le_usizeMax (l : List U8) (h : l.length ≤ 4294967295) :
    l.length ≤ Usize.max := by
  have : (4294967295 : Nat) ≤ Usize.max := by scalar_tac
  omega

/-- The byte `0xFF` is not UTF-8 (it never occurs in UTF-8). -/
private theorem not_isUtf8_ff : ¬ ExtModel.IsUtf8 [0xFF#u8] := by
  rintro ⟨t, h⟩
  have hnone : ExtModel.strOfBytes? [0xFF#u8] = none := by decide +kernel
  exact (Proofs.External.Utf8.strOfBytes?_eq_none_iff _).mp hnone t h

/-- `extract_scope_from_header_fail` (TR02) and `split_unquoted_ranges_fail` (TR12a, with any
delimiter): the value `0xFF` meets the premise `¬ IsUtf8`. -/
example : ∃ value : Str, value.val = [0xFF#u8] ∧ ¬ ExtModel.IsUtf8 value.val :=
  ⟨Slice.from _ (short_le_usizeMax _ (by decide)), Slice.from_val _ _, by
    rw [Slice.from_val]; exact not_isUtf8_ff⟩

/-- TR02: the header `Bearer scope=read` meets (U). -/
example : ∃ header : Str, header.val = utf8Bytes "Bearer scope=read" ∧
    ExtModel.IsUtf8 header.val :=
  ⟨Slice.from _ (short_le_usizeMax _ (by decide +kernel)), Slice.from_val _ _, _,
    Slice.from_val _ _⟩

/-- TR04, TR06: the identity conversion `String → String` (the `Into<String>` of `String`) and
the event id `"e"` meet `h_into` with `s = "e"`. -/
example : (⟨fun x => ok x⟩ : core.convert.Into String String).into "e" = ok "e" := rfl

/-- TR12: the value `a,b` with the delimiter `,` meets (U) and (F) (two pieces, 32 bytes). -/
example : ∃ value : Str, value.val = utf8Bytes "a,b" ∧ ExtModel.IsUtf8 value.val ∧
    16 * (splitUnquoted ',' (textOf value.val)).length ≤ ExtModel.maxStringBytes := by
  refine ⟨Slice.from _ (short_le_usizeMax _ (by decide +kernel)), Slice.from_val _ _, ?_⟩
  rw [Slice.from_val]
  have h2 : (splitUnquoted ',' (textOf (utf8Bytes "a,b"))).length = 2 := by decide +kernel
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [h2]; simp only [ExtModel.maxStringBytes]; scalar_tac

/-- TR12a: the value `a,b` with the delimiter `,` meets (U) and (N) (two pieces). -/
example : ∃ value : Str, value.val = utf8Bytes "a,b" ∧ ExtModel.IsUtf8 value.val ∧
    (splitUnquoted ',' (textOf value.val)).length ≤ Usize.max := by
  refine ⟨Slice.from _ (short_le_usizeMax _ (by decide +kernel)), Slice.from_val _ _, ?_⟩
  rw [Slice.from_val]
  have h2 : (splitUnquoted ',' (textOf (utf8Bytes "a,b"))).length = 2 := by decide +kernel
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [h2]; scalar_tac

/-- TR13: the empty header map meets (F) (no `Accept` value). -/
example : AcceptFits { entries := [] } := by
  simp [AcceptFits, acceptTexts, acceptedMediaTypes]

/-- TR13a: no earlier essence (`Vec::new()`), the value index `0` and the value `a,b` meet (U)
and (N) (three bytes, two kept essences). -/
example : ∃ value : Str, value.val = utf8Bytes "a,b" ∧ ExtModel.IsUtf8 value.val ∧
    value.val.length < Usize.max ∧
    (alloc.vec.Vec.new (Usize × Usize × Usize)).val.length +
      (acceptedRanges (textOf value.val)).length ≤ Usize.max := by
  refine ⟨Slice.from _ (short_le_usizeMax _ (by decide +kernel)), Slice.from_val _ _, ?_⟩
  rw [Slice.from_val]
  have h3 : (utf8Bytes "a,b").length = 3 := by decide +kernel
  have h2 : (acceptedRanges (textOf (utf8Bytes "a,b"))).length = 2 := by decide +kernel
  refine ⟨⟨_, rfl⟩, ?_, ?_⟩
  · rw [h3]; scalar_tac
  · simp [alloc.vec.Vec.new, h2]; scalar_tac

/-- TR13b: the value `text/html;q=0` (13 bytes) with the range `0..13` meets (U), (R) and (N). -/
example : ∃ value : Str, value.val = utf8Bytes "text/html;q=0" ∧ ExtModel.IsUtf8 value.val ∧
    ((0#usize).val ≤ (13#usize).val ∧ (13#usize).val ≤ value.val.length) ∧
    (isCharBoundary value.val (0#usize).val ∧ isCharBoundary value.val (13#usize).val) ∧
    (13#usize).val - (0#usize).val < Usize.max := by
  refine ⟨Slice.from _ (short_le_usizeMax _ (by decide +kernel)), Slice.from_val _ _, ?_⟩
  rw [Slice.from_val]
  have h13 : (utf8Bytes "text/html;q=0").length = 13 := by decide +kernel
  have hb : isCharBoundary (utf8Bytes "text/html;q=0") 0 = true ∧
      isCharBoundary (utf8Bytes "text/html;q=0") 13 = true := by decide +kernel
  refine ⟨⟨_, rfl⟩, ⟨by simp, by simp [h13]⟩, ⟨by simpa using hb.1, by simpa using hb.2⟩, ?_⟩
  scalar_tac

/-- TR14: the empty header map with `allow_unknown = false` meets (F) (no header, no
rejection). -/
example : ∀ body, protocolVersionRejection { entries := [] } false = some body →
    body.length ≤ ExtModel.maxStringBytes := by
  intro body h; simp [protocolVersionRejection, firstHeaderValue] at h

/-- TR01: the reserved names, the exception and an ordinary name. -/
example : isRejectedCustomHeader (utf8Bytes "Mcp-Session-Id") = true := by decide +kernel
example : isRejectedCustomHeader (utf8Bytes "mcp-protocol-version") = false := by decide +kernel
example : isRejectedCustomHeader (utf8Bytes "mcp-method") = false := by decide +kernel

/-- TR02: the upstream tests `extract_scope_quoted`, `extract_scope_unquoted` (`http_header.rs`
`mod tests`) and the recorded behaviours TRSR-A3, TRSR-A4. -/
example : extractScope "Bearer error=\"insufficient_scope\", scope=\"files:read files:write\"" =
    some "files:read files:write" := by decide +kernel
example : extractScope "Bearer scope=read:data, error=\"insufficient_scope\"" =
    some "read:data" := by decide +kernel
example : extractScope "Bearer xscope=evil, scope=read" = some "evil" := by decide +kernel
example : extractScope "Bearer realm=\"no scope=x\", scope=\"read\"" = some "x\"" := by
  decide +kernel
example : extractScope "Bearer realm=\"see scope=a\", scope=read" = some "a\"" := by
  decide +kernel
example : extractScope "Bearer scope=, scope=read" = none := by decide +kernel
example : extractScope "Bearer scope=\"\"" = some "" := by decide +kernel
example : extractScope "Bearer SCOPE=Read:Data" = some "Read:Data" := by decide +kernel

/-- TR03: a version-4 UUID text, and one with the version digit `1`. -/
example : isSessionIdText (utf8Bytes "123e4567-e89b-42d3-a456-426614174000") = true := by
  decide +kernel
example : isSessionIdText (utf8Bytes "123e4567-e89b-12d3-a456-426614174000") = false := by
  decide +kernel

/-- TR13, TR14 (TRSR-A7, TRSR-A8): valid header text includes the tab; DEL, other control bytes
and bytes from `0x80` are excluded. -/
example : (utf8Bytes "a\tb").all isValidHeaderByte = true := by decide +kernel
example : (utf8Bytes "a b").all isValidHeaderByte = true := by decide +kernel
example : [0x61#u8, 0x7F#u8].all isValidHeaderByte = false := by decide +kernel
example : [0x0A#u8].all isValidHeaderByte = false := by decide +kernel
example : [0x80#u8].all isValidHeaderByte = false := by decide +kernel
/-- TR14 (TRSR-A8): an `MCP-Protocol-Version` value `a<TAB>b` passes the encoding check and is
rejected as an unsupported version, echoed with its tab. -/
example : protocolVersionRejection
    { entries := [({ text := Slice.from (utf8Bytes "mcp-protocol-version")
                        (short_le_usizeMax _ (by decide +kernel)) },
                   { inner := { data := Slice.from (utf8Bytes "a\tb")
                                  (short_le_usizeMax _ (by decide +kernel)) },
                     sensitive := false })] } false =
    some (utf8Bytes "Bad Request: Unsupported MCP-Protocol-Version: a\tb") := by
  simp only [protocolVersionRejection, firstHeaderValue]
  decide +kernel

/-- TR11: the boundary of the zero weights (TRSR-A6). -/
example : qualityIsAcceptable (utf8Bytes "0.000") = false := by decide +kernel
example : qualityIsAcceptable (utf8Bytes "0.0000") = true := by decide +kernel
example : qualityIsAcceptable (utf8Bytes "00") = true := by decide +kernel

/-- TR12, TR12a: a quoted delimiter and a trailing empty piece. -/
example : splitUnquoted ',' "a,\"b,c\",d," = ["a", "\"b,c\"", "d", ""] := by decide +kernel
example : splitUnquotedRanges ',' "a,\"b,c\",d," = [(0, 1), (2, 7), (8, 9), (10, 10)] := by
  decide +kernel

/-- TR13: a zero weight excludes, other weights keep; the ranges of the kept essences; an empty
entry is kept (TRSR-A7). -/
example : acceptedEssences "text/html;q=0, application/json;q=0.5, text/event-stream" =
    ["application/json", "text/event-stream"] := by decide +kernel
example : acceptedRanges "text/html;q=0, application/json;q=0.5, text/event-stream" =
    [(15, 31), (39, 56)] := by decide +kernel
example : acceptedEssences "a,,b" = ["a", "", "b"] := by decide +kernel

end Witnesses
