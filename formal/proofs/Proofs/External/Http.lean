/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Mathlib.Data.List.TakeWhile
public import Rmcp.FunsExternal
public import Proofs.External.String

@[expose] public section

/-!
# Laws of the exact `Authority` model (AL1, AL2)

Facts about the trusted model itself (`formal/trusted/Rmcp/FunsExternal.lean`, HVD3), not about a
function of rmcp and not about the `http` crate. They answer the two points of
`formal/trusted/evidence/README.md`, "Exact `Authority` (decision HVD3)", that were argued from the
source only. They are about texts given to `Authority::try_from`; neither says anything about the
opaque `ExtModel.uriAuthority`.

Both were signed off by the spec owner (Hoang Le Truong) on 2026-12-18 with the statements HV01–HV11
(decision HVD8; the draft `formal/specs/Drafts/HttpChecks.lean` at `406918c`, sha256
`3002b55952e496f7aeb9c86fdf1c31605d661cfdda3c83f9e3fb99b4d2f14c1f`, removed at incorporation), from
which the statements and their docstrings are copied byte for byte (checked mechanically). They are
restated in `formal/proofs/Proofs/Internal/External.lean`. AL1 is used by C4
(`Proofs.Transport.TowerChecks`), where it gives the parse of the three default `Host` entries by an
evaluation of `authorityCheck` (`authorityTryFrom` itself does not evaluate in the kernel).

AL1 follows from the round trip `strOfBytes?_utf8`. AL2 by an invariant of the scan (`ScanInv`): it
says where the last `@` is, so the part after it is `afterLast '@'` and is not empty, as the last
byte is not the last `@`; and that no `]` is before the `[`, so the `]` that a `[` requires comes
after it.
-/

open Aeneas Aeneas.Std Result

namespace Proofs.External.Http

open ExtModel

/-- What `authorityScan` knows in the state `st` once it has read the bytes `l`: all are ASCII; the
last `@` is where `atSign` says; without a start bracket there is no bracket at all; an end bracket
was read; and no `]` is before a `[` (only one `[` is accepted, and a `]` only after it). -/
structure ScanInv (l : List U8) (st : AuthorityScan) : Prop where
  ascii : ∀ b ∈ l, b.val < 128
  atSign_none : st.atSign = none → ∀ b ∈ l, b.val ≠ 64
  atSign_some : ∀ k, st.atSign = some k →
    ∃ pre b post, l = pre ++ b :: post ∧ pre.length = k ∧ b.val = 64 ∧ ∀ c ∈ post, c.val ≠ 64
  startBracket : st.startBracket = false → ∀ b ∈ l, b.val ≠ 91 ∧ b.val ≠ 93
  endBracket : st.endBracket = true → ∃ b ∈ l, b.val = 93
  pairwise : l.Pairwise fun c b => b.val = 91 → c.val ≠ 93

/-- The invariant after one more byte `b`, from how the state changes. -/
theorem ScanInv.append {l : List U8} {st st' : AuthorityScan} {b : U8} (h : ScanInv l st)
    (hb : b.val < 128)
    (hat : b.val ≠ 64 ∧ st'.atSign = st.atSign ∨ b.val = 64 ∧ st'.atSign = some l.length)
    (hstart : st'.startBracket = false → st.startBracket = false ∧ b.val ≠ 91 ∧ b.val ≠ 93)
    (hend : st'.endBracket = true → st.endBracket = true ∨ b.val = 93)
    (hopen : b.val = 91 → st.startBracket = false) : ScanInv (l ++ [b]) st' where
  ascii := List.forall_mem_append.2 ⟨h.ascii, List.forall_mem_singleton.2 hb⟩
  atSign_none hn := by
    rcases hat with ⟨hne, he⟩ | ⟨_, he⟩
    · exact List.forall_mem_append.2 ⟨h.atSign_none (he ▸ hn), List.forall_mem_singleton.2 hne⟩
    · rw [he] at hn; cases hn
  atSign_some k hk := by
    rcases hat with ⟨hne, he⟩ | ⟨h64, he⟩
    · obtain ⟨pre, c, post, rfl, hlen, hc, hpost⟩ := h.atSign_some k (he ▸ hk)
      exact ⟨pre, c, post ++ [b], by rw [List.append_assoc, List.cons_append], hlen, hc,
        List.forall_mem_append.2 ⟨hpost, List.forall_mem_singleton.2 hne⟩⟩
    · rw [he] at hk
      exact ⟨l, b, [], rfl, Option.some.inj hk, h64, fun _ hc => nomatch hc⟩
  startBracket hs := List.forall_mem_append.2
    ⟨h.startBracket (hstart hs).1, List.forall_mem_singleton.2 (hstart hs).2⟩
  endBracket he := by
    rcases hend he with he | h93
    · obtain ⟨c, hc, h93⟩ := h.endBracket he
      exact ⟨c, List.mem_append_left _ hc, h93⟩
    · exact ⟨b, List.mem_append_right _ (List.mem_singleton_self b), h93⟩
  pairwise := List.pairwise_append.2 ⟨h.pairwise, List.pairwise_singleton _ _, fun c hc d hd h91 =>
    (h.startBracket (hopen (List.mem_singleton.1 hd ▸ h91)) c hc).2⟩

/-- A plain byte is ASCII and none of `@`, `[`, `]`. -/
theorem val_lt_and_ne_of_isAuthorityPlain {b : U8} (h : isAuthorityPlain b = true) :
    b.val < 128 ∧ b.val ≠ 64 ∧ b.val ≠ 91 ∧ b.val ≠ 93 := by
  simp only [isAuthorityPlain, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- A scan that reaches the end of the text keeps the invariant. -/
theorem scanInv_of_authorityScan_eq_ok : ∀ (rest l : List U8) (st : AuthorityScan), ScanInv l st →
    ∀ stop st', authorityScan l.length st rest = .ok (stop, st') →
      stop = (l ++ rest).length → ScanInv (l ++ rest) st'
  | [], l, st, h, stop, st', hs, _ => by
    rw [authorityScan, Except.ok.injEq, Prod.mk.injEq] at hs
    rw [List.append_nil, ← hs.2]
    exact h
  | b :: rest, l, st, h, stop, st', hs, hstop => by
    have next : ∀ st1, authorityScan (l.length + 1) st1 rest = .ok (stop, st') →
        ScanInv (l ++ [b]) st1 → ScanInv (l ++ b :: rest) st' := by
      intro st1 h2 h1
      have := scanInv_of_authorityScan_eq_ok rest (l ++ [b]) st1 h1 stop st'
        (by rw [List.length_append, List.length_singleton]; exact h2)
        (by rw [List.append_assoc]; exact hstop)
      rwa [List.append_assoc] at this
    rw [authorityScan] at hs
    split_ifs at hs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    · obtain ⟨a, b, c, d⟩ := val_lt_and_ne_of_isAuthorityPlain h1
      exact next _ hs (h.append a (.inl ⟨b, rfl⟩) (fun hn => ⟨hn, c, d⟩) .inl (absurd · c))
    · rw [Except.ok.injEq, Prod.mk.injEq] at hs
      rw [List.length_append, List.length_cons] at hstop
      omega
    · exact next _ hs (h.append (by omega) (.inl ⟨by omega, rfl⟩)
        (fun hn => ⟨hn, by omega, by omega⟩) .inl (by omega))
    · exact next _ hs (h.append (by omega) (.inl ⟨by omega, rfl⟩)
        (fun hn => ⟨hn, by omega, by omega⟩) .inl (by omega))
    · rw [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true] at h7
      exact next _ hs (h.append (by omega) (.inl ⟨by omega, rfl⟩) (fun hn => nomatch hn)
        .inl (fun _ => h7.2))
    · rw [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true, Bool.not_eq_false'] at h9
      exact next _ hs (h.append (by omega) (.inl ⟨by omega, rfl⟩)
        (fun hn => absurd (h9.1.symm.trans hn) (by decide)) (fun _ => .inr h8) (by omega))
    · exact next _ hs (h.append (by omega) (.inr ⟨h10, rfl⟩) (fun hn => ⟨hn, by omega, by omega⟩)
        .inl (by omega))

/-- An authority that is the whole text: the text is not empty, its brackets match and its last byte
is not the last `@`. -/
theorem exists_scanInv_of_authorityCheck_eq_ok {s : List U8}
    (h : authorityCheck s = .ok s.length) :
    s ≠ [] ∧ ∃ st, ScanInv s st ∧ st.startBracket = st.endBracket ∧
      st.atSign ≠ some (s.length - 1) := by
  unfold authorityCheck at h
  split_ifs at h with h0
  have hne : s ≠ [] := fun hs => h0 (by rw [hs]; rfl)
  refine ⟨hne, ?_⟩
  cases hs : authorityScan 0 {} s with
  | error e => rw [hs] at h; cases h
  | ok p =>
    obtain ⟨stop, st⟩ := p
    rw [hs] at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4
    rw [Except.ok.injEq] at h
    subst h
    refine ⟨st, ?_, not_not.1 h1, fun hat => h3 ⟨List.length_pos_iff.2 hne, hat⟩⟩
    have h0 : ScanInv [] {} :=
      ⟨fun _ hb => (nomatch hb), fun _ _ hb => (nomatch hb), fun _ hk => (nomatch hk),
        fun _ _ hb => (nomatch hb), fun he => (nomatch he), .nil⟩
    exact scanInv_of_authorityScan_eq_ok s [] {} h0 _ _ hs rfl

/-- What follows the last `c`. -/
theorem afterLast_append_cons {c : Char} {pre post : List Char} (h : ∀ d ∈ post, d ≠ c) :
    afterLast c (pre ++ c :: post) = post := by
  rw [afterLast, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.takeWhile_append_of_pos fun d hd => decide_eq_true (h d (List.mem_reverse.1 hd)),
    List.singleton_append,
    List.takeWhile_cons_of_neg fun hc => (of_decide_eq_true hc) rfl, List.append_nil,
    List.reverse_reverse]

/-- Without a `c`, `afterLast` is the whole list. -/
theorem afterLast_eq_self {c : Char} {l : List Char} (h : ∀ d ∈ l, d ≠ c) : afterLast c l = l := by
  rw [afterLast, List.takeWhile_eq_self_iff.2 fun d hd =>
    decide_eq_true (h d (List.mem_reverse.1 hd)), List.reverse_reverse]

/-- The char of a byte is the char of the ASCII code `n` exactly when the byte is `n`. -/
theorem ofNat_val_eq_iff (b : U8) {n : Nat} (hn : n < 128) :
    Char.ofNat b.val = Char.ofNat n ↔ b.val = n := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hb : b.val < 256 := by scalar_tac
  have h' := congrArg Char.toNat h
  rwa [Char.toNat_ofNat, Char.toNat_ofNat, ite_eq_left (.inl (by omega)),
    ite_eq_left (.inl (by omega))] at h'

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
  unfold ExtModel.authorityTryFrom
  rw [Proofs.External.Utf8.strOfBytes?_utf8]
  simp only [h, _root_.dite_true]
  cases ExtModel.authorityCheck (ExtModel.utf8 s) with
  | error e => rfl
  | ok stop => rfl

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
  unfold ExtModel.authorityTryFrom at h
  split at h
  · cases h
  rename_i stop hc
  split_ifs at h with h1
  split at h
  · cases h
  rename_i t ht
  split_ifs at h with h2
  cases h
  rw [not_not.1 h1] at hc
  obtain ⟨hne, st, hinv, hbr, hat⟩ := exists_scanInv_of_authorityCheck_eq_ok hc
  have hlist : t.toList = s.map fun b => Char.ofNat b.val := by
    rw [← Proofs.External.Utf8.utf8_injective ((Proofs.External.Utf8.utf8_ofList_ascii s
      hinv.ascii).trans ((Proofs.External.Utf8.strOfBytes?_eq_some_iff _ _).1 ht)),
      String.toList_ofList]
  obtain ⟨pre, post, hsplit, hpost, hne'⟩ : ∃ pre post, s = pre ++ post ∧
      afterLast '@' t.toList = post.map (fun b => Char.ofNat b.val) ∧ post ≠ [] := by
    rw [hlist]
    cases hsome : st.atSign with
    | none =>
      refine ⟨[], s, rfl, afterLast_eq_self (List.forall_mem_map.2 fun b hb => ?_), hne⟩
      exact mt (ofNat_val_eq_iff b (n := 64) (by decide)).1 (hinv.atSign_none hsome b hb)
    | some k =>
      obtain ⟨pre, b, post, hs, hk, h64, hpost⟩ := hinv.atSign_some k hsome
      refine ⟨pre ++ [b], post, by rw [hs, List.append_assoc, List.singleton_append], ?_, ?_⟩
      · rw [hs, List.map_append, List.map_cons, h64]
        refine afterLast_append_cons (List.forall_mem_map.2 fun c hc => ?_)
        exact mt (ofNat_val_eq_iff c (n := 64) (by decide)).1 (hpost c hc)
      · rintro rfl
        refine hat (hsome.trans (congrArg some ?_))
        rw [hs, List.length_append, List.length_singleton, hk, Nat.add_sub_cancel]
  rw [hpost]
  refine ⟨mt List.map_eq_nil_iff.1 hne', fun hhead => ?_⟩
  cases post with
  | nil => exact absurd rfl hne'
  | cons b post =>
    rw [List.map_cons, List.head?_cons, Option.some.injEq] at hhead
    have h91 := (ofNat_val_eq_iff b (n := 91) (by decide)).1 hhead
    have hstart : st.startBracket = true := by
      by_contra hf
      exact (hinv.startBracket (Bool.eq_false_iff.2 hf) b
        (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self)).1 h91
    obtain ⟨c, hc, h93⟩ := hinv.endBracket (hbr ▸ hstart)
    rw [hsplit] at hc
    have hpair := hinv.pairwise
    rw [hsplit, List.pairwise_append] at hpair
    rcases List.mem_append.1 hc with hc | hc
    · exact absurd h93 (hpair.2.2 c hc b List.mem_cons_self h91)
    · exact List.mem_map.2 ⟨c, hc, (ofNat_val_eq_iff c (n := 93) (by decide)).2 h93⟩

end Proofs.External.Http
