/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Proofs.External.Auth
public import Proofs.External.String
public import Proofs.External.Byte
public import Proofs.External.MetadataResolver

@[expose] public section

/-!
# Char-level facts about `charUtf8` and ASCII lowercasing

Lemmas on the UTF-8 encoding of a char (`Proofs.External.Auth.charUtf8`) shared by the proofs of
the `transport/` cycle (`Proofs/Transport/TransportServer.lean`, TR02, TR13c, TR14;
`Proofs/Transport/TransportClient.lean`, TR20–TR26): an ASCII byte occurs in the encoding of a
char only if it encodes that char, and lowercasing a char (`Char.toLower`) lowercases the ASCII
bytes of its encoding (`ExtModel.asciiLowercase`, the model of `u8::to_ascii_lowercase`), so that
`str::to_ascii_lowercase` on UTF-8 is `String.map Char.toLower`. Lemmas only: no definition, no
model, no assumption.
-/

namespace Proofs.External.Auth

open Aeneas Aeneas.Std Result ExtModel

/-- An ASCII byte encoding a char `d` occurs in the encoding of a char `c` only if `c = d`. -/
theorem notMem_charUtf8_of_ne {d c : Char} {b : U8} (hd : charUtf8 d = [b])
    (hb : b.val < 128) (hc : c ≠ d) : b ∉ charUtf8 c := by
  intro hm
  cases hE : charUtf8 c with
  | nil => exact charUtf8_ne_nil c hE
  | cons x xs =>
    rw [hE] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · apply hc
      refine (eq_of_charUtf8_prefix (d := d) (c := c) (R := []) ?_).symm
      rw [hd, List.append_nil, hE]
      exact ⟨xs, rfl⟩
    · have := le_and_lt_of_mem_tail_charUtf8 c b (by rw [hE]; exact hm)
      omega

/-- `Char.toLower` adds 32 to the code of `A`–`Z` and keeps every other char. -/
theorem toNat_toLower (c : Char) :
    c.toLower.toNat = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat := by
  have hc : c.toNat = c.val.toNat := rfl
  have hA : ('A'.val).toNat = 65 := rfl
  have hZ : ('Z'.val).toNat = 90 := rfl
  unfold Char.toLower
  split_ifs with h1 h2 h2
  · show (c.val + ('a'.val - 'A'.val)).toNat = _
    rw [hc] at h2 ⊢
    simp [UInt32.toNat_add]
    omega
  · rw [hc] at h2
    simp only [ge_iff_le, UInt32.le_iff_toNat_le, hA, hZ] at h1
    omega
  · rw [hc] at h2
    simp only [ge_iff_le, UInt32.le_iff_toNat_le, hA, hZ] at h1
    omega
  · rfl

/-- Lowercasing a char lowercases the ASCII bytes of its encoding. -/
theorem charUtf8_toLower (c : Char) :
    charUtf8 c.toLower = (charUtf8 c).map asciiLowercase := by
  by_cases hlt : c.toNat < 128
  · have hl : c.toLower.toNat < 128 := by rw [toNat_toLower]; split_ifs <;> omega
    rw [charUtf8, charUtf8, Proofs.External.Utf8.utf8_ofList_singleton_ascii _ hl,
      Proofs.External.Utf8.utf8_ofList_singleton_ascii _ hlt]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [toNat_toLower, asciiLowercase, Proofs.External.Byte.byte_val, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> rfl
  · have hl : c.toLower = c := by
      apply Char.ext
      apply UInt32.toNat_inj.1
      show c.toLower.toNat = c.toNat
      rw [toNat_toLower, ite_eq_right (by omega)]
    rw [hl]
    conv => lhs; rw [← List.map_id (charUtf8 c)]
    apply List.map_congr_left
    intro b hb
    exact (Proofs.External.MetadataResolver.asciiLowercase_eq_self_of_le_val
      (Proofs.External.Utf8.le_val_of_mem_utf8_ofList_singleton (Nat.not_lt.1 hlt) b hb)).symm

/-- **`to_ascii_lowercase` on UTF-8 is `String.map Char.toLower`**, on bytes. -/
theorem utf8_map_toLower (t : String) :
    utf8 (t.map Char.toLower) = (utf8 t).map asciiLowercase := by
  have hs : ∀ s : String, utf8 s = s.toList.flatMap charUtf8 := fun s => by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    exact utf8_ofList_eq_flatMap _
  rw [hs, hs, String.toList_map, List.flatMap_map, List.map_flatMap]
  congr 1
  funext c
  exact charUtf8_toLower c

end Proofs.External.Auth
