/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Bytes
public import Defs.Skill
public import Defs.Sampling
public import Proofs.Defs.SkillCatalog
public import Proofs.External.Iter
public import Proofs.External.MetadataResolver
public import Proofs.External.Resource
public import Proofs.External.Skill
public import Proofs.External.Std
public import Proofs.External.String
public import Proofs.External.WP
public import Proofs.Model.RequestStateWire.Common
public import Proofs.Model.Skill.Common
public import Proofs.Model.Skill.ValidateHelpers

@[expose] public section

/-!
# Spec theorems for the skill-catalog helpers of `skill_catalog.rs` (SC01–SC08, SCC1–SCC5)

The 13 statements about the eight private functions `directory_child` (SC08), `check_walked`
(SC07), `is_manifest` (SC06), `parent` (SC01), `file_name` (SC02), `uri_of` (SC03), `is_textual`
(SC04) and `mime_type_of` (SC05) of `crates/rmcp/src/handler/server/skill_catalog.rs` and their
companions SCC1–SCC5, drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-24 and
signed off by the spec owner (Hoang Le Truong) on 2026-12-25 with their theorem docstrings
(decision SCD14; the draft `formal/specs/Drafts/SkillCatalog.lean` at `04ec0ca`, sha256
`5b508cdac10586762bb71681eb66f6f9cbfcbce7e5cb4ec187305553303a5861`, removed at incorporation), from
which the statements and their docstrings are copied byte for byte (checked mechanically). The
prover of a statement was not its drafter. All 13 are internal and restated in
`formal/proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean`, whose module docstring gives the
summary table, the line convention, the translated configuration, what the results are relative to,
the premises, the exceptions and the observations. The definitions are in
`formal/proofs/Proofs/Defs/SkillCatalog.lean`. Linkage: `patch-29` for all eight (hunks P1, U1, T1,
M1, I1, C1 and D1, with the module `prim`, whose functions have exact models).

Source: "crates/rmcp/src/handler/server/skill_catalog.rs", lines 404–417 (SC08), 420–439 (SC07),
706–708 (SC06), 710–712 (SC01), 714–716 (SC02), 718–728 (SC03), 731–742 (SC04) and 745–774 (SC05)
at upstream `7caec76`; patched 405–418, 422–431, 699–701, 704–709, 712–717, 720–730, 734–745 and
749–777.

**Proofs.** By unfolding the translated bodies over the exact models of the `prim` functions. SC01
and SC02 split at the last `/` with `rsplitOnceByte_eq_some` and `rsplitOnceByte_eq_none` (the model
of `prim::rsplit_once_slash`) and the facts `exists_eq_append_cons_getLastD_splitOn` and
`intercalate_dropLast_splitOn` about `List.splitOn`; SCC1 follows from SC01 and SC02. SC03 rests on
the loop equation `uri_of_loop_eq`, by recursion on the bytes left (each step appends the encoding
of one byte, `uri_of_loop_body_eq`, or panics when the `String` would exceed `isize::MAX` bytes),
and on `exists_uri_of_eq_ok` and `uri_of_eq_fail_of_not_skillUriFits`: `ok` of the URI when it fits,
the "capacity overflow" panic otherwise. SCC2 uses both and SCC3 the first, with
`splitOn_encodePath` (the parts of an encoded path between the `%` bytes), from which
`isEncodedPath_encodePath`, `decodePercent_encodePath` and `encodePath_injective` follow. SC04 and
SC06 are by cases. SC05 compares the lowered extension with the 26 literals in the Rust order, each
row checked by `decide +kernel`, the last case by `mimeTypeOfExtension_eq_none`. SC07 uses the
equations of the models of `prim::first_unsupported` and `prim::file_count_and_bytes`
(`first_unsupported_eq`, `file_count_and_bytes_eq`); SCC4 uses them too, and SC07 for the inputs
whose sum fits. SC08 uses the `ok` results of SC02 and SC03, `exists_file_name_eq_ok` and
`exists_uri_of_eq_ok` (SC08 and SC06 come before SC02 and SC03 in Rust source order; SC06 and SC05
use `exists_file_name_eq_ok` as well), the model of `HashMap::get`
(`std.collections.hash.map.HashMap.get_string_spec`), `resource_new_eq` and `map_mime_eq`; SCC5
follows from SC08.

A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and that
its result satisfies `P`. The statements are in Rust source order, the companions SCC1–SCC5 last.
-/

open Aeneas Aeneas.Std Result
open rmcp

section
set_option autoImplicit false

namespace Proofs.Handler.Server.SkillCatalog

open ExtModel Proofs.External.Utf8
open rmcp
open rmcp.handler.server.skill_catalog (Entry Kind CatalogFile)
open rmcp.handler.server.skill_catalog.mime_type_of.closure.Insts
open rmcp.handler.server.skill_catalog.directory_child.closure.Insts
open Defs (utf8Bytes)
open Defs.Skill (asciiByte decodePercent UsizeFits)
open Defs.Sampling (MessageFits)
open Defs.SkillCatalog

/-! ### Splitting at the last occurrence of a byte -/

/-- The index after the last `sep` is at most the length. -/
theorem lastSegmentStart_le_length (sep : U8) (l : List U8) :
    lastSegmentStart sep l ≤ l.length := by
  unfold lastSegmentStart
  split <;> omega

/-- A list with a `sep` is the part before its last `sep`, the `sep`, and the last part. -/
theorem exists_eq_append_cons_getLastD_splitOn {sep : U8} {l : List U8} (h : sep ∈ l) :
    ∃ d, l = d ++ sep :: (l.splitOn sep).getLastD [] ∧ lastSegmentStart sep l = d.length + 1 := by
  obtain ⟨hs, dir, hl, hd⟩ := Proofs.Model.Skill.exists_eq_append_getLastD_splitOn sep _ l rfl
  rcases hd with rfl | hd
  · rw [List.nil_append] at hl
    rw [← hl] at hs
    exact absurd h hs
  · obtain ⟨d, rfl⟩ := List.getLast?_eq_some_iff.1 hd
    refine ⟨d, by rw [List.append_assoc, List.singleton_append] at hl; exact hl, ?_⟩
    have h1 := Proofs.Model.Skill.drop_lastSegmentStart sep l
    have h2 := lastSegmentStart_le_length sep l
    have h3 : l.length = d.length + 1 + ((l.splitOn sep).getLastD []).length := by
      conv_lhs => rw [hl]
      simp only [List.length_append, List.length_singleton]
    have h4 := congrArg List.length h1
    rw [List.length_drop] at h4
    omega

/-- The parts before the last `sep`, joined again with `sep`, are the bytes before it. -/
theorem intercalate_dropLast_splitOn {sep : U8} (d last : List U8) (h : sep ∉ last) :
    [sep].intercalate ((d ++ sep :: last).splitOn sep).dropLast = d := by
  rw [List.splitOn_append_cons_self, List.splitOn_eq_singleton h, List.dropLast_concat,
    List.intercalate_splitOn]

/-- The last part has no `sep`. -/
theorem not_mem_getLastD_splitOn (sep : U8) (l : List U8) : sep ∉ (l.splitOn sep).getLastD [] :=
  (Proofs.Model.Skill.exists_eq_append_getLastD_splitOn sep _ l rfl).1

/-- Without `sep`, the split has the one part `l`. -/
theorem getLastD_splitOn_of_not_mem {sep : U8} {l : List U8} (h : sep ∉ l) :
    (l.splitOn sep).getLastD [] = l := by
  rw [List.splitOn_eq_singleton h]
  rfl

/-- The last part of a UTF-8 text split at an ASCII byte is UTF-8. -/
theorem isUtf8_getLastD_splitOn {sep : U8} (hsep : sep.val < 128) {l : List U8} (h : IsUtf8 l) :
    IsUtf8 ((l.splitOn sep).getLastD []) := by
  by_cases hm : sep ∈ l
  · obtain ⟨t, rfl⟩ := h
    obtain ⟨d, hd, -⟩ := exists_eq_append_cons_getLastD_splitOn hm
    generalize (List.splitOn sep (utf8 t)).getLastD [] = last at hd ⊢
    have hi : d.length < (utf8 t).length := by
      rw [hd, List.length_append, List.length_cons]
      omega
    have hb : (utf8 t)[d.length] = sep := by
      simp only [hd, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
    obtain ⟨u, hu⟩ := Proofs.External.Skill.exists_eq_utf8_drop_add_one_of_val_lt hi
      (by rw [hb]; exact hsep)
    refine ⟨u, ?_⟩
    rw [← hu, hd, ← List.singleton_append, ← List.append_assoc,
      List.drop_left' (by rw [List.length_append, List.length_singleton])]
  · rw [getLastD_splitOn_of_not_mem hm]
    exact h

/-- `rsplit_once` at a byte that occurs: the bytes before and after its last occurrence. -/
theorem rsplitOnceByte_eq_some {sep : U8} {s : Str} (h : sep ∈ s.val) :
    ∃ p : Str × Str, rsplitOnceByte sep s = some p ∧
      p.1.val = s.val.take (lastSegmentStart sep s.val - 1) ∧
      p.2.val = s.val.drop (lastSegmentStart sep s.val) := by
  unfold rsplitOnceByte
  rw [ite_eq_left h]
  exact ⟨_, rfl, Slice.from_val _ _, Slice.from_val _ _⟩

/-- `rsplit_once` at a byte that does not occur: `none`. -/
theorem rsplitOnceByte_eq_none {sep : U8} {s : Str} (h : sep ∉ s.val) :
    rsplitOnceByte sep s = none := by
  unfold rsplitOnceByte
  rw [ite_eq_right h]

/-! ### SC01, SC02 -/

theorem parent_ok (path : Str) :
    handler.server.skill_catalog.parent path ⦃ (result : Str) =>
      result.val = (splitAtLastSlash path.val).1 ⦄ := by
  unfold handler.server.skill_catalog.parent handler.server.skill_catalog.prim.rsplit_once_slash
  by_cases h : byte 47 ∈ path.val
  · obtain ⟨⟨a, b⟩, hp, hp1, -⟩ := rsplitOnceByte_eq_some h
    simp only [hp, bind_ok]
    dsimp only at hp1
    refine (WP.spec_ok _).2 ?_
    rw [hp1, splitAtLastSlash, Proofs.Model.Skill.asciiByte_slash]
    obtain ⟨d, hd, hi⟩ := exists_eq_append_cons_getLastD_splitOn h
    rw [hi, Nat.add_sub_cancel]
    conv_rhs => rw [hd]
    rw [intercalate_dropLast_splitOn _ _ (not_mem_getLastD_splitOn _ _)]
    conv_lhs => rw [hd]
    rw [List.take_left' rfl]
  · simp only [rsplitOnceByte_eq_none h, bind_ok, WP.spec_ok]
    rw [toStr_val, utf8_empty, splitAtLastSlash, Proofs.Model.Skill.asciiByte_slash,
      List.splitOn_eq_singleton h, List.dropLast_singleton, List.intercalate_nil]

theorem file_name_ok (path : Str) :
    handler.server.skill_catalog.file_name path ⦃ (result : Str) =>
      result.val = (splitAtLastSlash path.val).2 ⦄ := by
  unfold handler.server.skill_catalog.file_name handler.server.skill_catalog.prim.rsplit_once_slash
  by_cases h : byte 47 ∈ path.val
  · obtain ⟨⟨a, b⟩, hp, -, hp2⟩ := rsplitOnceByte_eq_some h
    simp only [hp, bind_ok]
    dsimp only at hp2
    refine (WP.spec_ok _).2 ?_
    rw [hp2, splitAtLastSlash, Proofs.Model.Skill.asciiByte_slash]
    exact Proofs.Model.Skill.drop_lastSegmentStart _ _
  · simp only [rsplitOnceByte_eq_none h, bind_ok, WP.spec_ok]
    rw [splitAtLastSlash, Proofs.Model.Skill.asciiByte_slash]
    exact (getLastD_splitOn_of_not_mem h).symm

/-- `file_name` returns `ok` of the last segment. -/
theorem exists_file_name_eq_ok (path : Str) :
    ∃ n, handler.server.skill_catalog.file_name path = ok n ∧
      n.val = Defs.Skill.lastSegment path.val :=
  Proofs.External.WP.exists_ok_of_spec (file_name_ok path)

/-! ### Bytes of the URI -/

/-- The bytes `uri_of` keeps, by value. -/
theorem isUriPathByte_eq_true_iff (b : U8) : isUriPathByte b = true ↔
    ((48 ≤ b.val ∧ b.val ≤ 57) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122)) ∨
      (b.val = 45 ∨ b.val = 46 ∨ b.val = 95 ∨ b.val = 126 ∨ b.val = 47) := by
  have e1 : asciiByte '-' = byte 45 := rfl
  have e2 : asciiByte '.' = byte 46 := rfl
  have e3 : asciiByte '_' = byte 95 := rfl
  have e4 : asciiByte '~' = byte 126 := rfl
  have e5 : asciiByte '/' = byte 47 := rfl
  simp only [isUriPathByte, Defs.Skill.isUnreserved, Defs.IntParse.isAsciiDigit, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, e1, e2, e3, e4, e5,
    Proofs.Model.Skill.eq_byte_iff b 45 (by decide),
    Proofs.Model.Skill.eq_byte_iff b 46 (by decide),
    Proofs.Model.Skill.eq_byte_iff b 95 (by decide),
    Proofs.Model.Skill.eq_byte_iff b 126 (by decide),
    Proofs.Model.Skill.eq_byte_iff b 47 (by decide)]
  omega

/-- A kept byte is ASCII. -/
theorem val_lt_of_isUriPathByte {b : U8} (h : isUriPathByte b = true) : b.val < 128 := by
  rw [isUriPathByte_eq_true_iff] at h
  omega

/-- A kept byte is not `%`. -/
theorem ne_percent_of_isUriPathByte {b : U8} (h : isUriPathByte b = true) : b ≠ asciiByte '%' := by
  rw [isUriPathByte_eq_true_iff] at h
  intro hb
  rw [hb] at h
  revert h
  decide

/-! The upper-case hexadecimal digit of `n < 16` is ASCII
(`Proofs.Model.Skill.val_upperHexDigit_lt`), is not `%`, is an upper-case and a hexadecimal digit,
and has the value `n`. -/

/-- An upper-case hexadecimal digit is not `%`. -/
theorem upperHexDigit_ne_percent {n : Nat} (h : n < 16) :
    Defs.Skill.upperHexDigit n ≠ asciiByte '%' :=
  Proofs.Model.Skill.upperHexDigit_ne_of_lt_48 (k := 37) h (by decide)

/-- An upper-case hexadecimal digit is an upper-case hexadecimal digit for `isUpperHexDigit`. -/
theorem isUpperHexDigit_upperHexDigit {n : Nat} (h : n < 16) :
    isUpperHexDigit (Defs.Skill.upperHexDigit n) = true := by
  revert n
  decide +kernel

/-- An upper-case hexadecimal digit is a hexadecimal digit for `Defs.Skill.isHexDigit`. -/
theorem isHexDigit_upperHexDigit {n : Nat} (h : n < 16) :
    Defs.Skill.isHexDigit (Defs.Skill.upperHexDigit n) = true := by
  revert n
  decide +kernel

/-- The value of the upper-case hexadecimal digit of `n < 16` is `n`. -/
theorem hexValue_upperHexDigit {n : Nat} (h : n < 16) :
    Defs.Skill.hexValue (Defs.Skill.upperHexDigit n) = n := by
  revert n
  decide +kernel

/-- The two digits of a byte denote the byte. -/
theorem hexByte_upperHexDigit (b : U8) :
    Defs.Skill.hexByte (Defs.Skill.upperHexDigit (b.val / 16))
      (Defs.Skill.upperHexDigit (b.val % 16)) = b := by
  have hb := Proofs.External.Byte.val_lt b
  rw [Defs.Skill.hexByte, hexValue_upperHexDigit (by omega), hexValue_upperHexDigit (by omega)]
  exact Proofs.External.Byte.byte_eq (by omega)

/-- The encoding of one byte. -/
theorem encodePath_singleton (b : U8) : encodePath [b] =
    if isUriPathByte b then [b]
    else [asciiByte '%', Defs.Skill.upperHexDigit (b.val / 16),
      Defs.Skill.upperHexDigit (b.val % 16)] := by
  rw [encodePath, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The encoding of a list is the encodings of its bytes, in order. -/
theorem encodePath_cons (b : U8) (l : List U8) :
    encodePath (b :: l) = encodePath [b] ++ encodePath l := by
  rw [encodePath, encodePath, encodePath, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem encodePath_nil : encodePath [] = [] := rfl

/-- Every byte of an encoding is ASCII. -/
theorem val_lt_of_mem_encodePath (l : List U8) : ∀ b ∈ encodePath l, b.val < 128 := by
  intro b hb
  rw [encodePath, List.mem_flatMap] at hb
  obtain ⟨a, -, ha⟩ := hb
  have ha16 := Proofs.External.Byte.val_lt a
  split at ha
  · rw [List.mem_singleton] at ha
    subst ha
    exact val_lt_of_isUriPathByte (by assumption)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · decide
    · exact Proofs.Model.Skill.val_upperHexDigit_lt (by omega)
    · exact Proofs.Model.Skill.val_upperHexDigit_lt (by omega)

/-- An encoding is at least as long as the path. -/
theorem length_le_length_encodePath (l : List U8) : l.length ≤ (encodePath l).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b l ih =>
    rw [encodePath_cons, List.length_append, encodePath_singleton, List.length_cons]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- The split of an encoded path at `%`: kept bytes, then parts that start with two
upper-case hexadecimal digits followed by kept bytes; it decodes to the path. -/
theorem splitOn_encodePath (p : List U8) :
    ∃ first parts, (encodePath p).splitOn (asciiByte '%') = first :: parts ∧
      first.all isUriPathByte = true ∧
      (parts.all fun part => match part with
        | h :: l :: rest => isUpperHexDigit h && isUpperHexDigit l && rest.all isUriPathByte
        | _ => false) = true ∧
      first ++ parts.flatMap Defs.Skill.decodePart = p := by
  induction p with
  | nil => exact ⟨[], [], by rw [encodePath_nil, List.splitOn_nil], rfl, rfl, rfl⟩
  | cons b rest ih =>
    obtain ⟨first, parts, hs, h1, h2, h3⟩ := ih
    have hb := Proofs.External.Byte.val_lt b
    rw [encodePath_cons, encodePath_singleton]
    by_cases hk : isUriPathByte b = true
    · rw [ite_eq_left hk, List.singleton_append, List.splitOn_cons_eq_ite_modifyHead,
        ite_eq_right (by rw [beq_iff_eq]; exact ne_percent_of_isUriPathByte hk), hs]
      refine ⟨b :: first, parts, rfl, ?_, h2, ?_⟩
      · rw [List.all_cons, hk, h1, Bool.true_and]
      · rw [List.cons_append, h3]
    · have hh : b.val / 16 < 16 := by omega
      have hl : b.val % 16 < 16 := by omega
      rw [ite_eq_right hk, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
        List.splitOn_cons_eq_ite_modifyHead, ite_eq_left (beq_self_eq_true _),
        List.splitOn_cons_eq_ite_modifyHead,
        ite_eq_right (by rw [beq_iff_eq]; exact upperHexDigit_ne_percent hh),
        List.splitOn_cons_eq_ite_modifyHead,
        ite_eq_right (by rw [beq_iff_eq]; exact upperHexDigit_ne_percent hl), hs]
      refine ⟨[], _ :: parts, rfl, rfl, ?_, ?_⟩
      · rw [List.all_cons, h2, Bool.and_true]
        show (isUpperHexDigit _ && isUpperHexDigit _ && first.all isUriPathByte) = true
        rw [isUpperHexDigit_upperHexDigit hh, isUpperHexDigit_upperHexDigit hl, h1]
        rfl
      · rw [List.nil_append, List.flatMap_cons]
        simp only [Defs.Skill.decodePart, isHexDigit_upperHexDigit hh, isHexDigit_upperHexDigit hl,
          Bool.and_self, ite_true]
        rw [hexByte_upperHexDigit, List.cons_append, h3]

/-- An encoded path is well formed. -/
theorem isEncodedPath_encodePath (p : List U8) : isEncodedPath (encodePath p) = true := by
  obtain ⟨first, parts, hs, h1, h2, -⟩ := splitOn_encodePath p
  rw [isEncodedPath, hs]
  dsimp only
  rw [h1, Bool.true_and]
  exact h2

/-- An encoded path decodes to the path. -/
theorem decodePercent_encodePath (p : List U8) : decodePercent (encodePath p) = p := by
  obtain ⟨first, parts, hs, -, -, h3⟩ := splitOn_encodePath p
  rw [decodePercent, hs]
  exact h3

/-- The encoding is injective. -/
theorem encodePath_injective {p p' : List U8} (h : encodePath p = encodePath p') : p = p' := by
  rw [← decodePercent_encodePath p, h, decodePercent_encodePath]

/-! ### SC03: the loop of `uri_of` -/

/-- The `String` with one character per byte of `l`, the character whose code point is the byte's
value. For ASCII bytes its UTF-8 bytes are `l` (`utf8_ofList_ascii`); it is used here only on ASCII
bytes, those of an encoded path. -/
def asciiText (l : List U8) : String := String.ofList (l.map fun b => Char.ofNat b.val)

theorem asciiText_append (l l' : List U8) : asciiText (l ++ l') = asciiText l ++ asciiText l' := by
  rw [asciiText, asciiText, asciiText, List.map_append, String.ofList_append]

theorem asciiText_nil : asciiText [] = "" := rfl

theorem utf8_asciiText_encodePath (l : List U8) : utf8 (asciiText (encodePath l)) = encodePath l :=
  utf8_ofList_ascii _ (val_lt_of_mem_encodePath l)

/-- The text of a kept byte. -/
theorem asciiText_encodePath_of_isUriPathByte {b : U8} (h : isUriPathByte b = true) :
    asciiText (encodePath [b]) = String.singleton (Char.ofNat b.val) := by
  rw [encodePath_singleton, ite_eq_left h]
  rfl

/-- The text of an escaped byte is what `prim::percent_byte` returns. -/
theorem asciiText_encodePath_of_not_isUriPathByte {b : U8} (h : ¬ isUriPathByte b = true) :
    asciiText (encodePath [b]) =
      String.ofList ((percentEncodeByte b).map fun b => Char.ofNat b.val) := by
  rw [encodePath_singleton, ite_eq_right h]
  rfl

theorem length_encodePath_singleton_le (b : U8) : (encodePath [b]).length ≤ 3 := by
  rw [encodePath_singleton]
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- One iteration of the loop of `uri_of` at a byte: the encoding of the byte is appended. -/
theorem uri_of_loop_body_eq (s : Slice U8) (i : Nat) (uri : String) (hi : i < s.val.length) :
    handler.server.skill_catalog.uri_of_loop.body ⟨s, i⟩ uri = (do
      let uri1 ← growString (uri ++ asciiText (encodePath [s.val[i]]))
      ok (ControlFlow.cont (⟨s, i + 1⟩, uri1))) := by
  rw [handler.server.skill_catalog.uri_of_loop.body,
    core.slice.iter.IteratorSliceIter.next_eq_some_of_lt s i hi]
  simp only [bind_ok, uncurry_apply_pair]
  generalize s.val[i] = b
  have hb := Proofs.External.Byte.val_lt b
  simp only [core.num.U8.is_ascii_alphanumeric, bind_ok, Char.Insts.CoreConvertFromU8.from,
    alloc.string.String.push, String.push_eq_append]
  by_cases h1 : (48 ≤ b.val ∧ b.val ≤ 57) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122)
  · have hk : isUriPathByte b = true := (isUriPathByte_eq_true_iff b).2 (Or.inl h1)
    simp only [h1, decide_true, ite_true, asciiText_encodePath_of_isUriPathByte hk]
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false]
    split
    · rw [asciiText_encodePath_of_isUriPathByte (by decide : isUriPathByte (⟨45#8⟩ : U8) = true)]
      simp only [bind_ok, ↓reduceIte]
    · rw [asciiText_encodePath_of_isUriPathByte (by decide : isUriPathByte (⟨46#8⟩ : U8) = true)]
      simp only [bind_ok, ↓reduceIte]
    · rw [asciiText_encodePath_of_isUriPathByte (by decide : isUriPathByte (⟨95#8⟩ : U8) = true)]
      simp only [bind_ok, ↓reduceIte]
    · rw [asciiText_encodePath_of_isUriPathByte (by decide : isUriPathByte (⟨126#8⟩ : U8) = true)]
      simp only [bind_ok, ↓reduceIte]
    · rw [asciiText_encodePath_of_isUriPathByte (by decide : isUriPathByte (⟨47#8⟩ : U8) = true)]
      simp only [bind_ok, ↓reduceIte]
    · rename_i h45 h46 h95 h126 h47
      have hk : ¬ isUriPathByte b = true := by
        rw [isUriPathByte_eq_true_iff]
        rintro (h | h | h | h | h | h)
        · exact h1 h
        · exact h45 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        · exact h46 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        · exact h95 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        · exact h126 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        · exact h47 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have hU : 1000 ≤ Usize.max := by scalar_tac
      have hsz : (asciiText (encodePath [b])).utf8ByteSize ≤ Usize.max := by
        rw [← length_utf8, utf8_asciiText_encodePath]
        have := length_encodePath_singleton_le b
        omega
      obtain ⟨s1, hs1, hs1v⟩ := Proofs.External.WP.exists_ok_of_spec
        (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec _ hsz)
      rw [asciiText_encodePath_of_not_isUriPathByte hk] at hs1 hs1v
      simp only [bind_ok, Bool.false_eq_true, ite_false,
        handler.server.skill_catalog.prim.percent_byte, hs1, alloc.string.String.push_str, hs1v,
        strOfBytes?_utf8, asciiText_encodePath_of_not_isUriPathByte hk]

/-- The loop of `uri_of`, unfolded once. -/
theorem uri_of_loop_unfold (iter : core.slice.iter.Iter U8) (uri : String) :
    handler.server.skill_catalog.uri_of_loop iter uri = (do
      let c ← handler.server.skill_catalog.uri_of_loop.body iter uri
      match c with
      | .cont (iter1, uri1) => handler.server.skill_catalog.uri_of_loop iter1 uri1
      | .done y => ok y) := by
  conv_lhs => unfold handler.server.skill_catalog.uri_of_loop; rw [loop]
  congr 1
  funext c
  rcases c with ⟨it', u'⟩ | y <;> rfl

/-- **The loop of `uri_of`**: from index `i`, with `uri` built so far (a `String` that fits), it
appends the encoding of the remaining bytes, or panics when the result would not fit. -/
theorem uri_of_loop_eq (s : Slice U8) :
    ∀ (n i : Nat) (uri : String), s.val.length - i = n → (utf8 uri).length ≤ maxStringBytes →
      handler.server.skill_catalog.uri_of_loop ⟨s, i⟩ uri =
        if (utf8 uri ++ encodePath (s.val.drop i)).length ≤ maxStringBytes then
          ok (uri ++ asciiText (encodePath (s.val.drop i)))
        else fail .panic
  | 0, i, uri, hn, hu => by
    have hge : s.val.length ≤ i := by omega
    rw [uri_of_loop_unfold, handler.server.skill_catalog.uri_of_loop.body,
      core.slice.iter.IteratorSliceIter.next_eq_none_of_le s i hge]
    simp only [bind_ok, uncurry_apply_pair, List.drop_eq_nil_of_le hge, encodePath_nil,
      List.append_nil, hu, ite_true, asciiText_nil, String.append_empty]
  | n + 1, i, uri, hn, hu => by
    have hlt : i < s.val.length := by omega
    rw [uri_of_loop_unfold, uri_of_loop_body_eq s i uri hlt, List.drop_eq_getElem_cons hlt,
      encodePath_cons s.val[i] (List.drop (i + 1) s.val)]
    unfold growString
    by_cases h1 : (uri ++ asciiText (encodePath [s.val[i]])).utf8ByteSize ≤ maxStringBytes
    · rw [ite_eq_left h1, bind_ok, bind_ok]
      have hu1 : (utf8 (uri ++ asciiText (encodePath [s.val[i]]))).length ≤ maxStringBytes := by
        rwa [length_utf8]
      show handler.server.skill_catalog.uri_of_loop ⟨s, i + 1⟩
        (uri ++ asciiText (encodePath [s.val[i]])) = _
      rw [uri_of_loop_eq s n (i + 1) _ (by omega) hu1, utf8_append, utf8_asciiText_encodePath,
        List.append_assoc, String.append_assoc, ← asciiText_append]
    · rw [ite_eq_right h1]
      simp only [bind_fail]
      rw [ite_eq_right]
      intro hle
      apply h1
      rw [← length_utf8, utf8_append, utf8_asciiText_encodePath, List.length_append]
      rw [List.length_append, List.length_append] at hle
      omega

/-- `bind_ok` for a `Str` value of a `Slice U8` computation (`str::as_bytes`). -/
theorem bind_ok_slice_of_str {β : Type} (x : Str) (f : Slice U8 → Result β) :
    Aeneas.Std.bind (ok (α := Slice U8) x) f = f x :=
  bind_ok x f

theorem length_utf8_scheme_le : (utf8 "skill://").length ≤ maxStringBytes := by
  have : (utf8 "skill://").length = 8 := by rw [length_utf8]; rfl
  rw [this]
  unfold maxStringBytes
  scalar_tac

/-- **`uri_of`** of a path whose URI fits: `ok` of the URI. -/
theorem exists_uri_of_eq_ok (path : Str) (hf : SkillUriFits path.val) :
    ∃ r, handler.server.skill_catalog.uri_of path = ok r ∧ utf8 r = skillUri path.val := by
  have h := uri_of_loop_eq path _ 0 "skill://" rfl length_utf8_scheme_le
  rw [List.drop_zero] at h
  have hs : utf8 "skill://" ++ encodePath path.val = skillUri path.val := rfl
  unfold handler.server.skill_catalog.uri_of handler.server.skill_catalog.prim.uri_scheme
  simp only [bind_ok, core.str.Str.as_bytes, bind_ok_slice_of_str,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [hs] at h
  rw [ite_eq_left (show (skillUri path.val).length ≤ maxStringBytes from hf)] at h
  refine ⟨_, h, ?_⟩
  rw [utf8_append, utf8_asciiText_encodePath]
  rfl

/-- **`uri_of`** of a path whose URI does not fit: the "capacity overflow" panic. -/
theorem uri_of_eq_fail_of_not_skillUriFits (path : Str) (hf : ¬ SkillUriFits path.val) :
    handler.server.skill_catalog.uri_of path = fail .panic := by
  have h := uri_of_loop_eq path _ 0 "skill://" rfl length_utf8_scheme_le
  rw [List.drop_zero] at h
  have hs : utf8 "skill://" ++ encodePath path.val = skillUri path.val := rfl
  unfold handler.server.skill_catalog.uri_of handler.server.skill_catalog.prim.uri_scheme
  simp only [bind_ok, core.str.Str.as_bytes, bind_ok_slice_of_str,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [hs] at h
  rw [ite_eq_right (show ¬ (skillUri path.val).length ≤ maxStringBytes from hf)] at h
  exact h


/-! ### SC06, SC07: kinds, counts and limits -/

/-- The derived `PartialEq` of `Kind`, against `Directory`. -/
theorem kind_eq_directory (k : Kind) :
    handler.server.skill_catalog.Kind.Insts.CoreCmpPartialEqKind.eq k Kind.Directory =
      ok (match k with | .Directory => true | _ => false) := by
  cases k with
  | File =>
    simp only [Kind.Insts.CoreCmpPartialEqKind.eq, Kind.read_discriminant, Int.not_eq,
      IScalar.ofInt_val_eq, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, zero_lt_one,
      Int.reduceLT, or_false, or_self, IScalar.val_not_eq_imp_not_eq, decide_false]
  | Directory =>
    simp only [Kind.Insts.CoreCmpPartialEqKind.eq, Kind.read_discriminant, decide_true]
  | Unsupported =>
    simp only [Kind.Insts.CoreCmpPartialEqKind.eq, Kind.read_discriminant, Int.not_eq,
      IScalar.ofInt_val_eq, ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, OfNat.one_ne_ofNat,
      Nat.not_ofNat_lt_one, Nat.one_lt_ofNat, or_true, or_self, IScalar.val_not_eq_imp_not_eq,
      decide_false]

theorem first_unsupported_eq (entries : Slice Entry) :
    handler.server.skill_catalog.prim.first_unsupported entries =
      ok (firstUnsupported entries.val) := rfl

theorem file_count_and_bytes_eq (entries : Slice Entry) :
    handler.server.skill_catalog.prim.file_count_and_bytes entries =
      if fileBytes entries.val ≤ U64.max then
        (if fileCount entries.val ≤ Usize.max then
          ok (⟨BitVec.ofNat _ (fileCount entries.val)⟩, ⟨BitVec.ofNat _ (fileBytes entries.val)⟩)
        else fail .undef)
      else fail .integerOverflow := rfl

theorem fileCount_le_usize_max (entries : Slice Entry) : fileCount entries.val ≤ Usize.max :=
  le_trans (List.length_filter_le _ _) entries.property

theorem skill_byte_limit_eq :
    handler.server.skill_catalog.SKILL_BYTE_LIMIT = ok 16777216#u64 := by
  have h : handler.server.skill_catalog.SKILL_BYTE_LIMIT ⦃ r => r.val = 16777216 ⦄ := by
    unfold handler.server.skill_catalog.SKILL_BYTE_LIMIT
    step*
  obtain ⟨y, hy, hyv⟩ := Proofs.External.WP.exists_ok_of_spec h
  rw [hy, ok.injEq]
  exact UScalar.eq_of_val_eq hyv

theorem skill_file_limit_val : handler.server.skill_catalog.SKILL_FILE_LIMIT.val = 512 := by
  unfold handler.server.skill_catalog.SKILL_FILE_LIMIT
  rfl

theorem usize_val_ofNat {n : Nat} (h : n ≤ Usize.max) : (⟨BitVec.ofNat _ n⟩ : Usize).val = n :=
  Proofs.External.Skill.usize_val h

theorem u64_val_ofNat {n : Nat} (h : n ≤ U64.max) : (⟨BitVec.ofNat _ n⟩ : U64).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [U64.max_eq] at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [UScalarTy.U64_numBits_eq]; omega)]


/-! ### SC05 -/

/-- `asciiToLower` of the `Defs` is the model's `asciiLowercase`. -/
theorem asciiToLower_eq : Defs.MetadataResolver.asciiToLower = asciiLowercase := rfl

/-- `Option::map` of the closure of `mime_type_of` (line 748; patched line 751) at a pair: the
second part, lowered. -/
theorem map_lowercase_some (p : Str × Str) :
    core.option.Option.map CoreOpsFunctionFnOnceTuplePairShared1StrShared2StrString (some p) () =
      (do
        let l ← alloc.str.Str.to_ascii_lowercase p.2
        ok (some l)) := rfl

/-- An extension that is no literal of the table has no MIME type. -/
theorem mimeTypeOfExtension_eq_none {x : List U8} (h : ∀ row ∈ mimeTable, utf8Bytes row.1 ≠ x) :
    mimeTypeOfExtension x = none := by
  rw [mimeTypeOfExtension,
    List.find?_eq_none.2 (fun row hr => by simpa only [decide_eq_true_eq, ne_eq] using h row hr),
    Option.map_none]


/-! ### SC08 -/

/-- The text of the UTF-8 bytes of a string is the string. -/
theorem textOf_utf8 (t : String) : Defs.Text.textOf (utf8 t) = t := by
  show (strOfBytes? (utf8 t)).getD "" = t
  rw [strOfBytes?_utf8]
  rfl

/-- `<String as From<&str>>::from` of the bytes of a string. -/
theorem from_eq_ok_of_val_eq_utf8 {s : Str} {t : String} (h : s.val = utf8 t) :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok t := by
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, h, strOfBytes?_utf8]

/-- `Resource::new(uri, name)` with a `String` URI and a `&str` name. -/
theorem resource_new_eq (u : String) (n : Str) (t : String) (h : n.val = utf8 t) :
    model.resource.Resource.new (core.convert.IntoFrom (core.convert.FromSame String))
      (core.convert.IntoFrom alloc.string.String.Insts.CoreConvertFromShared0Str) u n =
      ok (catalogResource u t none none) := by
  simp only [model.resource.Resource.new, core.convert.IntoFrom.into, core.convert.FromSame.from,
    bind_ok, from_eq_ok_of_val_eq_utf8 h]
  rfl

theorem usize_max_le_u64_max : Usize.max ≤ U64.max := by
  simp only [Usize.max, U64.max, Usize.numBits, U64.numBits]
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U64_numBits_eq, h] <;> decide

/-- `slice.len() as u64`. -/
theorem cast_len_eq (s : Slice U8) :
    UScalar.cast .U64 (Slice.len s) = ⟨BitVec.ofNat _ s.val.length⟩ := by
  apply UScalar.eq_of_val_eq
  rw [Proofs.RequestStateWire.val_cast_u64, Slice.len_val,
    u64_val_ofNat (le_trans s.property usize_max_le_u64_max)]

/-- `file.mime_type.map(|m| m.into())` for UTF-8 MIME texts. -/
theorem map_mime_eq (o : Option Str) (h : ∀ m, o = some m → IsUtf8 m.val) :
    core.option.Option.map CoreOpsFunctionFnOnceTupleShared2StrString o () =
      ok (o.map fun m => Defs.Text.textOf m.val) := by
  cases o with
  | none => rfl
  | some m =>
    obtain ⟨t, ht⟩ := h m rfl
    simp only [core.option.Option.map_some, CoreOpsFunctionFnOnceTupleShared2StrString,
      CoreOpsFunctionFnOnceTupleShared2StrString.call_once, core.convert.IntoFrom.into,
      from_eq_ok_of_val_eq_utf8 ht, bind_tc_ok, Option.map_some, ht, textOf_utf8]

end Proofs.Handler.Server.SkillCatalog

end

open Proofs.Handler.Server.SkillCatalog

open Defs (utf8Bytes)
open Defs.Skill (asciiByte decodePercent UsizeFits)
open Defs.Sampling (MessageFits)
open Defs.SkillCatalog

namespace rmcp.handler.server.skill_catalog

/-! ## SC08: `directory_child` (lines 404–417; patched 405–418) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::directory_child`** (SC08)

The one result `directoryChild entry files`, by the kind of the entry (line 407):
1. `Directory`: `Some` of the resource with the URI of the path (SC03, `entryUri`), its file name
   (SC02, `entryName`), the MIME type `inode/directory` and no size (line 408);
2. `File`: `None` when the URI is not a key of `files` (line 410, the `?`; for example a file of a
   skipped skill, O11); otherwise `Some` of the resource with the URI, the name, the MIME text
   stored for the file, copied as it is (`None` stays `None`; line 412, the closure `|m| m.into()`
   of hunk D1), and as size the number of bytes stored for the file (line 411), not the size the
   walk recorded (O11);
3. `Unsupported`: `None` (line 415).
`title`, `description`, `icons`, `meta` and `annotations` are `None` (`Resource::new`,
`model/resource.rs` lines 41–53). The URI and the name are computed for every kind (lines 405–406).

Relative to the model of `HashMap::get` with `String` keys (the first entry whose key equals the
URI; for a map with pairwise distinct keys, every Rust map, the value stored under the URI). The
form is that of F03 `get_argument`: the first entry with an equal key, with no premise of distinct
keys; for pairwise distinct keys, as in every Rust map, it does not depend on the order of
`files.entries` (human decision SCD11). SCC5 states the `None` cases without any order of `files`.

Premises: the URI fits (`h_fits`, `SkillUriFits` of the bytes of the path; exact; every path held in
memory) and every MIME text stored in `files` is UTF-8 (`h_mime`; every Rust `&str`; not exact: only
the text of the file found is converted; this form by human decision SCD12). Exception, not a
premise: allocation. Linkage `patch-29` (hunk D1: `file.mime_type.map(|m| m.into())` for
`map(Into::into)`, SCD5; through SC02 and SC03, hunks P1 and U1). Placement: internal (private;
called by `Snapshot::from_walk`, line 396, not covered). -/
@[step]
theorem directory_child_spec (entry : Entry) (files : CatalogFiles)
    (h_fits : SkillUriFits (utf8Bytes entry.path))
    (h_mime : ∀ e ∈ files.entries, ∀ m, e.2.mime_type = some m → ExtModel.IsUtf8 m.val) :
    directory_child entry files ⦃ (result : Option model.resource.Resource) =>
      result = directoryChild entry files ⦄ := by
  have hU := Proofs.External.Utf8.maxStringBytes_le_usize_max
  have hpath : entry.path.utf8ByteSize ≤ Usize.max := by
    have h1 := length_le_length_encodePath (utf8Bytes entry.path)
    unfold SkillUriFits skillUri at h_fits
    rw [List.length_append] at h_fits
    rw [Proofs.External.Utf8.utf8Bytes_eq_utf8] at h1 h_fits
    rw [← Proofs.External.Utf8.length_utf8]
    omega
  obtain ⟨s, hs, hsv⟩ := Proofs.External.WP.exists_ok_of_spec
    (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec entry.path hpath)
  have hfs : SkillUriFits s.val := by
    rw [hsv]
    exact h_fits
  obtain ⟨u, hu, huv⟩ := exists_uri_of_eq_ok s hfs
  obtain ⟨n, hn, hnv⟩ := exists_file_name_eq_ok s
  obtain ⟨t, ht⟩ : ExtModel.IsUtf8 n.val := by
    rw [hnv, hsv, Defs.Skill.lastSegment]
    exact isUtf8_getLastD_splitOn (by decide) ⟨entry.path, rfl⟩
  have hUri : entryUri entry = u := by
    rw [entryUri, show utf8Bytes entry.path = s.val from hsv.symm, ← huv,
      textOf_utf8]
  have hName : entryName entry = t := by
    rw [entryName, show utf8Bytes entry.path = s.val from hsv.symm, ← hnv, ht,
      textOf_utf8]
  unfold directory_child directoryChild
  simp only [hs, bind_ok, hu, hn, hUri, hName]
  cases hk : entry.kind with
  | Unsupported => exact (WP.spec_ok _).2 rfl
  | Directory =>
    simp only [resource_new_eq u n t ht, bind_ok,
      model.resource.Resource.with_mime_type, core.convert.IntoFrom, core.convert.IntoFrom.into,
      alloc.string.String.Insts.CoreConvertFromShared0Str, model.skill.DIRECTORY_MIME_TYPE,
      from_eq_ok_of_val_eq_utf8 (Proofs.External.Utf8.toStr_val _ _), WP.spec_ok,
      catalogResource]
  | File =>
    obtain ⟨o, ho, hov⟩ := Proofs.External.WP.exists_ok_of_spec
      (std.collections.hash.map.HashMap.get_string_spec files u)
    simp only [ho, bind_ok, lookupFile, ← hov]
    cases o with
    | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok,
        Option.map_none]
    | some cf =>
      have hmime : ∀ m, cf.mime_type = some m → ExtModel.IsUtf8 m.val := by
        intro m hm
        obtain ⟨e, he, hec⟩ := Option.map_eq_some_iff.1 hov.symm
        exact h_mime e (List.mem_of_find?_eq_some he) m (by rw [hec]; exact hm)
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
        resource_new_eq u n t ht,
        alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref, lift,
        cast_len_eq, model.resource.Resource.with_size,
        map_mime_eq cf.mime_type hmime, WP.spec_ok, Option.map_some,
        catalogResource, servedSize]

/-! ## SC07: `check_walked` (lines 420–439; patched 422–431) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::check_walked`** (SC07)

The one result `walkCheck entries.val`, in the Rust order of the checks:
1. if an entry has the kind `Unsupported`, `Err` of the message
   `<path> is unavailable, is a symlink or special file, or has a non-UTF-8 name` for the first
   such entry in the order of the slice (lines 421–426), before anything is counted or summed (O8,
   O9, O13), whatever the other entries and their sizes are;
2. otherwise, with `n` the number of `File` entries and `b` the sum of their sizes (lines 427–431;
   directories are neither counted nor summed, O8), `Err` of the limit message (below, with `n` and
   `b` in decimal) when `n > 512` or `b > 16777216` (lines 432–437; both limits inclusive, O8);
3. otherwise `Ok(())` (line 438).

The limit message of item 2 (`overLimitMessage`):
`<n> files and <b> bytes exceed the limit of 512 files or 16777216 bytes, so hosts need not load it`

Premises: the message of the first `Unsupported` entry fits in a `String` (`h_message`,
`Defs.Sampling.MessageFits`, reused by human decision SCD12; exact; every path held in memory);
when no entry is `Unsupported`, the sum of the `File` sizes is at most `u64::MAX` (`h_sum`, the
no-overflow domain of the `u64` sum of line 430; exact; it matches debug-build semantics, the
translated configuration with overflow checks on, where sizes whose total exceeds `u64::MAX` make
`check_walked` panic (O9), stated by SCC4; human decisions SCD10 and SCD13). Exception, not a
premise: allocation. Linkage `patch-29` (hunk C1: `prim::first_unsupported`,
`prim::file_count_and_bytes`, `prim::unsupported_message`, `prim::over_limit_message`, the original
expressions, with exact models). Placement: internal (private; called by `Snapshot::from_walk`,
line 331, not covered). -/
@[step]
theorem check_walked_spec (entries : Slice Entry)
    (h_message : ∀ entry, firstUnsupported entries.val = some entry →
      MessageFits (unsupportedMessage entry.path))
    (h_sum : firstUnsupported entries.val = none → fileBytes entries.val ≤ U64.max) :
    check_walked entries ⦃ (result : core.result.Result Unit String) =>
      result = walkCheck entries.val ⦄ := by
  unfold check_walked
  rw [first_unsupported_eq, bind_ok]
  cases hfu : firstUnsupported entries.val with
  | some entry =>
    have hm := h_message entry hfu
    unfold MessageFits unsupportedMessage at hm
    have hU := Proofs.External.Utf8.maxStringBytes_le_usize_max
    have hfit : entry.path.utf8ByteSize ≤ Usize.max := by
      rw [String.utf8ByteSize_append] at hm
      omega
    obtain ⟨s, hs, hsv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec entry.path hfit)
    simp only [hs, bind_ok, handler.server.skill_catalog.prim.unsupported_message, hsv,
      Proofs.External.Utf8.strOfBytes?_utf8, ExtModel.growString, hm, ite_true, WP.spec_ok,
      walkCheck, hfu, unsupportedMessage]
  | none =>
    have hsum := h_sum hfu
    have hc := fileCount_le_usize_max entries
    rw [file_count_and_bytes_eq, ite_eq_left hsum, ite_eq_left hc]
    simp only [bind_ok, uncurry_apply_pair]
    have e1 : ((⟨BitVec.ofNat _ (fileCount entries.val)⟩ : Usize) > SKILL_FILE_LIMIT) ↔
        skillFileLimit < fileCount entries.val := by
      rw [gt_iff_lt, UScalar.lt_equiv, usize_val_ofNat hc,
        skill_file_limit_val]
      rfl
    have e2 : ((⟨BitVec.ofNat _ (fileBytes entries.val)⟩ : U64) > 16777216#u64) ↔
        skillByteLimit < fileBytes entries.val := by
      rw [gt_iff_lt, UScalar.lt_equiv, u64_val_ofNat hsum]
      rfl
    simp only [walkCheck, hfu, handler.server.skill_catalog.prim.over_limit_message,
      skill_byte_limit_eq, bind_ok,
      usize_val_ofNat hc,
      u64_val_ofNat hsum, e1, e2, overLimitMessage]
    by_cases h1 : skillFileLimit < fileCount entries.val
    · simp only [h1, ite_true, true_or, WP.spec_ok]
    · by_cases h2 : skillByteLimit < fileBytes entries.val
      · simp only [h1, h2, ite_true, ite_false, or_true, WP.spec_ok]
      · simp only [h1, h2, ite_false, or_self, WP.spec_ok]

/-! ## SC06: `is_manifest` (lines 706–708; patched 699–701) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::is_manifest`** (SC06)

`isManifestEntry entry`: `true` exactly when the kind is not `Directory` (also for an `Unsupported`
entry) and the file name of the path (SC02, the bytes after the last `/`) is `SKILL.md` byte for
byte (line 707; case-sensitive, so `skill.md` is not a manifest; O7). The file name is read only
when the kind is not `Directory` (the `&&`).

Premise: when the kind is not `Directory`, the path has at most `usize::MAX` bytes (`h_fits`,
`Defs.Skill.UsizeFits`; the deref of the path; exact; every Rust `String`; this conditional form
by human decision SCD12). No exception. Linkage `patch-29` (hunk I1:
`!entry.kind.eq(&Kind::Directory)` for `!=`; through SC02, hunk P1). Placement: internal (private;
called by `Snapshot::from_walk`, lines 303 and 318, not covered). -/
@[step]
theorem is_manifest_spec (entry : Entry) (h_fits : entry.kind ≠ .Directory → UsizeFits entry.path) :
    is_manifest entry ⦃ (result : Bool) => result = isManifestEntry entry ⦄ := by
  unfold is_manifest isManifestEntry
  rw [kind_eq_directory]
  cases hk : entry.kind with
  | Directory => simp only [bind_ok, ite_true, WP.spec_ok]
  | File =>
    obtain ⟨s, hs, hsv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec entry.path (h_fits (by
        simp only [hk, ne_eq, reduceCtorEq, not_false_eq_true])))
    obtain ⟨n, hn, hnv⟩ := exists_file_name_eq_ok s
    simp only [bind_ok, Bool.false_eq_true, ite_false, hs, hn, Str.Insts.CoreCmpPartialEqStr.eq,
      WP.spec_ok, hnv, hsv, model.skill.SKILL_MD, Proofs.External.Utf8.toStr_val,
      Defs.Skill.skillMd, Proofs.External.Utf8.utf8Bytes_eq_utf8]
    exact decide_eq_decide.2 Iff.rfl
  | Unsupported =>
    obtain ⟨s, hs, hsv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec entry.path (h_fits (by
        simp only [hk, ne_eq, reduceCtorEq, not_false_eq_true])))
    obtain ⟨n, hn, hnv⟩ := exists_file_name_eq_ok s
    simp only [bind_ok, Bool.false_eq_true, ite_false, hs, hn, Str.Insts.CoreCmpPartialEqStr.eq,
      WP.spec_ok, hnv, hsv, model.skill.SKILL_MD, Proofs.External.Utf8.toStr_val,
      Defs.Skill.skillMd, Proofs.External.Utf8.utf8Bytes_eq_utf8]
    exact decide_eq_decide.2 Iff.rfl

/-! ## SC01: `parent` (lines 710–712; patched 704–709) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::parent`** (SC01)

The bytes before the last `/` of the path (`(splitAtLastSlash path.val).1`), the empty text when
the path has no `/` (lines 710–712). Only the byte `/` separates: `a//b` has the parent `a/`, `a/`
the parent `a`, `/` the empty parent; `\` and the fullwidth solidus U+FF0F do not separate (O1).
SCC1 relates it to SC02.

No premise, no exception. Linkage `patch-29` (hunk P1: `prim::rsplit_once_slash` and a `match` for
`map_or`). Placement: internal (private; called by `Snapshot::from_walk`, lines 304, 310, 316 and
389, and `read_regular_file`, line 537, not covered). -/
@[step]
theorem parent_spec (path : Str) :
    parent path ⦃ (result : Str) => result.val = (splitAtLastSlash path.val).1 ⦄ := by
  exact parent_ok path

/-! ## SC02: `file_name` (lines 714–716; patched 712–717) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::file_name`** (SC02)

The bytes after the last `/` of the path (`(splitAtLastSlash path.val).2`, which is
`Defs.Skill.lastSegment path.val`), the whole path when it has no `/` (lines 714–716): `a/` and
`/` have the empty file name, `a//b` the file name `b`; `\` and U+FF0F do not separate (O1). SCC1
relates it to SC01.

No premise, no exception. Linkage `patch-29` (hunk P1). Placement: internal (private; called by
SC05, line 746, SC06, line 707, SC08, line 406, and `read_regular_file`, line 544, not
covered). -/
@[step]
theorem file_name_spec (path : Str) :
    file_name path ⦃ (result : Str) => result.val = (splitAtLastSlash path.val).2 ⦄ := by
  exact file_name_ok path

/-! ## SC03: `uri_of` (lines 718–728; patched 720–730) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::uri_of`** (SC03)

The UTF-8 bytes of the result are `skillUri path.val`: `skill://` (line 719) followed by each byte
of the path in order (lines 720–726), the ASCII letters and digits and `-`, `.`, `_`, `~` and `/` as
they are (line 722), every other byte as `%` and its two upper-case hexadecimal digits (line 724);
each byte of a multi-byte UTF-8 character separately, `%` as `%25`, and `.`, `..` and repeated `/`
kept (O2). The empty path gives `skill://`. SCC2 (O3) and SCC3 state that the URI determines the
path.

Premise: the URI fits in a `String` (`h_fits`, `SkillUriFits`; exact; every path held in memory).
Exception, not a premise: allocation. Linkage `patch-29` (hunk U1: `prim::uri_scheme`,
`prim::percent_byte`, the loop over `path.as_bytes()` with `char::from(byte)`). Placement: internal
(private; called by SC08, line 405, by `Snapshot::from_walk`, lines 372 and 398, and by
`build_skill`, lines 593 and 597, not covered). -/
@[step]
theorem uri_of_spec (path : Str) (h_fits : SkillUriFits path.val) :
    uri_of path ⦃ (result : String) => utf8Bytes result = skillUri path.val ⦄ := by
  obtain ⟨r, hr, hrv⟩ := exists_uri_of_eq_ok path h_fits
  rw [hr]
  exact (WP.spec_ok _).2 hrv

/-! ## SC04: `is_textual` (lines 731–742; patched 734–745) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::is_textual`** (SC04)

`isTextualMimeType mime_type.val`: `true` exactly when the bytes start with `text/` (line 732;
`text/` alone included) or equal one of `application/json`, `application/xml`, `application/yaml`,
`application/toml`, `application/x-sh` and `image/svg+xml` (lines 733–741). Byte comparison: letter
case counts, and nothing is trimmed or cut at a `;`, so `Text/plain`, `application/JSON` and
`application/json;charset=utf-8` are not textual (O6). Apart from that, the statement restates the
Rust table (`textualMimeTypes`).

No premise, no exception. Linkage `patch-29` (hunk T1: `prim::starts_with` for
`str::starts_with`). Placement: internal (private; called by `SkillCatalog::read_resource`, line
221, not covered). -/
@[step]
theorem is_textual_spec (mime_type : Str) :
    is_textual mime_type ⦃ (result : Bool) => result = isTextualMimeType mime_type.val ⦄ := by
  unfold is_textual handler.server.skill_catalog.prim.starts_with
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, Proofs.External.Utf8.toStr_val,
    isTextualMimeType, textualMimeTypes, List.any_cons, List.any_nil,
    Proofs.External.Utf8.utf8Bytes_eq_utf8]
  split_ifs <;> simp_all only [eq_comm, true_eq_decide_iff, decide_false, decide_true,
    Bool.or_false, Bool.true_or, Bool.or_true, Bool.or_self, WP.spec_ok]

/-! ## SC05: `mime_type_of` (lines 745–774; patched 749–777) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::mime_type_of`** (SC05)

The bytes of the result are `mimeTypeOfExtension` at `lowerExtension path.val`: the result depends
only on the bytes after the last `.` of the file name (SC02), with the ASCII letters lowered (lines
746–748); `None` when the file name has no `.` (also when a directory name has one) and when the
lowered extension is not one of the 26 literals of the table (line 771); otherwise `Some` of the
MIME type of its row (lines 750–770, 773). So `a.json.txt` is `text/plain`, `a.tar.gz` has none,
`.md` is `text/markdown`, `SKILL.MD` is `text/markdown`, and the fullwidth `ＭＤ` and the Kelvin
sign (also inside `markdown`) are not folded (O5). `mimeTable` and `mimeTypeOfExtension` only
restate the Rust table, row for row; what the statement adds is which bytes are looked up.

Premise: the path is UTF-8 (`h_utf8`, the UTF-8 premise for a `&str` argument; every Rust `&str`;
not exact: only the extension is lowered through a model that needs UTF-8; this form by human
decision SCD12). Exception, not a premise: allocation (the lowered `String`). Linkage `patch-29`
(hunk M1: `prim::rsplit_once_dot`; through SC02, hunk P1). Placement: internal (private; called by
`Snapshot::from_walk`, line 375, not covered). -/
@[step]
theorem mime_type_of_spec (path : Str) (h_utf8 : ExtModel.IsUtf8 path.val) :
    mime_type_of path ⦃ (result : Option Str) =>
      result.map (·.val) = (lowerExtension path.val).bind mimeTypeOfExtension ⦄ := by
  obtain ⟨n, hn, hnv⟩ := exists_file_name_eq_ok path
  have hnu : ExtModel.IsUtf8 n.val := by
    rw [hnv, Defs.Skill.lastSegment]
    exact isUtf8_getLastD_splitOn (by decide) h_utf8
  have hdot : asciiByte '.' = ExtModel.byte 46 := rfl
  unfold mime_type_of lowerExtension extensionOf
  simp only [hn, bind_ok, handler.server.skill_catalog.prim.rsplit_once_dot, ← hnv, hdot]
  by_cases hm : ExtModel.byte 46 ∈ n.val
  · obtain ⟨⟨a, b⟩, hp, -, hp2⟩ := rsplitOnceByte_eq_some hm
    dsimp only at hp2
    have hb : b.val = (n.val.splitOn (ExtModel.byte 46)).getLastD [] := by
      rw [hp2]
      exact Proofs.Model.Skill.drop_lastSegmentStart _ _
    have hbu : ExtModel.IsUtf8 b.val := by
      rw [hb]
      exact isUtf8_getLastD_splitOn (by decide) hnu
    obtain ⟨l, hl, hlv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.str.Str.to_ascii_lowercase_spec_of_isUtf8 b hbu)
    have hlf : l.utf8ByteSize ≤ Usize.max := by
      rw [← Proofs.External.Utf8.length_utf8, hlv, List.length_map]
      exact b.property
    obtain ⟨s1, hs1, hs1v⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec l hlf)
    simp only [hp, map_lowercase_some, bind_ok, hl,
      core.option.Option.as_deref, hs1, ite_true, hm, Option.map_some, Option.bind_some,
      asciiToLower_eq, ← hb, ← hlv, ← hs1v]
    simp only [Str.Insts.CoreCmpPartialEqStr.eq, Proofs.External.Utf8.toStr_val, bind_ok,
      decide_eq_true_eq]
    generalize s1.val = x
    by_cases h1 : x = ExtModel.utf8 "md"
    · rw [ite_eq_left h1]
      subst h1
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, handler.server.skill_catalog.MARKDOWN_MIME_TYPE,
        Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h1]
    by_cases h2 : x = ExtModel.utf8 "markdown"
    · rw [ite_eq_left h2]
      subst h2
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, handler.server.skill_catalog.MARKDOWN_MIME_TYPE,
        Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h2]
    by_cases h3 : x = ExtModel.utf8 "txt"
    · rw [ite_eq_left h3]
      subst h3
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h3]
    by_cases h4 : x = ExtModel.utf8 "html"
    · rw [ite_eq_left h4]
      subst h4
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h4]
    by_cases h5 : x = ExtModel.utf8 "htm"
    · rw [ite_eq_left h5]
      subst h5
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h5]
    by_cases h6 : x = ExtModel.utf8 "css"
    · rw [ite_eq_left h6]
      subst h6
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h6]
    by_cases h7 : x = ExtModel.utf8 "csv"
    · rw [ite_eq_left h7]
      subst h7
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h7]
    by_cases h8 : x = ExtModel.utf8 "xml"
    · rw [ite_eq_left h8]
      subst h8
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h8]
    by_cases h9 : x = ExtModel.utf8 "json"
    · rw [ite_eq_left h9]
      subst h9
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h9]
    by_cases h10 : x = ExtModel.utf8 "yaml"
    · rw [ite_eq_left h10]
      subst h10
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h10]
    by_cases h11 : x = ExtModel.utf8 "yml"
    · rw [ite_eq_left h11]
      subst h11
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h11]
    by_cases h12 : x = ExtModel.utf8 "toml"
    · rw [ite_eq_left h12]
      subst h12
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h12]
    by_cases h13 : x = ExtModel.utf8 "js"
    · rw [ite_eq_left h13]
      subst h13
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h13]
    by_cases h14 : x = ExtModel.utf8 "mjs"
    · rw [ite_eq_left h14]
      subst h14
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h14]
    by_cases h15 : x = ExtModel.utf8 "ts"
    · rw [ite_eq_left h15]
      subst h15
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h15]
    by_cases h16 : x = ExtModel.utf8 "py"
    · rw [ite_eq_left h16]
      subst h16
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h16]
    by_cases h17 : x = ExtModel.utf8 "rs"
    · rw [ite_eq_left h17]
      subst h17
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h17]
    by_cases h18 : x = ExtModel.utf8 "sh"
    · rw [ite_eq_left h18]
      subst h18
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h18]
    by_cases h19 : x = ExtModel.utf8 "png"
    · rw [ite_eq_left h19]
      subst h19
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h19]
    by_cases h20 : x = ExtModel.utf8 "jpg"
    · rw [ite_eq_left h20]
      subst h20
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h20]
    by_cases h21 : x = ExtModel.utf8 "jpeg"
    · rw [ite_eq_left h21]
      subst h21
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h21]
    by_cases h22 : x = ExtModel.utf8 "gif"
    · rw [ite_eq_left h22]
      subst h22
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h22]
    by_cases h23 : x = ExtModel.utf8 "svg"
    · rw [ite_eq_left h23]
      subst h23
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h23]
    by_cases h24 : x = ExtModel.utf8 "webp"
    · rw [ite_eq_left h24]
      subst h24
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h24]
    by_cases h25 : x = ExtModel.utf8 "pdf"
    · rw [ite_eq_left h25]
      subst h25
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h25]
    by_cases h26 : x = ExtModel.utf8 "zip"
    · rw [ite_eq_left h26]
      subst h26
      refine (WP.spec_ok _).2 ?_
      rw [Option.map_some, Proofs.External.Utf8.toStr_val]
      decide +kernel
    rw [ite_eq_right h26]
    refine (WP.spec_ok _).2 ?_
    rw [Option.map_none]
    refine (mimeTypeOfExtension_eq_none ?_).symm
    intro row hrow
    simp only [mimeTable, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun e => h1 e.symm
    · exact fun e => h2 e.symm
    · exact fun e => h3 e.symm
    · exact fun e => h4 e.symm
    · exact fun e => h5 e.symm
    · exact fun e => h6 e.symm
    · exact fun e => h7 e.symm
    · exact fun e => h8 e.symm
    · exact fun e => h9 e.symm
    · exact fun e => h10 e.symm
    · exact fun e => h11 e.symm
    · exact fun e => h12 e.symm
    · exact fun e => h13 e.symm
    · exact fun e => h14 e.symm
    · exact fun e => h15 e.symm
    · exact fun e => h16 e.symm
    · exact fun e => h17 e.symm
    · exact fun e => h18 e.symm
    · exact fun e => h19 e.symm
    · exact fun e => h20 e.symm
    · exact fun e => h21 e.symm
    · exact fun e => h22 e.symm
    · exact fun e => h23 e.symm
    · exact fun e => h24 e.symm
    · exact fun e => h25 e.symm
    · exact fun e => h26 e.symm
  · simp only [rsplitOnceByte_eq_none hm, core.option.Option.map_none,
      bind_ok, core.option.Option.as_deref, hm, ite_false, Option.map_none, Option.bind_none,
      WP.spec_ok]

/-! ## Companions (SCC1–SCC5)

Kept by human decision SCD12; all internal. SCC1, SCC3 and SCC5 follow from the statements they
name and facts about the definitions; SCC2 and SCC4 are stated without the premises of SC03
and SC07 and are proved on the translated functions. -/

/-- **SCC1: parent and file name split the path** (from SC01 and SC02; O1): the file name has no
`/`; when the path has a `/`, the parent, the byte `/` and the file name make up the path, so the
`/` between them is the last one; when it has none, the parent is empty and the file name is the
whole path. No premise, no exception. Linkage `patch-29`, as SC01 and SC02. -/
theorem parent_append_file_name (path : Str) :
    parent path ⦃ (p : Str) => file_name path ⦃ (n : Str) =>
      asciiByte '/' ∉ n.val ∧
      (asciiByte '/' ∈ path.val → p.val ++ asciiByte '/' :: n.val = path.val) ∧
      (asciiByte '/' ∉ path.val → p.val = [] ∧ n.val = path.val) ⦄ ⦄ := by
  obtain ⟨p, hp, hpv⟩ := Proofs.External.WP.exists_ok_of_spec (parent_spec path)
  obtain ⟨n, hn, hnv⟩ := Proofs.External.WP.exists_ok_of_spec (file_name_spec path)
  rw [hp]
  refine (WP.spec_ok _).2 ?_
  rw [hn]
  refine (WP.spec_ok _).2 ?_
  rw [hpv, hnv, splitAtLastSlash, Proofs.Model.Skill.asciiByte_slash]
  refine ⟨not_mem_getLastD_splitOn _ _, fun h => ?_, fun h => ?_⟩
  · obtain ⟨d, hd, -⟩ := exists_eq_append_cons_getLastD_splitOn h
    have := intercalate_dropLast_splitOn d _
      (not_mem_getLastD_splitOn (ExtModel.byte 47) path.val)
    rw [← hd] at this
    rw [this]
    exact hd.symm
  · rw [List.splitOn_eq_singleton h]
    refine ⟨rfl, ?_⟩
    rw [Defs.Skill.lastSegment, Proofs.Model.Skill.asciiByte_slash]
    exact getLastD_splitOn_of_not_mem h

/-- **SCC2: `uri_of` is injective** (with SC03; O3): two calls that return the same URI were made
with the same path, as a kept byte is never `%`. Its only premises are the two successful calls
(`h`, `h'`), so it covers any two calls that return, whether or not the premise of SC03 holds for
their paths; SC03 says nothing about a path outside its premise, so SCC2 does not follow from SC03
alone. It is proved on the translated function: a call that returns gives `skill://` followed by
the encoded path (lines 718–728). It covers only successful calls and does not show that any call
succeeds; SC03 does, under its premise. No exception is needed: it covers only calls that return.
Linkage `patch-29`, as SC03. -/
theorem eq_of_uri_of_eq_ok (path path' : Str) (uri : String)
    (h : uri_of path = ok uri) (h' : uri_of path' = ok uri) :
    path = path' := by
  have key : ∀ (p : Str), uri_of p = ok uri → utf8Bytes uri = skillUri p.val := by
    intro p hp
    by_cases hf : SkillUriFits p.val
    · obtain ⟨r, hr, hrv⟩ := exists_uri_of_eq_ok p hf
      rw [hr, ok.injEq] at hp
      subst hp
      exact hrv
    · rw [uri_of_eq_fail_of_not_skillUriFits p hf] at hp
      exact absurd hp fail_not_ok
  have e := (key path h).symm.trans (key path' h')
  rw [skillUri, skillUri] at e
  have e2 := List.append_cancel_left e
  have e3 := encodePath_injective e2
  exact Slice.ext path path' e3

/-- **SCC3: the URI is a well-formed percent-encoding of the path** (from SC03; O2, O3): the bytes
of the result are `skill://` followed by a text whose bytes are the kept bytes (ASCII letters and
digits, `-`, `.`, `_`, `~`, `/`) and escapes `%` with two upper-case hexadecimal digits, every `%`
starting one (`isEncodedPath`), and whose percent-decoding (`Defs.Skill.decodePercent`, RFC 3986
section 2.1, signed off with K16) is the path. Premise and exception as SC03. Linkage `patch-29`,
as SC03. -/
theorem uri_of_isEncodedPath_and_decodePercent (path : Str) (h_fits : SkillUriFits path.val) :
    uri_of path ⦃ (result : String) =>
      ∃ rest, utf8Bytes result = uriScheme ++ rest ∧ isEncodedPath rest = true ∧
        decodePercent rest = path.val ⦄ := by
  obtain ⟨r, hr, hrv⟩ := exists_uri_of_eq_ok path h_fits
  rw [hr]
  refine (WP.spec_ok _).2 ⟨encodePath path.val, hrv, ?_, ?_⟩
  · exact isEncodedPath_encodePath _
  · exact decodePercent_encodePath _

/-- **SCC4: the overflow of the byte sum** (with SC07; O9): `check_walked` fails with
`integerOverflow` exactly when no entry is `Unsupported` and the sizes of the `File` entries sum to
more than `u64::MAX`: in the translated configuration (overflow checks on,
`#[rustc_inherit_overflow_checks]` of `Sum for u64`, line 430) such sizes make `check_walked` panic;
an `Unsupported` entry is refused before the sum is computed (test
`sc_check_walked_byte_sum_overflow`; with an `Unsupported` entry, `sc_check_walked_unsupported`). No
premise: on every other input the call returns, or fails with another error (`maximumSizeExceeded`
from the deref of a path above `usize::MAX` bytes, or `panic` from an unsupported message above
`isize::MAX` bytes; neither for a path held in memory). It does not follow from SC07: its `←`
direction is the overflow that the premise `h_sum` of SC07 excludes, and its `→` direction also
covers an `Unsupported` entry whose message does not fit (`h_message` false); it is proved on the
translated function. With SC07 it shows that the premise `h_sum` of SC07, the no-overflow domain
of the `u64` sum, is exact; it matches debug-build semantics, the translated configuration with
overflow checks on (human decision SCD13). An equivalence, where the `_fail` companions of earlier
cycles are one-way (human decision SCD10). Linkage `patch-29`, as SC07. -/
theorem check_walked_eq_fail_integerOverflow_iff (entries : Slice Entry) :
    check_walked entries = fail .integerOverflow ↔
      firstUnsupported entries.val = none ∧ U64.max < fileBytes entries.val := by
  cases hfu : firstUnsupported entries.val with
  | some entry =>
    simp only [reduceCtorEq, false_and, iff_false]
    unfold check_walked
    rw [first_unsupported_eq, bind_ok, hfu]
    by_cases hfit : entry.path.utf8ByteSize ≤ Usize.max
    · obtain ⟨s, hs, hsv⟩ := Proofs.External.WP.exists_ok_of_spec
        (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec entry.path hfit)
      simp only [hs, bind_ok, handler.server.skill_catalog.prim.unsupported_message, hsv,
        Proofs.External.Utf8.strOfBytes?_utf8, ExtModel.growString]
      split_ifs <;>
        simp only [bind_ok, ok_not_fail, not_false_eq_true, bind_fail, fail.injEq, reduceCtorEq]
    · simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_fail entry.path (by omega),
        bind_fail, fail.injEq, reduceCtorEq, not_false_eq_true]
  | none =>
    simp only [true_and]
    by_cases hsum : fileBytes entries.val ≤ U64.max
    · obtain ⟨r, hr, -⟩ := Proofs.External.WP.exists_ok_of_spec (check_walked_spec entries
        (fun e he => by simp only [hfu, reduceCtorEq] at he) (fun _ => hsum))
      rw [hr]
      exact ⟨fun h => absurd h.symm fail_not_ok, fun h => absurd h (Nat.not_lt.2 hsum)⟩
    · unfold check_walked
      rw [first_unsupported_eq, bind_ok, hfu]
      simp only [file_count_and_bytes_eq, ite_eq_right hsum, bind_fail,
        true_iff]
      omega

/-- **SCC5: when `directory_child` gives `None`** (from SC08; O11): exactly for an `Unsupported`
entry and for a `File` entry whose URI (SC03) is no key of `files`; a `Directory` always gives
`Some`, and a `File` whose URI is a key gives `Some`. Stated with membership in the entries of the
map, so for no order of them. Premises and exception as SC08. Linkage `patch-29`, as SC08. -/
theorem directory_child_eq_none_iff (entry : Entry) (files : CatalogFiles)
    (h_fits : SkillUriFits (utf8Bytes entry.path))
    (h_mime : ∀ e ∈ files.entries, ∀ m, e.2.mime_type = some m → ExtModel.IsUtf8 m.val) :
    directory_child entry files ⦃ (result : Option model.resource.Resource) =>
      (result = none ↔ entry.kind = .Unsupported ∨
        (entry.kind = .File ∧ ∀ e ∈ files.entries, e.1 ≠ entryUri entry)) ⦄ := by
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec
    (directory_child_spec entry files h_fits h_mime)
  rw [hr]
  refine (WP.spec_ok _).2 ?_
  rw [hrv, directoryChild]
  cases hk : entry.kind with
  | Directory => simp only [reduceCtorEq, ne_eq, Prod.forall, false_and, or_self]
  | File =>
    simp only [lookupFile, Option.map_map, Option.map_eq_none_iff, List.find?_eq_none,
      decide_eq_true_eq, Prod.forall, reduceCtorEq, ne_eq, true_and, false_or]
  | Unsupported => simp only [reduceCtorEq, ne_eq, Prod.forall, false_and, or_false]

end rmcp.handler.server.skill_catalog
