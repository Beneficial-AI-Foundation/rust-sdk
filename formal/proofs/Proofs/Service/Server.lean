/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Defs.Handler
public import Proofs.External.WP
public import Proofs.External.Meta
public import Proofs.Model.Initialization
public import Proofs.Model.ErrorData

@[expose] public section

/-!
# Spec theorems for the version negotiation of `service/server.rs` (HS04, HS04a–HS04d)

HS04 `negotiate_protocol_version` (`pub(crate)`, patched lines 478–498; the `prim` block of hunk S1
is at 500–524) and its private helpers HS04a `fallback_version` (patched 528–536), HS04b
`newest_version_with_initialize` (544–549), HS04c `newest_index_with_initialize` (551–563,
`partial_fixpoint`) and HS04d `is_newer_with_initialize` (565–577): upstream lines 456–518,
rewritten by hunks S1–S3 of patch 22. All 13 statements are internal and restated in
`formal/proofs/Proofs/Internal/Service/Server.lean` (in the Rust source order of the patched copy).
Definitions: `Defs.Handler.hasHandshake`, `lastGreatest`, `newestWithHandshake`, `bytesAt`
(`formal/proofs/Proofs/Defs/Handler.lean`).

Statements as signed off by the spec owner (Hoang Le Truong) on 2026-12-08, with their signed-off
theorem docstrings, copied from the draft byte for byte (checked mechanically, comments stripped and
whitespace normalised). Line citations: upstream `7caec76` unless marked "patched" (the copy with
translation patches 01–22).

The statements are proved here in dependency order (HS04d, HS04c, HS04b, HS04a, HS04). HS04c, a
`partial_fixpoint`, is proved by induction on `versions.len() - index` with its unfolding equation;
the order of `max_by` is `lastGreatest`, the last element whose key is greatest (helper lemmas
about `lastGreatest` in `Defs.Handler` below, on the linear preorder of byte lists). The handshake
test is I03 `has_initialize` (through `Proofs.Model.Initialization.has_initialize_eq`), the version
text I02 `as_str`, the error HS05 (`formal/proofs/Proofs/Model/ErrorData.lean`).
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

/-! ## Helper lemmas: `lastGreatest`, `VersionFits` and the derived instances of
`ProtocolVersion` -/

namespace Defs.Handler

/-- Appending `x`: it is the last greatest element when its key is `≥` every key of `l`;
otherwise the last greatest element of `l` is kept. -/
theorem lastGreatest_append_singleton {α : Type} (key : α → List U8) (l : List α) (x : α) :
    lastGreatest key (l ++ [x]) =
      if l.all (fun y => decide (key y ≤ key x)) then some x else lastGreatest key l := by
  unfold lastGreatest
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  have hx : (l ++ [x]).all (fun y => decide (key y ≤ key x)) =
      l.all (fun y => decide (key y ≤ key x)) := by
    simp
  rw [hx]
  cases h : l.all (fun y => decide (key y ≤ key x)) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    apply List.find?_congr
    intro z hz
    rw [List.mem_reverse] at hz
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    cases hp : l.all (fun y => decide (key y ≤ key z)) with
    | false => rfl
    | true =>
      simp only [Bool.true_and, decide_eq_true_eq]
      simp only [List.all_eq_false, decide_eq_true_eq] at h
      obtain ⟨y, hy, hyx⟩ := h
      simp only [List.all_eq_true, decide_eq_true_eq] at hp
      exact Std.IsPreorder.le_trans _ _ _
        ((Std.IsLinearPreorder.le_total _ _).resolve_left hyx) (hp y hy)

/-- The last greatest element is an element, and its key is `≥` the key of every element. -/
theorem mem_and_forall_le_of_lastGreatest_eq_some {α : Type} (key : α → List U8) (l : List α)
    (g : α) (h : lastGreatest key l = some g) : g ∈ l ∧ ∀ y ∈ l, key y ≤ key g := by
  unfold lastGreatest at h
  refine ⟨List.mem_reverse.1 (List.mem_of_find?_eq_some h), ?_⟩
  have := List.find?_some h
  simpa using this

/-- A nonempty list has a last greatest element. -/
theorem isSome_lastGreatest {α : Type} (key : α → List U8) (l : List α) (h : l ≠ []) :
    (lastGreatest key l).isSome := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton l x ih =>
    rw [lastGreatest_append_singleton]
    split
    · rfl
    · rename_i hc
      by_cases hl : l = []
      · subst hl; simp at hc
      · exact ih hl

/-- The last greatest element of `l ++ r` is that of `r` preceded by the last greatest element of
`l`, if any. -/
theorem lastGreatest_append {α : Type} (key : α → List U8) (l r : List α) :
    lastGreatest key (l ++ r) = lastGreatest key ((lastGreatest key l).toList ++ r) := by
  induction r using List.reverseRecOn with
  | nil =>
    rw [List.append_nil, List.append_nil]
    cases hg : lastGreatest key l with
    | none => rfl
    | some g =>
      rw [Option.toList_some, show [g] = [] ++ [g] from rfl, lastGreatest_append_singleton]
      simp
  | append_singleton r x ih =>
    rw [← List.append_assoc, ← List.append_assoc, lastGreatest_append_singleton,
      lastGreatest_append_singleton, ← ih]
    have hc : ((l ++ r).all fun y => decide (key y ≤ key x)) =
        (((lastGreatest key l).toList ++ r).all fun y => decide (key y ≤ key x)) := by
      rw [List.all_append, List.all_append]
      congr 1
      cases hg : lastGreatest key l with
      | none =>
        have : l = [] := by
          by_contra hl
          have := isSome_lastGreatest key l hl
          rw [hg] at this
          exact absurd this (by simp)
        subst this; rfl
      | some g =>
        obtain ⟨hgl, hmax⟩ := mem_and_forall_le_of_lastGreatest_eq_some key l g hg
        rw [Bool.eq_iff_iff]
        simp only [Option.toList_some, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true,
          decide_eq_true_eq]
        exact ⟨fun h => h g hgl, fun h y hy => Std.IsPreorder.le_trans _ _ _ (hmax y hy) h⟩
    rw [hc]

/-- The last greatest element of a singleton is its element. -/
theorem lastGreatest_singleton {α : Type} (key : α → List U8) (x : α) :
    lastGreatest key [x] = some x := by
  rw [show [x] = [] ++ [x] from rfl, lastGreatest_append_singleton]
  rfl

/-- The last greatest element of `o.toList` is `o`. -/
theorem lastGreatest_toList {α : Type} (key : α → List U8) (o : Option α) :
    lastGreatest key o.toList = o := by
  cases o with
  | none => rfl
  | some x => exact lastGreatest_singleton key x

/-- `lastGreatest` after `List.map f` is `lastGreatest` with the key composed with `f`, mapped
by `f`. -/
theorem lastGreatest_map {α β : Type} (key : β → List U8) (f : α → β) (l : List α) :
    lastGreatest key (l.map f) = (lastGreatest (key ∘ f) l).map f := by
  unfold lastGreatest
  rw [← List.map_reverse, List.find?_map]
  congr 1
  simp [Function.comp_def, List.all_map]

/-- Specialised to `hasHandshake`: the versions at the indices with the handshake are the versions
with the handshake. -/
theorem map_getElem?_filter_range'_hasHandshake (l : List model.ProtocolVersion) :
    ((List.range' 0 l.length).filter (fun j => (l[j]?).any hasHandshake)).map (fun j => l[j]?) =
      (l.filter hasHandshake).map some := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range'_1_concat, List.filter_append,
      List.map_append, List.filter_append, List.map_append]
    have h1 : (List.range' 0 l.length).filter (fun j => ((l ++ [x])[j]?).any hasHandshake) =
        (List.range' 0 l.length).filter (fun j => (l[j]?).any hasHandshake) := by
      apply List.filter_congr
      intro j hj
      rw [List.mem_range'_1] at hj
      rw [List.getElem?_append_left (by omega)]
    have h2 : ((List.range' 0 l.length).filter (fun j => (l[j]?).any hasHandshake)).map
        (fun j => (l ++ [x])[j]?) =
        ((List.range' 0 l.length).filter (fun j => (l[j]?).any hasHandshake)).map
        (fun j => l[j]?) := by
      apply List.map_congr_left
      intro j hj
      rw [List.mem_filter, List.mem_range'_1] at hj
      rw [List.getElem?_append_left (by omega)]
    rw [h1, h2, ih]
    congr 1
    simp only [Nat.zero_add, List.filter_cons, List.filter_nil,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.any_some]
    cases hasHandshake x <;> simp

end Defs.Handler

namespace Defs.Meta

/-- A version with the same text bytes as a version that fits also fits. -/
theorem versionFits_of_versionBytes_eq {c w : model.ProtocolVersion} (hc : VersionFits c)
    (h : versionBytes w = versionBytes c) : VersionFits w := by
  intro s hs
  subst hs
  have hlen : (versionBytes c).length ≤ Usize.max := by
    cases c with
    | Borrowed b => exact Slice.property b
    | Owned o =>
      have := hc o rfl
      show (utf8Bytes o).length ≤ Usize.max
      rw [Proofs.External.Utf8.utf8Bytes_eq_utf8, Proofs.External.Utf8.length_utf8]; exact this
  have hl := congrArg List.length h
  change (utf8Bytes s).length = _ at hl
  rw [Proofs.External.Utf8.utf8Bytes_eq_utf8, Proofs.External.Utf8.length_utf8] at hl
  show s.utf8ByteSize ≤ Usize.max
  omega

/-- If some version of `l` does not fit, there is a first such index `k`: every version before it
fits. -/
theorem exists_first_not_versionFits (l : List model.ProtocolVersion)
    (h : ¬ ∀ v ∈ l, VersionFits v) :
    ∃ k, ∃ hk : k < l.length, ¬ VersionFits l[k] ∧
      ∀ j (hj : j < k), VersionFits (l[j]'(by omega)) := by
  classical
  have hex : ∃ k, ∃ hk : k < l.length, ¬ VersionFits l[k] := by
    simp only [not_forall] at h
    obtain ⟨v, hv, hnf⟩ := h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
    exact ⟨k, hk, hnf⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj => ?_⟩
  by_contra hc
  exact Nat.find_min hex hj ⟨_, hc⟩

end Defs.Meta

namespace rmcp.model.ProtocolVersion

/-- The derived `Clone` of a `ProtocolVersion` that fits returns the value itself. -/
theorem Insts.CoreCloneClone.clone_eq (pv : model.ProtocolVersion) (h : VersionFits pv) :
    model.ProtocolVersion.Insts.CoreCloneClone.clone pv = ok pv := by
  cases pv with
  | Borrowed b =>
    simp only [model.ProtocolVersion.Insts.CoreCloneClone.clone,
      alloc.borrow.Cow.Insts.CoreCloneClone.clone, bind_ok]
  | Owned o =>
    obtain ⟨s, hs, hsv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreBorrowBorrowStr.borrow_spec o (h o rfl))
    simp only [model.ProtocolVersion.Insts.CoreCloneClone.clone,
      alloc.borrow.Cow.Insts.CoreCloneClone.clone]
    simp only [Str.Insts.AllocBorrowToOwnedString.to_owned, hs, hsv,
      Proofs.External.Utf8.strOfBytes?_utf8, bind_ok]

/-- The derived `PartialEq` of two versions that fit compares their text bytes. -/
theorem Insts.CoreCmpPartialEqProtocolVersion.eq_eq {c w : model.ProtocolVersion}
    (hc : VersionFits c) (hw : VersionFits w) :
    model.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq c w =
      ok (decide (versionBytes w = versionBytes c)) := by
  obtain ⟨s, hs, hsv⟩ := Proofs.Model.Meta.exists_as_str_eq_ok c hc
  obtain ⟨s1, hs1, hs1v⟩ := Proofs.Model.Meta.exists_as_str_eq_ok w hw
  have hs' : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString c =
      ok s := hs
  have hs1' : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString w =
      ok s1 := hs1
  simp only [model.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq,
    alloc.borrow.Cow.Insts.CoreCmpPartialEqCow.eq, hs', hs1', bind_ok,
    Str.Insts.CoreCmpPartialEqStr.eq, hsv, hs1v, ok.injEq]
  exact decide_eq_decide.2 eq_comm

/-- The derived `PartialEq` fails with `maximumSizeExceeded` when the first version fits and the
second does not. -/
theorem Insts.CoreCmpPartialEqProtocolVersion.eq_fail {c w : model.ProtocolVersion}
    (hc : VersionFits c) (hw : ¬ VersionFits w) :
    model.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq c w =
      fail .maximumSizeExceeded := by
  obtain ⟨s, hs, -⟩ := Proofs.Model.Meta.exists_as_str_eq_ok c hc
  have hs' : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString c =
      ok s := hs
  have hw' : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString w =
      fail .maximumSizeExceeded := model.ProtocolVersion.as_str_fail w hw
  simp only [model.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq,
    alloc.borrow.Cow.Insts.CoreCmpPartialEqCow.eq, hs', hw', bind_ok, bind_fail]

/-- `List.anyM` of the derived `PartialEq` against `c` (the loop of `slice.contains`) returns
whether some element has the text of `c`, when every element read before the first match fits. -/
theorem Insts.CoreCmpPartialEqProtocolVersion.anyM_eq_eq (c : model.ProtocolVersion)
    (hc : VersionFits c) :
    ∀ l : List model.ProtocolVersion,
      (∀ v ∈ l.takeWhile (fun w => decide (versionBytes w ≠ versionBytes c)), VersionFits v) →
      List.anyM (model.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq c) l =
        ok (l.any (fun w => decide (versionBytes w = versionBytes c)))
  | [], _ => by rw [List.anyM_nil]; rfl
  | x :: xs, h => by
    rw [List.anyM_cons, List.any_cons]
    by_cases hx : versionBytes x = versionBytes c
    · rw [Insts.CoreCmpPartialEqProtocolVersion.eq_eq hc
        (Defs.Meta.versionFits_of_versionBytes_eq hc hx), bind_tc_ok]
      simp only [hx, decide_true, ite_true, Bool.true_or]
      rfl
    · have hxf : VersionFits x := h x (by simp [hx])
      rw [Insts.CoreCmpPartialEqProtocolVersion.eq_eq hc hxf, bind_tc_ok]
      simp only [hx, decide_false, Bool.false_eq_true, ite_false, Bool.false_or]
      exact Insts.CoreCmpPartialEqProtocolVersion.anyM_eq_eq c hc xs (fun v hv => h v (by
        rw [List.takeWhile_cons_of_pos (by simpa using hx)]; exact List.mem_cons_of_mem _ hv))

/-- `List.anyM` of the derived `PartialEq` against `c` fails with `maximumSizeExceeded` when some
element read before the first match does not fit. -/
theorem Insts.CoreCmpPartialEqProtocolVersion.anyM_eq_fail (c : model.ProtocolVersion)
    (hc : VersionFits c) :
    ∀ l : List model.ProtocolVersion,
      (¬ ∀ v ∈ l.takeWhile (fun w => decide (versionBytes w ≠ versionBytes c)), VersionFits v) →
      List.anyM (model.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.eq c) l =
        fail .maximumSizeExceeded
  | [], h => absurd (fun v hv => by simp at hv) h
  | x :: xs, h => by
    rw [List.anyM_cons]
    by_cases hx : versionBytes x = versionBytes c
    · exact absurd (fun v hv => by simp [hx] at hv) h
    · by_cases hxf : VersionFits x
      · rw [Insts.CoreCmpPartialEqProtocolVersion.eq_eq hc hxf, bind_tc_ok]
        simp only [hx, decide_false, Bool.false_eq_true, ite_false]
        refine Insts.CoreCmpPartialEqProtocolVersion.anyM_eq_fail c hc xs
          (fun hall => h fun v hv => ?_)
        rw [List.takeWhile_cons_of_pos (by simpa using hx), List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hxf
        · exact hall v hv
      · rw [Insts.CoreCmpPartialEqProtocolVersion.eq_fail hc hxf, bind_tc_fail]

end rmcp.model.ProtocolVersion

/-! ## HS04, HS04a–HS04d: protocol-version negotiation (`service/server.rs` lines 456–518;
patched lines 478–577, hunks S1–S3) -/

namespace rmcp.service.server

/-- **Spec theorem for `rmcp::service::server::is_newer_with_initialize`** (HS04d, patch-only)

`true` exactly when the version at `index` has the handshake and either there is no kept index or
the kept version's text is `≤` the current one in byte order (patched lines 565–577, hunk S3: `if
!versions[index].has_initialize() { return false; } match best { Some(best) =>
versions[best].as_str() <= versions[index].as_str(), None => true }`; `PartialOrd::le` of `str` is
the byte order). Premises, both sufficient: (B) `index` and the kept index are in bounds; (P) every
listed version fits (the function reads at most the two). The `_fail` companions give the Rust
panics of the two out-of-bounds indexings. Placement: internal (private, patch-only; called by
HS04c). Restated as `Theorems.server.is_newer_with_initialize`. -/
@[step]
theorem is_newer_with_initialize_spec (versions : Slice model.ProtocolVersion) (index : Usize)
    (best : Option Usize) (h_index : index.val < versions.val.length)
    (h_best : ∀ b : Usize, best = some b → b.val < versions.val.length)
    (h_fits : ∀ v ∈ versions.val, VersionFits v) :
    is_newer_with_initialize versions index best ⦃ (result : Bool) =>
      result =
        ((versions.val[index.val]?).any hasHandshake &&
          best.all (fun b => decide (bytesAt versions.val b.val ≤ bytesAt versions.val index.val))) ⦄ := by
  have hv : versions.val[index.val]? = some (versions.val[index.val]) :=
    List.getElem?_eq_getElem h_index
  have hfi := h_fits _ (List.getElem_mem h_index)
  rw [is_newer_with_initialize, Slice.index_usize_eq_ok versions index h_index, bind_ok,
    Proofs.Model.Initialization.has_initialize_eq _ hfi, bind_ok]
  simp only [hv, Option.any_some, hasHandshake]
  by_cases hh : versionBytes versions.val[index.val] < utf8Bytes "2026-07-28"
  · simp only [hh, decide_true, ite_true, Bool.true_and]
    cases best with
    | none => simp [WP.spec_ok]
    | some b =>
      have hb := h_best b rfl
      obtain ⟨s, hs, hsv⟩ :=
        Proofs.Model.Meta.exists_as_str_eq_ok versions.val[b.val] (h_fits _ (List.getElem_mem hb))
      obtain ⟨s1, hs1, hs1v⟩ :=
        Proofs.Model.Meta.exists_as_str_eq_ok versions.val[index.val] hfi
      simp only [Slice.index_usize_eq_ok versions b hb, bind_ok, hs, hs1,
        Proofs.External.Meta.le_str_eq, WP.spec_ok, Option.all_some, bytesAt,
        List.getElem?_eq_getElem hb, hv, Option.map_some, Option.getD_some, hsv, hs1v,
        Proofs.Model.Initialization.decide_le_eq_not_bytesLt]
  · simp [hh, WP.spec_ok]

/-- **HS04d failure companion**: an `index` out of bounds panics at `versions[index]` (patched
line 570, evaluated first): `fail arrayOutOfBounds`. Not reached from HS04c, which checks
`index >= versions.len()` first. Placement: internal. -/
theorem is_newer_with_initialize_fail_index (versions : Slice model.ProtocolVersion) (index : Usize)
    (best : Option Usize) (h_index : versions.val.length ≤ index.val) :
    is_newer_with_initialize versions index best = fail .arrayOutOfBounds := by
  rw [is_newer_with_initialize, Slice.index_usize_eq_fail versions index h_index, bind_fail]

/-- **HS04d failure companion**: with `index` in bounds, the version there having the handshake,
and a kept index out of bounds, `versions[best]` panics (patched line 574): `fail
arrayOutOfBounds`. Not reached from HS04c, whose kept index is always an earlier index. Premise (P)
as in HS04d. Placement: internal. -/
theorem is_newer_with_initialize_fail_best (versions : Slice model.ProtocolVersion) (index : Usize)
    (b : Usize) (h_index : index.val < versions.val.length)
    (h_fits : ∀ v ∈ versions.val, VersionFits v)
    (h_handshake : (versions.val[index.val]?).any hasHandshake = true)
    (h_best : versions.val.length ≤ b.val) :
    is_newer_with_initialize versions index (some b) = fail .arrayOutOfBounds := by
  have hv : versions.val[index.val]? = some (versions.val[index.val]) :=
    List.getElem?_eq_getElem h_index
  have hfi := h_fits _ (List.getElem_mem h_index)
  simp only [hv, Option.any_some, hasHandshake, decide_eq_true_eq] at h_handshake
  rw [is_newer_with_initialize, Slice.index_usize_eq_ok versions index h_index, bind_ok,
    Proofs.Model.Initialization.has_initialize_eq _ hfi, bind_ok]
  simp only [h_handshake, decide_true, ite_true, Slice.index_usize_eq_fail versions b h_best,
    bind_fail]

/-- **Spec theorem for `rmcp::service::server::newest_index_with_initialize`** (HS04c,
patch-only, `partial_fixpoint`)

The kept index after visiting `index`, `index + 1`, …, `versions.len() - 1` (patched lines 551–563,
hunk S3): the last, in the order "the kept index `best` first, then the visited indices with the
handshake in increasing order", of the candidates whose version text is greatest in byte order
(`Defs.Handler.lastGreatest`); `best` itself is returned when `index ≥ versions.len()`. The kept
index competes whether or not its version has the handshake (HS04d compares its text only).
Premises, both sufficient: (B) a kept index is in bounds; (P) every listed version fits. No premise
on the length of the list (HSD5a): stated exception (W), the stack depth of this recursion (one
frame per visited element in a debug build; the model has no stack). The recursion terminates in the
model (it decreases `versions.len() - index`; Aeneas emits `partial_fixpoint`, which this statement
discharges). Placement: internal (private, patch-only; called by HS04b). Restated as
`Theorems.server.newest_index_with_initialize`. -/
@[step]
theorem newest_index_with_initialize_spec (versions : Slice model.ProtocolVersion) (index : Usize)
    (best : Option Usize) (h_best : ∀ b : Usize, best = some b → b.val < versions.val.length)
    (h_fits : ∀ v ∈ versions.val, VersionFits v) :
    newest_index_with_initialize versions index best ⦃ (result : Option Usize) =>
      result.map (·.val) =
        lastGreatest (bytesAt versions.val)
          (best.toList.map (·.val) ++
            (List.range' index.val (versions.val.length - index.val)).filter
              (fun j => (versions.val[j]?).any hasHandshake)) ⦄ := by
  have hslen : versions.length = versions.val.length := rfl
  have hmax : versions.val.length ≤ Usize.max := Slice.property versions
  obtain ⟨n, hn⟩ : ∃ n, n = versions.val.length - index.val := ⟨_, rfl⟩
  induction n generalizing index best with
  | zero =>
    have hge : index ≥ Slice.len versions := by
      rw [ge_iff_le, UScalar.le_equiv, Slice.len_val, hslen]; omega
    rw [newest_index_with_initialize.eq_1, ite_eq_left hge, WP.spec_ok, ← hn, List.range'_zero,
      List.filter_nil, List.append_nil, ← Option.toList_map, lastGreatest_toList]
  | succ n ih =>
    have hlt : index.val < versions.val.length := by omega
    have hnge : ¬ index ≥ Slice.len versions := by
      rw [ge_iff_le, UScalar.le_equiv, Slice.len_val, hslen]; omega
    obtain ⟨b, hb, hbv⟩ := Proofs.External.WP.exists_ok_of_spec
      (is_newer_with_initialize_spec versions index best hlt h_best h_fits)
    obtain ⟨i1, hi1, hi1v⟩ := Proofs.External.WP.exists_ok_of_spec
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    simp only [UScalar.ofNatCore_val_eq] at hi1v
    have hrange : List.range' index.val (versions.val.length - index.val) =
        index.val :: List.range' i1.val (versions.val.length - i1.val) := by
      rw [hi1v, show versions.val.length - (index.val + 1) = n by omega,
        show versions.val.length - index.val = n + 1 by omega, List.range'_succ]
    rw [newest_index_with_initialize.eq_1, ite_eq_right hnge, hb, bind_ok]
    have hv : versions.val[index.val]? = some (versions.val[index.val]) :=
      List.getElem?_eq_getElem hlt
    by_cases hh : hasHandshake versions.val[index.val] = true
    · have hbb : b = best.all (fun c => decide (bytesAt versions.val c.val ≤
          bytesAt versions.val index.val)) := by
        rw [hbv, hv, Option.any_some, hh, Bool.true_and]
      have hlast : lastGreatest (bytesAt versions.val)
          (best.toList.map (·.val) ++ [index.val]) =
          (if b then some index else best).map (·.val) := by
        rw [lastGreatest_append_singleton, hbb]
        cases best with
        | none => rfl
        | some c =>
          simp only [Option.toList_some, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
            Bool.and_true, Option.all_some]
          split <;> simp [lastGreatest_singleton]
      rw [hrange, List.filter_cons_of_pos (by rw [hv]; exact hh),
        ← List.singleton_append, ← List.append_assoc, lastGreatest_append, hlast]
      cases b with
      | true =>
        simp only [ite_true, hi1, bind_ok]
        refine WP.spec_mono (ih i1 (some index) (by
          intro c hc; cases hc; exact hlt) (by omega)) ?_
        intro r hr; rw [hr]; rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false, hi1, bind_ok]
        refine WP.spec_mono (ih i1 best h_best (by omega)) ?_
        intro r hr; rw [hr, ← Option.toList_map]
    · have hbf : b = false := by
        rw [hbv, hv, Option.any_some]; simp [hh]
      rw [hrange, List.filter_cons_of_neg (by rw [hv]; simpa using hh), hbf]
      simp only [Bool.false_eq_true, ite_false, hi1, bind_ok]
      exact ih i1 best h_best (by omega)

/-- **Spec theorem for `rmcp::service::server::newest_version_with_initialize`** (HS04b)

`Defs.Handler.newestWithHandshake versions`: of the listed versions with the handshake, the last
one whose text is greatest in byte order, the value itself (its clone, equal to it); `none` when no
version has the handshake (upstream lines 511–518: `iter().filter(has_initialize).max_by(|l, r|
l.as_str().cmp(r.as_str())).cloned()`; patched lines 544–549, hunk S3, the same element through
HS04c). Of two versions with the same text the later is returned (`max_by`); both have that text.
Premise (P): every listed version fits. No length premise: exception (W). Placement: internal
(private; called by HS04a). Restated as `Theorems.server.newest_version_with_initialize`. -/
@[step]
theorem newest_version_with_initialize_spec (versions : Slice model.ProtocolVersion)
    (h_fits : ∀ v ∈ versions.val, VersionFits v) :
    newest_version_with_initialize versions ⦃ (result : Option model.ProtocolVersion) =>
      result = newestWithHandshake versions.val ⦄ := by
  have hidx := newest_index_with_initialize_spec versions 0#usize none
    (fun b hb => by cases hb) h_fits
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec hidx
  simp only [Option.toList_none, List.map_nil, List.nil_append, UScalar.ofNatCore_val_eq,
    Nat.sub_zero] at hrv
  have hmap := congrArg (Option.map (fun j => versions.val[j]?)) hrv
  have e : (lastGreatest (bytesAt versions.val)
      ((List.range' 0 versions.val.length).filter
        (fun j => (versions.val[j]?).any hasHandshake))).map (fun j => versions.val[j]?) =
      lastGreatest (fun o => (o.map versionBytes).getD [])
        (((List.range' 0 versions.val.length).filter
          (fun j => (versions.val[j]?).any hasHandshake)).map (fun j => versions.val[j]?)) :=
    (lastGreatest_map (fun o => (o.map versionBytes).getD []) (fun j => versions.val[j]?) _).symm
  rw [e, map_getElem?_filter_range'_hasHandshake, lastGreatest_map] at hmap
  have hkey : ((fun o : Option model.ProtocolVersion => (o.map versionBytes).getD []) ∘ some) =
      versionBytes := rfl
  rw [hkey, Option.map_map] at hmap
  unfold newest_version_with_initialize
  rw [hr, bind_ok]
  cases r with
  | none =>
    simp only [Option.map_none] at hmap
    rw [WP.spec_ok, newestWithHandshake]
    cases hn : lastGreatest versionBytes (versions.val.filter hasHandshake) with
    | none => rfl
    | some v => rw [hn] at hmap; cases hmap
  | some best =>
    simp only [Option.map_some] at hrv hmap
    have hin := (mem_and_forall_le_of_lastGreatest_eq_some _ _ _ hrv.symm).1
    rw [List.mem_filter, List.mem_range'_1] at hin
    have hlt : best.val < versions.val.length := by omega
    have hfit := h_fits _ (List.getElem_mem hlt)
    simp only [Slice.index_usize_eq_ok versions best hlt, bind_ok,
      model.ProtocolVersion.Insts.CoreCloneClone.clone_eq _ hfit, WP.spec_ok, newestWithHandshake]
    cases hn : lastGreatest versionBytes (versions.val.filter hasHandshake) with
    | none => rw [hn] at hmap; cases hmap
    | some v =>
      rw [hn] at hmap
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq,
        List.getElem?_eq_getElem hlt] at hmap
      rw [hmap]

/-- `is_newer_with_initialize` returns when `index` is in bounds and its version fits, and the kept
index, if any, is in bounds with a version that fits. -/
theorem exists_is_newer_with_initialize_eq_ok (versions : Slice model.ProtocolVersion)
    (index : Usize) (best : Option Usize) (h_index : index.val < versions.val.length)
    (h_fi : VersionFits versions.val[index.val])
    (h_best : ∀ b : Usize, best = some b →
      ∃ h : b.val < versions.val.length, VersionFits versions.val[b.val]) :
    ∃ r, is_newer_with_initialize versions index best = ok r := by
  rw [is_newer_with_initialize, Slice.index_usize_eq_ok versions index h_index, bind_ok,
    Proofs.Model.Initialization.has_initialize_eq _ h_fi, bind_ok]
  split
  · cases best with
    | none => exact ⟨true, rfl⟩
    | some b =>
      obtain ⟨hb, hbf⟩ := h_best b rfl
      obtain ⟨s, hs, -⟩ := Proofs.Model.Meta.exists_as_str_eq_ok versions.val[b.val] hbf
      obtain ⟨s1, hs1, -⟩ := Proofs.Model.Meta.exists_as_str_eq_ok versions.val[index.val] h_fi
      simp only [Slice.index_usize_eq_ok versions b hb, bind_ok, hs, hs1,
        Proofs.External.Meta.le_str_eq]
      exact ⟨_, rfl⟩
  · exact ⟨false, rfl⟩

/-- The first version `k` that does not fit makes `newest_index_with_initialize` fail with
`maximumSizeExceeded` from every start index `≤ k` whose kept index is below the start. -/
theorem newest_index_with_initialize_eq_fail (versions : Slice model.ProtocolVersion) (k : Nat)
    (hk : k < versions.val.length) (hkf : ¬ VersionFits versions.val[k])
    (hpre : ∀ j (hj : j < k), VersionFits (versions.val[j]'(by omega))) :
    ∀ n (index : Usize) (best : Option Usize), n = k - index.val → index.val ≤ k →
      (∀ b : Usize, best = some b → b.val < index.val) →
      newest_index_with_initialize versions index best = fail .maximumSizeExceeded := by
  have hslen : versions.length = versions.val.length := rfl
  have hmax : versions.val.length ≤ Usize.max := Slice.property versions
  intro n
  induction n with
  | zero =>
    intro index best hn hle _
    have hik : index.val = k := by omega
    have hnge : ¬ index ≥ Slice.len versions := by
      rw [ge_iff_le, UScalar.le_equiv, Slice.len_val, hslen]; omega
    have hlt : index.val < versions.val.length := by omega
    rw [newest_index_with_initialize.eq_1, ite_eq_right hnge, is_newer_with_initialize,
      Slice.index_usize_eq_ok versions index hlt, bind_ok,
      model.ProtocolVersion.has_initialize_fail _ (by simp only [hik]; exact hkf), bind_fail,
      bind_fail]
  | succ n ih =>
    intro index best hn hle hb
    have hlt : index.val < versions.val.length := by omega
    have hnge : ¬ index ≥ Slice.len versions := by
      rw [ge_iff_le, UScalar.le_equiv, Slice.len_val, hslen]; omega
    obtain ⟨r, hr⟩ :=
      exists_is_newer_with_initialize_eq_ok versions index best hlt (hpre _ (by omega))
      (fun b hbb => ⟨by have := hb b hbb; omega, hpre _ (by have := hb b hbb; omega)⟩)
    obtain ⟨i1, hi1, hi1v⟩ := Proofs.External.WP.exists_ok_of_spec
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    simp only [UScalar.ofNatCore_val_eq] at hi1v
    rw [newest_index_with_initialize.eq_1, ite_eq_right hnge, hr, bind_ok]
    split
    · rw [hi1, bind_ok]
      exact ih i1 (some index) (by omega) (by omega) (fun b hbb => by cases hbb; omega)
    · rw [hi1, bind_ok]
      exact ih i1 best (by omega) (by omega) (fun b hbb => by have := hb b hbb; omega)

/-- **HS04b failure companion (Lean only)**: if some listed version does not fit, the call fails
with `maximumSizeExceeded` (`has_initialize` reads every element, patched line 570 through HS04c
and HS04d; no Rust `String` reaches the bound). With HS04b, the premise (P) of HS04b is exact.
Placement: internal. -/
theorem newest_version_with_initialize_fail (versions : Slice model.ProtocolVersion)
    (h_fits : ¬ ∀ v ∈ versions.val, VersionFits v) :
    newest_version_with_initialize versions = fail .maximumSizeExceeded := by
  obtain ⟨k, hk, hkf, hpre⟩ := Defs.Meta.exists_first_not_versionFits versions.val h_fits
  rw [newest_version_with_initialize,
    newest_index_with_initialize_eq_fail versions k hk hkf hpre (k - 0) 0#usize none (by simp)
      (by simp)
      (fun b hb => by cases hb), bind_fail]

/-- **Spec theorem for `rmcp::service::server::fallback_version`** (HS04a, patch-only)

`Some(preferred_fallback)` when it has the handshake, else the newest listed version with the
handshake (patched lines 528–536, hunk S2; upstream lines 486–490): the preferred fallback is
**not** checked against `server_supported` (bug H50). Premises (P), exact: the preferred fallback
fits (it is read first), and, only when it has no handshake, every listed version fits (all of them
are read). No length premise: exception (W). The `_fail` companion covers the rest. Placement:
internal (private, patch-only; called by HS04). Restated as `Theorems.server.fallback_version`. -/
@[step]
theorem fallback_version_spec (preferred_fallback : model.ProtocolVersion)
    (server_supported : Slice model.ProtocolVersion)
    (h_preferred : VersionFits preferred_fallback)
    (h_supported : hasHandshake preferred_fallback = false →
      ∀ v ∈ server_supported.val, VersionFits v) :
    fallback_version preferred_fallback server_supported ⦃
      (result : Option model.ProtocolVersion) =>
      result =
        if hasHandshake preferred_fallback then some preferred_fallback
        else newestWithHandshake server_supported.val ⦄ := by
  rw [fallback_version, Proofs.Model.Initialization.has_initialize_eq _ h_preferred, bind_ok]
  have hh : decide (versionBytes preferred_fallback < utf8Bytes "2026-07-28") =
      hasHandshake preferred_fallback := rfl
  rw [hh]
  cases hp : hasHandshake preferred_fallback with
  | true => simp only [ite_true, WP.spec_ok]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact newest_version_with_initialize_spec server_supported (h_supported hp)

/-- **HS04a failure companion (Lean only)**: if the premises of HS04a fail (the preferred
fallback does not fit, or it has no handshake and some listed version does not fit), the call fails
with `maximumSizeExceeded` (`as_str` of an owned text over `usize::MAX` bytes; no Rust `String`
reaches the bound). Placement: internal. -/
theorem fallback_version_fail (preferred_fallback : model.ProtocolVersion)
    (server_supported : Slice model.ProtocolVersion)
    (h : ¬ (VersionFits preferred_fallback ∧
      (hasHandshake preferred_fallback = false → ∀ v ∈ server_supported.val, VersionFits v))) :
    fallback_version preferred_fallback server_supported = fail .maximumSizeExceeded := by
  by_cases hpf : VersionFits preferred_fallback
  · have hh : decide (versionBytes preferred_fallback < utf8Bytes "2026-07-28") =
        hasHandshake preferred_fallback := rfl
    rw [fallback_version, Proofs.Model.Initialization.has_initialize_eq _ hpf, bind_ok, hh]
    cases hp : hasHandshake preferred_fallback with
    | true => exact absurd ⟨hpf, fun h' => by rw [hp] at h'; exact Bool.noConfusion h'⟩ h
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact newest_version_with_initialize_fail server_supported
        (fun hall => h ⟨hpf, fun _ => hall⟩)
  · rw [fallback_version, model.ProtocolVersion.has_initialize_fail _ hpf, bind_fail]

/-- **Spec theorem for `rmcp::service::server::negotiate_protocol_version`** (HS04, bug H50)

In the Rust order of checks (upstream lines 478–509; patched lines 478–498, hunks S1, S2):

1. the client's version has the handshake and some listed version has the same text (line 483;
   `<[T]>::contains` through the derived `PartialEq`, the `PartialEq` of `Cow`: text equality, so
   a borrowed and an owned version with the same text match): `Ok` of the client's version (its
   clone, equal to it);
2. else, the preferred fallback has the handshake (lines 486–488): `Ok(preferred_fallback)`,
   **whether or not it is listed in `server_supported`** (bug H50, recorded behaviour HSR5);
3. else, the newest listed version with the handshake, if any (lines 489, 511–518;
   `Defs.Handler.newestWithHandshake`): `Ok` of it;
4. else `Err` of `ErrorData::unsupported_protocol_version(client_requested, server_supported)`
   (lines 491–500): code `UNSUPPORTED_PROTOCOL_VERSION`, message `"Unsupported protocol version"`,
   data the opaque `ExtModel.unsupportedProtocolVersionData client_requested server_supported`
   (HS05; no-content rule).

The two `tracing` events (the `WARN` before step 4, the `DEBUG` before the `Ok` of steps 2 and 3;
patched `prim`, hunk S1) are `ok ()`; nothing is stated about them. "Handshake" is
`Defs.Handler.hasHandshake`, a byte comparison with `"2026-07-28"` (IR1), so `""` and `"1.0"`
have it.

H50: the doc comment (lines 460–462) says that a server that narrows `server_supported` "is never
made to answer" the initialization request "with a version it cannot serve" (quoted in part); step 2
contradicts lines 460–462 whenever the preferred fallback (the handler's
`get_info().protocol_version`, `handler/server.rs` lines 431–436; the handler response's version at
`service/server.rs` line 699 and `transport/streamable_http_server/tower.rs` line 497) has the
handshake and is not listed; even an empty list gives `Ok(preferred_fallback)` (patch-02 test
`hs_negotiate_prefers_handshake_fallback`). The corollary
`negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem` states it. Lines 466–470 of the same
comment say that `preferred_fallback` "is honored only when it has" a handshake "of its own" (quoted
in part): read as "exactly when", that is step 2 and contradicts lines 460–462; read literally (a
necessary condition) it agrees with them (classification stays with the owner). Scope: only a
revision pinned by `get_info()` (or the handler's response) that has the handshake can come back
unlisted. With the default `protocol_version` (`LATEST` = `V_2026_07_28`, which has no handshake;
`model.rs` lines 156–159, 176, 1298–1300, 1591–1594), the handler's own negotiation
(`handler/server.rs` line 432) never takes step 2
(`negotiate_protocol_version_mem_of_hasHandshake_eq_false`), and the second negotiation with the
handler's response (`service/server.rs` lines 699–703, `transport/streamable_http_server/tower.rs`
lines 497–501, which pass the response's version as `preferred_fallback`) takes it only with that
listed version, so the narrowing holds (HS04 applied twice; the composition is not a statement). H50
is realistic: the doc of `LATEST_WITH_INITIALIZE` (`model.rs` lines 188–194) recommends naming it, a
handshake version, as the version a server answers the initialization request with. Agent-safety
note: an operator who removes a handshake revision from `supported_protocol_versions` while
`get_info()` still pins it (for example one whose semantics a host or agent should not rely on) is
not protected; the client and the LLM host above it are told the removed revision was agreed.

Premises (P), exact (the versions read depend on the path): the client's version fits; if it has the
handshake, every listed version before the first one with its text fits (those `contains`
dereferences before it stops; the first match is dereferenced too and fits, its text being the
client's); if step 1 is not taken, the preferred fallback fits, and if it has no handshake, every
listed version fits. The `_fail` companion covers the rest; the corollary
`negotiate_protocol_version_spec_of_fits` takes the simpler "every version fits". No length premise
(HSD5a): stated exception (W), the stack depth of the patch-22 recursion (steps 3 and 4 visit the
whole list). Placement: internal (`pub(crate)`). Restated as
`Theorems.server.negotiate_protocol_version`. -/
@[step]
theorem negotiate_protocol_version_spec (client_requested : model.ProtocolVersion)
    (preferred_fallback : model.ProtocolVersion) (server_supported : Slice model.ProtocolVersion)
    (h_client : VersionFits client_requested)
    (h_contains : hasHandshake client_requested = true →
      ∀ v ∈ server_supported.val.takeWhile
        (fun w => decide (versionBytes w ≠ versionBytes client_requested)), VersionFits v)
    (h_preferred : ¬ (hasHandshake client_requested = true ∧
        ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested) →
      VersionFits preferred_fallback)
    (h_supported : ¬ (hasHandshake client_requested = true ∧
        ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested) →
      hasHandshake preferred_fallback = false → ∀ v ∈ server_supported.val, VersionFits v) :
    negotiate_protocol_version client_requested preferred_fallback server_supported ⦃
      (result : core.result.Result model.ProtocolVersion model.ErrorData) =>
      if hasHandshake client_requested = true ∧
          ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested then
        result = .Ok client_requested
      else if hasHandshake preferred_fallback = true then
        result = .Ok preferred_fallback
      else
        match newestWithHandshake server_supported.val with
        | some v => result = .Ok v
        | none =>
          result =
            .Err
              { code := model.ErrorCode.UNSUPPORTED_PROTOCOL_VERSION,
                message := .Borrowed (toStr "Unsupported protocol version"),
                data :=
                  some (ExtModel.unsupportedProtocolVersionData client_requested
                    server_supported.val) } ⦄ := by
  have hhc : decide (versionBytes client_requested < utf8Bytes "2026-07-28") =
      hasHandshake client_requested := rfl
  rw [negotiate_protocol_version, Proofs.Model.Initialization.has_initialize_eq _ h_client,
    bind_ok, hhc]
  -- `hfb` restates the generated body of `negotiate_protocol_version` after the first check (the
  -- `do` block from `fallback_version` on, as in `formal/translation/`); update it when the
  -- translation of that body changes.
  have hfb : ∀ (hs1 : ¬ (hasHandshake client_requested = true ∧
        ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested)),
      (do
        let fallback ← fallback_version preferred_fallback server_supported
        match fallback with
        | none => do
          service.server.prim.warn_no_initialize_version client_requested
          let pv ← model.ProtocolVersion.Insts.CoreCloneClone.clone client_requested
          let ed ← model.ErrorData.unsupported_protocol_version pv server_supported
          ok (core.result.Result.Err ed)
        | some pv => do
          service.server.prim.debug_fallback client_requested pv
          ok (core.result.Result.Ok pv)) ⦃
        (result : core.result.Result model.ProtocolVersion model.ErrorData) =>
        if hasHandshake preferred_fallback = true then
          result = .Ok preferred_fallback
        else
          match newestWithHandshake server_supported.val with
          | some v => result = .Ok v
          | none =>
            result =
              .Err
                { code := model.ErrorCode.UNSUPPORTED_PROTOCOL_VERSION,
                  message := .Borrowed (toStr "Unsupported protocol version"),
                  data :=
                    some (ExtModel.unsupportedProtocolVersionData client_requested
                      server_supported.val) } ⦄ := by
    intro hs1
    obtain ⟨fb, hfbe, hfbv⟩ := Proofs.External.WP.exists_ok_of_spec
      (fallback_version_spec preferred_fallback server_supported (h_preferred hs1)
        (h_supported hs1))
    rw [hfbe, bind_ok, hfbv]
    cases hp : hasHandshake preferred_fallback with
    | true =>
      simp only [ite_true, service.server.prim.debug_fallback, bind_ok, WP.spec_ok]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases newestWithHandshake server_supported.val with
      | some v => simp only [service.server.prim.debug_fallback, bind_ok, WP.spec_ok]
      | none =>
        simp only [service.server.prim.warn_no_initialize_version, bind_ok,
          model.ProtocolVersion.Insts.CoreCloneClone.clone_eq _ h_client]
        obtain ⟨ed, hed, hedv⟩ := Proofs.External.WP.exists_ok_of_spec
          (model.ErrorData.unsupported_protocol_version_spec client_requested server_supported)
        rw [hed, bind_ok, WP.spec_ok, hedv]
  cases hc : hasHandshake client_requested with
  | true =>
    have hcont :=
      model.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.anyM_eq_eq client_requested
        h_client server_supported.val (h_contains hc)
    simp only [ite_true, core.slice.Slice.contains, hcont, bind_ok]
    by_cases hex : ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested
    · have hany : server_supported.val.any
          (fun w => decide (versionBytes w = versionBytes client_requested)) = true := by
        simpa using hex
      simp only [hany, ite_true, model.ProtocolVersion.Insts.CoreCloneClone.clone_eq _ h_client,
        bind_ok, WP.spec_ok, true_and, hex]
    · have hany : server_supported.val.any
          (fun w => decide (versionBytes w = versionBytes client_requested)) = false := by
        simpa using hex
      have hs1 : ¬ (hasHandshake client_requested = true ∧
          ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested) :=
        fun h => hex h.2
      simp only [hany, Bool.false_eq_true, ite_false, true_and, hex]
      exact hfb hs1
  | false =>
    have hs1 : ¬ (false = true ∧
        ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested) :=
      fun h => Bool.noConfusion h.1
    simp only [Bool.false_eq_true, ite_false, false_and]
    exact hfb (by rw [hc]; exact hs1)

/-- **HS04 failure companion (Lean only)**: if the premises of HS04 fail, the call fails with
`maximumSizeExceeded` (the `as_str` of an owned version text over `usize::MAX` bytes, inside
`has_initialize`, `contains` or `newest_version_with_initialize`; no Rust `String` reaches the
bound). Placement: internal. -/
theorem negotiate_protocol_version_fail (client_requested : model.ProtocolVersion)
    (preferred_fallback : model.ProtocolVersion) (server_supported : Slice model.ProtocolVersion)
    (h : ¬ (VersionFits client_requested ∧
      (hasHandshake client_requested = true →
        ∀ v ∈ server_supported.val.takeWhile
          (fun w => decide (versionBytes w ≠ versionBytes client_requested)), VersionFits v) ∧
      (¬ (hasHandshake client_requested = true ∧
          ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested) →
        VersionFits preferred_fallback ∧
        (hasHandshake preferred_fallback = false → ∀ v ∈ server_supported.val, VersionFits v)))) :
    negotiate_protocol_version client_requested preferred_fallback server_supported =
      fail .maximumSizeExceeded := by
  by_cases hcf : VersionFits client_requested
  · have hhc : decide (versionBytes client_requested < utf8Bytes "2026-07-28") =
        hasHandshake client_requested := rfl
    rw [negotiate_protocol_version, Proofs.Model.Initialization.has_initialize_eq _ hcf,
      bind_ok, hhc]
    by_cases htw : hasHandshake client_requested = true →
        ∀ v ∈ server_supported.val.takeWhile
          (fun w => decide (versionBytes w ≠ versionBytes client_requested)), VersionFits v
    · have hrest : ¬ (¬ (hasHandshake client_requested = true ∧
          ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested) →
          VersionFits preferred_fallback ∧
          (hasHandshake preferred_fallback = false →
            ∀ v ∈ server_supported.val, VersionFits v)) :=
        fun hr => h ⟨hcf, htw, hr⟩
      rw [not_imp] at hrest
      obtain ⟨hs1, hpf⟩ := hrest
      have hfb := fallback_version_fail preferred_fallback server_supported hpf
      cases hc : hasHandshake client_requested with
      | true =>
        have hcont := model.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.anyM_eq_eq
          client_requested hcf server_supported.val (htw hc)
        have hany : server_supported.val.any
            (fun w => decide (versionBytes w = versionBytes client_requested)) = false := by
          have : ¬ ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested :=
            fun hex => hs1 ⟨hc, hex⟩
          simpa using this
        simp only [ite_true, core.slice.Slice.contains, hcont, bind_ok, hany, Bool.false_eq_true,
          ite_false, hfb, bind_fail]
      | false =>
        simp only [Bool.false_eq_true, ite_false, hfb, bind_fail]
    · rw [not_imp] at htw
      obtain ⟨hc, hnf⟩ := htw
      simp only [hc, ite_true, core.slice.Slice.contains,
        model.ProtocolVersion.Insts.CoreCmpPartialEqProtocolVersion.anyM_eq_fail client_requested
          hcf server_supported.val hnf,
        bind_fail]
  · rw [negotiate_protocol_version, model.ProtocolVersion.has_initialize_fail _ hcf, bind_fail]

/-- **HS04 under "every version fits"**: the conclusion of HS04 under the simpler premise that the
client's version, the preferred fallback and every listed version fit (met by every Rust value),
which implies the exact premises. No length premise (HSD5a): stated exception (W), the stack depth
of the patch-22 recursion. Placement: internal. Restated as
`Theorems.server.negotiate_protocol_version_of_fits`. -/
theorem negotiate_protocol_version_spec_of_fits (client_requested : model.ProtocolVersion)
    (preferred_fallback : model.ProtocolVersion) (server_supported : Slice model.ProtocolVersion)
    (h_client : VersionFits client_requested) (h_preferred : VersionFits preferred_fallback)
    (h_supported : ∀ v ∈ server_supported.val, VersionFits v) :
    negotiate_protocol_version client_requested preferred_fallback server_supported ⦃
      (result : core.result.Result model.ProtocolVersion model.ErrorData) =>
      if hasHandshake client_requested = true ∧
          ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested then
        result = .Ok client_requested
      else if hasHandshake preferred_fallback = true then
        result = .Ok preferred_fallback
      else
        match newestWithHandshake server_supported.val with
        | some v => result = .Ok v
        | none =>
          result =
            .Err
              { code := model.ErrorCode.UNSUPPORTED_PROTOCOL_VERSION,
                message := .Borrowed (toStr "Unsupported protocol version"),
                data :=
                  some (ExtModel.unsupportedProtocolVersionData client_requested
                    server_supported.val) } ⦄ := by
  exact negotiate_protocol_version_spec client_requested preferred_fallback server_supported
    h_client (fun _ v hv => h_supported v ((List.takeWhile_sublist _).subset hv))
    (fun _ => h_preferred) (fun _ _ => h_supported)

/-- **HS04, bug H50 as a statement**: when step 1 is not taken, the preferred fallback has the
handshake and no listed version has its text, the result is `Ok` of a version that is the preferred
fallback and whose text no listed version has: the server answers the initialization request with a
version outside `server_supported`, contrary to the doc (`service/server.rs` lines 460–462). Example
(FINDINGS H50): `get_info().protocol_version = V_2025_11_25`, `supported_protocol_versions() =
known_up_to(&V_2025_06_18)`, client `"2025-11-25"` (patch-02 test
`hs_negotiate_prefers_handshake_fallback`). Premises: every version fits (P); the premise `h_notMem`
is the bug's situation and is carried into the conclusion. No length premise (HSD5a): stated
exception (W), the stack depth of the patch-22 recursion. Placement: internal. Restated as
`Theorems.server.negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem`. -/
theorem negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem
    (client_requested : model.ProtocolVersion) (preferred_fallback : model.ProtocolVersion)
    (server_supported : Slice model.ProtocolVersion)
    (h_client : VersionFits client_requested) (h_preferred : VersionFits preferred_fallback)
    (h_supported : ∀ v ∈ server_supported.val, VersionFits v)
    (h_step1 : ¬ (hasHandshake client_requested = true ∧
      ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested))
    (h_handshake : hasHandshake preferred_fallback = true)
    (h_notMem : ∀ v ∈ server_supported.val, versionBytes v ≠ versionBytes preferred_fallback) :
    negotiate_protocol_version client_requested preferred_fallback server_supported ⦃
      (result : core.result.Result model.ProtocolVersion model.ErrorData) =>
      ∃ v, result = .Ok v ∧ v = preferred_fallback ∧
        ∀ w ∈ server_supported.val, versionBytes w ≠ versionBytes v ⦄ := by
  refine WP.spec_mono (negotiate_protocol_version_spec_of_fits client_requested preferred_fallback
    server_supported h_client h_preferred h_supported) ?_
  intro r hr
  rw [ite_eq_right h_step1, ite_eq_left h_handshake] at hr
  exact ⟨preferred_fallback, hr, rfl, h_notMem⟩

/-- **HS04, the doc's guarantee when the preferred fallback has no handshake**: then every `Ok`
result has the handshake and is the text of a listed version (steps 1 and 3): every `Ok` answer is
listed in this case (the narrowing can fail only when the preferred fallback has the handshake and
is not listed: H50). This is the case of the default `protocol_version` (`LATEST`, no handshake).
Premises: every version fits (P). No length premise (HSD5a): stated exception (W), the stack depth
of the patch-22 recursion. Placement: internal. Restated as
`Theorems.server.negotiate_protocol_version_mem_of_hasHandshake_eq_false`. -/
theorem negotiate_protocol_version_mem_of_hasHandshake_eq_false
    (client_requested : model.ProtocolVersion) (preferred_fallback : model.ProtocolVersion)
    (server_supported : Slice model.ProtocolVersion)
    (h_client : VersionFits client_requested) (h_preferred : VersionFits preferred_fallback)
    (h_supported : ∀ v ∈ server_supported.val, VersionFits v)
    (h_handshake : hasHandshake preferred_fallback = false) :
    negotiate_protocol_version client_requested preferred_fallback server_supported ⦃
      (result : core.result.Result model.ProtocolVersion model.ErrorData) =>
      ∀ v, result = .Ok v →
        hasHandshake v = true ∧ ∃ w ∈ server_supported.val, versionBytes w = versionBytes v ⦄ := by
  refine WP.spec_mono (negotiate_protocol_version_spec_of_fits client_requested preferred_fallback
    server_supported h_client h_preferred h_supported) ?_
  intro r hr v hv
  split_ifs at hr with h1 h2
  · subst hr
    cases hv
    exact h1
  · rw [h_handshake] at h2; exact absurd h2 Bool.false_ne_true
  · cases hn : newestWithHandshake server_supported.val with
    | none => rw [hn] at hr; simp only at hr; rw [hr] at hv; cases hv
    | some w =>
      rw [hn] at hr; simp only at hr; rw [hr] at hv; cases hv
      obtain ⟨hmem, -⟩ := mem_and_forall_le_of_lastGreatest_eq_some _ _ _ hn
      rw [List.mem_filter] at hmem
      exact ⟨hmem.2, _, hmem.1, rfl⟩

end rmcp.service.server
