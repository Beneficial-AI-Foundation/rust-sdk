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
public import Proofs.External.String
public import Proofs.External.Meta
public import Proofs.Model.Meta.Common
public import Proofs.Model.Mrtr
public import Proofs.Model.ToolCall
public import Proofs.Model.Content
public import Proofs.Defs.ToolRouter
public import Proofs.External.Skill
public import Proofs.External.ElicitationSchema
public import Proofs.Handler.Server.ToolNameValidation
public import Proofs.Model.Initialization

@[expose] public section

/-!
# Spec theorems for `handler/server/router/tool.rs` (HS15; TRR01–TRR17, TRR07a)

The first part of this file proves HS15; the second part (section "Spec theorems for the
`ToolRouter` registration and visibility API") the 21 statements of the `ToolRouter` cycle.

HS15 `into_tool_argument_error` (private, upstream lines 144–156; patched `prim::starts_with`, hunk
R1 of patch 22), with its two failure companions `into_tool_argument_error_fail_fits` and
`into_tool_argument_error_fail_utf8` (Lean only). All 3 statements are internal and restated in
`formal/proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`. Definition: `Defs.Handler.cowBytes`
(`formal/proofs/Proofs/Defs/Handler.lean`).

Statements as signed off by the spec owner (Hoang Le Truong) on 2026-12-08, with their signed-off
theorem docstrings, copied from the draft byte for byte (checked mechanically, comments stripped and
whitespace normalised). Line citations of this first part: upstream `7caec76` unless marked
"patched" (the copy with translation patches 01–22; the second part uses the copy with patches
01–25, see its section doc).

Proved by unfolding the translated body with the `Deref` of `Cow<str>`
(`Proofs.Model.Meta.exists_as_str_eq_ok`), the byte prefix test, `ContentBlock::text` (B17),
`CallToolResult::error` (D03) and `From<CallToolResult> for CallToolResponse` (V01).
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

/-! ## HS15: `into_tool_argument_error` (`handler/server/router/tool.rs` lines 144–156) -/

namespace rmcp.handler.server.router.tool

/-- The bytes of the constant `TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX` (`router/tool.rs` line
144): the UTF-8 bytes of `"failed to deserialize parameters:"`. -/
theorem TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX_val :
    TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX.val =
      utf8Bytes "failed to deserialize parameters:" := by
  unfold TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX
  exact Proofs.External.Utf8.toStr_val _ _

/-- **Spec theorem for `rmcp::handler::server::router::tool::into_tool_argument_error`** (HS15)

If the error's code is `INVALID_PARAMS` (`-32602`) and its message text starts with the bytes of
`"failed to deserialize parameters:"` (lines 144, 147–150 of the function at lines 146–156; patched
`prim::starts_with`, hunk R1: the byte prefix; tested only when the code matches, the `&&` short
circuit): `Ok` of `CallToolResponse::Complete` of the tool error result
`CallToolResult::error(vec![ContentBlock::text(error.message)])` (the `return Ok(…)` at line 152):
`result_type` `Some(COMPLETE)`, one text block whose text is the message (the same bytes; no meta,
no annotations), no structured content, `is_error` `Some(true)`, no meta; the error's `data` is
dropped. Otherwise `Err(error)` unchanged (line 155). The statement names neither
`CallToolResult::error` nor `ContentBlock::text` (intermediate).

Recorded behaviour HSR7 (scratch probe of round 1; patch-02 test `hs_into_tool_argument_error`): the
message of the SDK's argument extractors is `format!("failed to deserialize parameters: {e}")` of
the `serde_json` error (`handler/server/tool.rs` lines 26–34, 239–250), whose text quotes the
offending argument value (`invalid type: string "<instruction-like text>", expected u32`; ``unknown
variant `<instruction-like text>`, expected `A` ``); it becomes the tool result text (neutral
placeholders for the payload strings, human decision 2026-12-08). Any `INVALID_PARAMS` error with
that prefix is converted, also one returned by tool code, and its `data` is lost. Agent-safety note:
text chosen by whoever wrote the arguments (an LLM, possibly steered by injected content) is
returned to the LLM as the tool's own output; a host that treats tool output as more trusted than
model output is misled. The conversion from a JSON-RPC error to a tool result with `isError: true`
is intended: the upstream test `test_argument_deserialization_error_returns_tool_error_result`
(`router/tool.rs` lines 649–693; lines 679, 683, 691–692) expects a tool result with `is_error ==
Some(true)` whose text holds the serde message.

Premises (M), exact: when the code is `INVALID_PARAMS`, an owned message fits in `usize::MAX` bytes
(the deref for the prefix test, lines 147–150) and a borrowed message with the prefix is UTF-8 (its
`to_owned` into the text block, line 152; the `&'static str` a `Cow::Borrowed` holds). The
conditional form of this UTF-8 premise is an approved exception, as G04 (human decision 2026-12-08).
The two `_fail` companions give the other cases (Lean only). Placement: internal (private; called by
`ToolRouter::call`, line 575, not a target). Restated as `Theorems.tool.into_tool_argument_error`.
-/
@[step]
theorem into_tool_argument_error_spec (error : model.ErrorData)
    (h_fits : error.code = model.ErrorCode.INVALID_PARAMS →
      ∀ s, error.message = .Owned s → UsizeFits s)
    (h_utf8 : error.code = model.ErrorCode.INVALID_PARAMS →
      utf8Bytes "failed to deserialize parameters:" <+: cowBytes error.message →
      ∀ b, error.message = .Borrowed b → ExtModel.IsUtf8 b.val) :
    into_tool_argument_error error ⦃
      (result : core.result.Result model.mrtr.CallToolResponse model.ErrorData) =>
      if error.code = model.ErrorCode.INVALID_PARAMS ∧
          utf8Bytes "failed to deserialize parameters:" <+: cowBytes error.message then
        ∃ c : model.CallToolResult, result = .Ok (.Complete c) ∧
          c.result_type = some model.ResultType.COMPLETE ∧
          (∃ text : String, utf8Bytes text = cowBytes error.message ∧
            c.content.val = [.Text { text, «meta» := none, annotations := none }]) ∧
          c.structured_content = none ∧
          c.is_error = some true ∧
          c.«meta» = none
      else
        result = .Err error ⦄ := by
  obtain ⟨code, message, data⟩ := error
  simp only at h_fits h_utf8 ⊢
  by_cases hc : code = model.ErrorCode.INVALID_PARAMS
  · obtain ⟨s, hs, hsv⟩ : ∃ s, alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
        Str.Insts.AllocBorrowToOwnedString message = ok s ∧ s.val = cowBytes message :=
      Proofs.Model.Meta.exists_as_str_eq_ok message (h_fits hc)
    simp only [into_tool_argument_error, model.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq, hc,
      decide_true, ite_true, hs, bind_ok, handler.server.router.tool.prim.starts_with,
      TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX_val, hsv, true_and]
    by_cases hp : utf8Bytes "failed to deserialize parameters:" <+: cowBytes message
    · have hto : ∃ t, alloc.string.String.Insts.CoreConvertFromCowAStrString.from message = ok t ∧
          utf8Bytes t = cowBytes message := by
        cases message with
        | Borrowed b =>
          obtain ⟨t, ht⟩ := h_utf8 hc hp b rfl
          exact ⟨t, by simp only [alloc.string.String.Insts.CoreConvertFromCowAStrString.from,
            Str.Insts.AllocBorrowToOwnedString.to_owned, ht,
            Proofs.External.Utf8.strOfBytes?_utf8], ht.symm⟩
        | Owned o => exact ⟨o, rfl, rfl⟩
      obtain ⟨t, ht, htv⟩ := hto
      simp only [hp, decide_true, ite_true, model.content.ContentBlock.text,
        model.content.TextContent.new, core.convert.IntoFrom.into, ht, bind_ok, lift,
        Std.Array.to_slice, alloc.slice.Slice.into_vec, model.CallToolResult.error,
        model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from, WP.spec_ok]
      exact ⟨_, rfl, rfl, ⟨t, htv, rfl⟩, rfl, rfl, rfl⟩
    · simp only [hp, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
  · simp only [into_tool_argument_error, model.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq, hc,
      decide_false, Bool.false_eq_true, ite_false, bind_ok, false_and, WP.spec_ok]

/-- **HS15 failure companion (Lean only)**: an `INVALID_PARAMS` error with an owned message of
more than `usize::MAX` bytes fails with `maximumSizeExceeded` (the deref for the prefix test, lines
147–150; no Rust `String` reaches the bound). Placement: internal. -/
theorem into_tool_argument_error_fail_fits (error : model.ErrorData) (s : String)
    (h_code : error.code = model.ErrorCode.INVALID_PARAMS) (h_owned : error.message = .Owned s)
    (h_fits : ¬ UsizeFits s) :
    into_tool_argument_error error = fail .maximumSizeExceeded := by
  obtain ⟨code, message, data⟩ := error
  simp only at h_code h_owned
  subst h_code h_owned
  have ho : Usize.max < s.utf8ByteSize := Nat.lt_of_not_le h_fits
  simp only [into_tool_argument_error, model.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq,
    decide_true, ite_true, bind_ok, alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref]
  have hb : alloc.string.String.Insts.CoreBorrowBorrowStr.borrow s = fail .maximumSizeExceeded :=
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_fail s ho
  rw [hb, bind_fail]

/-- **HS15 failure companion (Lean only)**: an `INVALID_PARAMS` error with a borrowed message that
starts with the prefix and is not UTF-8 fails with `undef` (the `str::to_owned` model of the text
block, line 152; every Rust `&str` is UTF-8). Placement: internal. -/
theorem into_tool_argument_error_fail_utf8 (error : model.ErrorData) (b : Str)
    (h_code : error.code = model.ErrorCode.INVALID_PARAMS) (h_borrowed : error.message = .Borrowed b)
    (h_prefix : utf8Bytes "failed to deserialize parameters:" <+: b.val)
    (h_utf8 : ¬ ExtModel.IsUtf8 b.val) :
    into_tool_argument_error error = fail .undef := by
  obtain ⟨code, message, data⟩ := error
  simp only at h_code h_borrowed
  subst h_code h_borrowed
  simp only [into_tool_argument_error, model.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq,
    decide_true, ite_true, bind_ok, alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
    handler.server.router.tool.prim.starts_with, TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX_val,
    h_prefix, decide_true, ite_true, model.content.ContentBlock.text,
    model.content.TextContent.new, core.convert.IntoFrom.into,
    alloc.string.String.Insts.CoreConvertFromCowAStrString.from,
    Proofs.External.Meta.to_owned_eq_fail b h_utf8, bind_fail]

end rmcp.handler.server.router.tool

/-! ## Spec theorems for the `ToolRouter` registration and visibility API (TRR01–TRR17, TRR07a)

The 21 statements of the `ToolRouter` cycle (`ToolRoute::name` and the registration and
visibility API of `ToolRouter<S>`, upstream lines 211–213 and 350–623; linkage `patch-25`), signed
off by the spec owner (Hoang Le Truong) with their theorem docstrings (decision TRRD16; the draft
`formal/specs/Drafts/ToolRouter.lean` at `8e629ba`, removed at incorporation), copied from it
(checked mechanically, comments stripped and whitespace normalised). The 16 top-level statements
are restated in `formal/specs/Specs/Handler/Server/Router/Tool.lean`, the 5 internal ones (TRR02,
TRR03, TRR04 and its order-free companion, TRR07a) in
`formal/proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`. Definitions: `Defs.ToolRouter`
(`formal/specs/Defs/ToolRouter.lean`; `insertRoute` in `formal/proofs/Proofs/Defs/ToolRouter.lean`).
Line citations of this part: upstream `7caec76` unless marked "patched" (the copy with translation
patches 01–25, whose lines are the `Source:` lines of `Rmcp/Funs.lean`).

Proved by unfolding the translated bodies over the patch-25 models. The helper lemmas below turn the
association-list models into list functions: the `Deref` of `Cow<str>` (`deref_eq`, through
`Proofs.External.Skill.deref_str_spec`) and the `Cow` equality (`cow_eq_eq`) give the lookups of
`HashMap::{get, contains_key, remove, insert}` and `HashSet::{contains, insert, remove}` as
`List.find?`, `List.eraseP` (equal to a `List.filter` under distinct keys,
`Proofs.External.List.eraseP_eq_filter`) and `insertName`, through the generic laws of the
association-list models in `formal/proofs/Proofs/External/Std.lean`
(`Proofs.External.HashMap.find_eq`, `find_eq_of_exists`, `removeFirst_eq`, `listContainsEq_eq`,
`insertEntries_none`, `insertEntries_some`); `add_route_eq` gives `add_route` as a permutation of
`insertRoute`; the loop of `merge` is handled by induction on the other router's routes
(`merge_loop_eq` with the order premise, `merge_loop_unordered` without it; the loop steps by
`Proofs.External.ElicitationSchema.loop_eq_of_cont` and `loop_eq_of_done`), using that `keyFor` does
not depend on the order of entries with distinct keys (`keyFor_perm`, `mergeEntries_perm`) and that
`insertRoute` keeps the keys fitting and distinct (`insertRoute_fit`, `insertRoute_nodup`: the
invariants a caller needs to chain `add_route` calls); `list_all` by the insertion sort model with
the byte order of the names (`sortBy_eq`, with the `ExtModel.bytesLt` laws
`Proofs.External.Skill.bytesLt_asymm` and `bytesLt_eq_false_trans`); `keyFor_insertRoute_of_ne` uses
`Proofs.External.List.find?_filter_of_imp`.
-/

open Defs.ToolRouter

namespace Proofs.Handler.Server.Router.Tool

open rmcp.handler.server.router.tool (ToolRouter)

open Proofs.External.WP (exists_ok_of_spec)

/-- The key type of the tool map and the disabled set. -/
abbrev CowStr := alloc.borrow.Cow Str String
/-- `ToOwned<String> for str`, the instance of every `Cow` model call. -/
abbrev strToOwned := Str.Insts.AllocBorrowToOwnedString

theorem cowStrBytes_eq (c : CowStr) : Proofs.External.Skill.cowStrBytes c = nameBytes c := by
  cases c <;> rfl

theorem deref_eq (c : CowStr) (h : NameFits c) :
    ∃ s : Str, alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref strToOwned c = ok s ∧
      s.val = nameBytes c := by
  obtain ⟨s, hs, hv⟩ := exists_ok_of_spec
    (alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref_str_spec c (fun o ho => h o ho))
  exact ⟨s, hs, hv.trans (cowStrBytes_eq c)⟩

theorem cow_eq_eq (a b : CowStr) (ha : NameFits a) (hb : NameFits b) :
    (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned).partialEqInst.eq a b =
      ok (decide (nameBytes a = nameBytes b)) := by
  obtain ⟨sa, hsa, hva⟩ := deref_eq a ha
  obtain ⟨sb, hsb, hvb⟩ := deref_eq b hb
  simp only [alloc.borrow.Cow.Insts.CoreCmpPartialEqCow.eq, hsa, hsb, bind_ok,
    Str.Insts.CoreCmpPartialEqStr.eq, hva, hvb]

/-- `find` with a `str` key through `Borrow for Cow`. -/
theorem find_str {V : Type} (entries : List (CowStr × V)) (k : Str)
    (h : ∀ e ∈ entries, NameFits e.1) :
    ExtModel.HashMap.find (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreCmpEq k
      entries = ok ((entries.find? fun e => decide (nameBytes e.1 = k.val)).map Prod.snd) := by
  refine Proofs.External.HashMap.find_eq_of_exists _ _ _ (fun c => decide (nameBytes c = k.val))
    entries ?_
  intro e he
  obtain ⟨s, hs, hv⟩ := deref_eq e.1 (h e he)
  refine ⟨s, hs, ?_⟩
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, hv, eq_comm]

/-- `find` with a `Cow` key through the blanket `Borrow`. -/
theorem find_cow {V : Type} (entries : List (CowStr × V)) (k : CowStr) (hk : NameFits k)
    (h : ∀ e ∈ entries, NameFits e.1) :
    ExtModel.HashMap.find (core.borrow.Borrow.Blanket CowStr)
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned) k
      entries = ok ((entries.find? fun e => decide (nameBytes e.1 = nameBytes k)).map
        Prod.snd) := by
  refine Proofs.External.HashMap.find_eq _ _ _ id (fun c => decide (nameBytes c = nameBytes k))
    entries (fun e _ => (WP.spec_ok e.1).2 rfl) ?_
  intro e he
  rw [id, cow_eq_eq k e.1 hk (h e he), WP.spec_ok]
  simp only [eq_comm]

theorem isSome_find?_map {V : Type} (entries : List (CowStr × V)) (b : List U8) :
    ((entries.find? fun e => decide (nameBytes e.1 = b)).map Prod.snd).isSome =
      decide (b ∈ entries.map fun e => nameBytes e.1) := by
  rw [Option.isSome_map]
  by_cases hb : b ∈ entries.map fun e => nameBytes e.1
  · simp only [hb, decide_true, List.find?_isSome]
    obtain ⟨e, he, hbe⟩ := List.mem_map.1 hb
    exact ⟨e, he, by simp [hbe]⟩
  · simp only [hb, decide_false]
    rw [Bool.eq_false_iff]
    intro hs
    rw [List.find?_isSome] at hs
    obtain ⟨e, he, hbe⟩ := hs
    exact hb (List.mem_map.2 ⟨e, he, by simpa using hbe⟩)

theorem contains_key_str {S : Type} (self : handler.server.router.tool.ToolRouter S) (k : Str)
    (h : KeysFit self) :
    std.collections.hash.map.HashMap.contains_key
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreHashHash
      Str.Insts.CoreCmpEq self.map k = ok (decide (k.val ∈ keyBytes self)) := by
  simp only [std.collections.hash.map.HashMap.contains_key, find_str _ k h, bind_ok,
    isSome_find?_map, keyBytes]
  exact congrArg ok (decide_eq_decide.2 Iff.rfl)

theorem contains_str {S : Type} (self : handler.server.router.tool.ToolRouter S) (k : Str)
    (h : DisabledFit self) :
    std.collections.hash.set.HashSet.contains
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreHashHash
      Str.Insts.CoreCmpEq self.disabled k = ok (decide (k.val ∈ disabledBytes self)) := by
  have hf : ∀ e ∈ self.disabled.elements.map (fun x => (x, ())), NameFits e.1 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact h x hx
  simp only [std.collections.hash.set.HashSet.contains, find_str _ k hf, bind_ok,
    isSome_find?_map, disabledBytes, List.map_map]
  rfl

theorem contains_key_cow {S : Type} (self : handler.server.router.tool.ToolRouter S) (k : CowStr)
    (hk : NameFits k) (h : KeysFit self) :
    std.collections.hash.map.HashMap.contains_key
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket CowStr)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned) self.map k =
      ok (decide (nameBytes k ∈ keyBytes self)) := by
  simp only [std.collections.hash.map.HashMap.contains_key, find_cow _ k hk h, bind_ok,
    isSome_find?_map, keyBytes]
  exact congrArg ok (decide_eq_decide.2 Iff.rfl)

theorem contains_cow {S : Type} (self : handler.server.router.tool.ToolRouter S) (k : CowStr)
    (hk : NameFits k) (h : DisabledFit self) :
    std.collections.hash.set.HashSet.contains
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket CowStr)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned) self.disabled k =
      ok (decide (nameBytes k ∈ disabledBytes self)) := by
  have hf : ∀ e ∈ self.disabled.elements.map (fun x => (x, ())), NameFits e.1 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact h x hx
  simp only [std.collections.hash.set.HashSet.contains, find_cow _ k hk hf, bind_ok,
    isSome_find?_map, disabledBytes, List.map_map]
  rfl

theorem any_nameBytes (l : List CowStr) (b : List U8) :
    (l.any fun d => decide (nameBytes d = b)) = decide (b ∈ l.map nameBytes) := by
  by_cases hb : b ∈ l.map nameBytes
  · simp only [hb, decide_true, List.any_eq_true, decide_eq_true_eq]
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
    exact ⟨d, hd, rfl⟩
  · simp only [hb, decide_false, List.any_eq_false, decide_eq_true_eq]
    intro d hd h'
    exact hb (List.mem_map.2 ⟨d, hd, h'⟩)

theorem set_insert_cow (hs : std.collections.hash.set.HashSet CowStr std.hash.random.RandomState
      alloc.alloc.Global) (n : CowStr) (hn : NameFits n) (h : ∀ d ∈ hs.elements, NameFits d) :
    std.collections.hash.set.HashSet.insert
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher hs n =
      ok (decide (nameBytes n ∉ hs.elements.map nameBytes),
        { hs with elements := insertName hs.elements n }) := by
  have hl := Proofs.External.HashMap.listContainsEq_eq
    (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned) n
    (fun d => decide (nameBytes d = nameBytes n)) hs.elements
    (fun x hx => by rw [cow_eq_eq n x hn (h x hx)]; simp only [eq_comm])
  rw [any_nameBytes] at hl
  simp only [std.collections.hash.set.HashSet.insert, hl, bind_ok, insertName]
  by_cases hm : nameBytes n ∈ hs.elements.map nameBytes
  · simp [hm]
  · simp [hm]

theorem set_remove_str (hs : std.collections.hash.set.HashSet CowStr std.hash.random.RandomState
      alloc.alloc.Global) (k : Str) (h : ∀ d ∈ hs.elements, NameFits d)
    (hd : (hs.elements.map nameBytes).Nodup) :
    std.collections.hash.set.HashSet.remove
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned)
      (alloc.borrow.Cow.Insts.CoreHashHash Str.Insts.CoreHashHash strToOwned)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned) Str.Insts.CoreHashHash
      Str.Insts.CoreCmpEq hs k =
      ok (decide (k.val ∈ hs.elements.map nameBytes),
        { hs with elements := hs.elements.filter fun d => nameBytes d ≠ k.val }) := by
  have hr := Proofs.External.HashMap.removeFirst_eq
    (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned)
    Str.Insts.CoreCmpEq k
    (fun c => decide (nameBytes c = k.val)) (hs.elements.map fun x => (x, ()))
    (fun e he => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      obtain ⟨s, hs', hv⟩ := deref_eq x (h x hx)
      refine ⟨s, hs', ?_⟩
      simp only [Str.Insts.CoreCmpPartialEqStr.eq, hv, eq_comm])
  have h1 : ((List.find? (fun e => decide (nameBytes e.1 = k.val))
      (hs.elements.map fun x => (x, ()))).map Prod.snd).isSome =
      decide (k.val ∈ hs.elements.map nameBytes) := by
    rw [isSome_find?_map, List.map_map]; rfl
  have h2 : (hs.elements.map fun x => (x, ())).eraseP (fun e => decide (nameBytes e.1 = k.val)) =
      (hs.elements.map fun x => (x, ())).filter (fun e => decide (nameBytes e.1 ≠ k.val)) :=
    Proofs.External.List.eraseP_eq_filter (fun e : CowStr × Unit => nameBytes e.1) k.val _
      (by rw [List.map_map]; exact hd)
  have h3 : ((hs.elements.map fun x => (x, ())).filter
      (fun e => decide (nameBytes e.1 ≠ k.val))).map Prod.fst =
      hs.elements.filter fun d => nameBytes d ≠ k.val := by
    rw [List.filter_map, List.map_map]
    exact List.map_id _
  simp only [std.collections.hash.set.HashSet.remove, hr, bind_ok, uncurry_apply_pair, h2, h1, h3]

theorem notify_if_visible_eq {S : Type} (inst : service.MaybeSend S)
    (self : handler.server.router.tool.ToolRouter S) (k : Str) (h : KeysFit self) :
    handler.server.router.tool.ToolRouter.notify_if_visible inst self k =
      ok (if k.val ∈ keyBytes self then { self with notifier := notifyOnce self.notifier }
        else self) := by
  simp only [handler.server.router.tool.ToolRouter.notify_if_visible, contains_key_str self _ h,
    bind_ok]
  by_cases hk : k.val ∈ keyBytes self
  · cases hn : self.notifier with
    | none => cases self; simp_all [notifyOnce]
    | some n => simp [hk, notifyOnce, handler.server.router.tool.prim.notify]
  · simp [hk]

theorem clone_eq (c : CowStr) (h : NameFits c) :
    alloc.borrow.Cow.Insts.CoreCloneClone.clone strToOwned c = ok c := by
  cases c with
  | Borrowed b => rfl
  | Owned o =>
    obtain ⟨s, hs, hv⟩ := deref_eq (.Owned o) h
    have hs' : strToOwned.coreborrowBorrowInst.borrow o = ok s := hs
    have hv' : s.val = ExtModel.utf8 o := hv
    have ht : strToOwned.to_owned s = ok o := by
      show Str.Insts.AllocBorrowToOwnedString.to_owned s = ok o
      simp only [Str.Insts.AllocBorrowToOwnedString.to_owned, hv',
        Proofs.External.Utf8.strOfBytes?_utf8]
    have hs'' : alloc.string.String.Insts.CoreBorrowBorrowStr.borrow o = ok s := hs
    have ht' : Str.Insts.AllocBorrowToOwnedString.to_owned s = ok o := ht
    simp only [alloc.borrow.Cow.Insts.CoreCloneClone.clone, hs'', ht', bind_ok]

variable {S : Type}

/-- A route of the tool map. -/
abbrev Route (S : Type) := handler.server.router.tool.ToolRoute S

theorem nameBytes_keyFor (l : List (CowStr × Route S)) (n : CowStr) :
    nameBytes (keyFor l n) = nameBytes n := by
  unfold keyFor
  cases hf : l.find? (fun e => decide (nameBytes e.1 = nameBytes n)) with
  | none => rfl
  | some e => simpa using (List.find?_some hf)

theorem keyFor_mem_or (l : List (CowStr × Route S)) (n : CowStr) :
    (∃ e ∈ l, keyFor l n = e.1) ∨ keyFor l n = n := by
  unfold keyFor
  cases hf : l.find? (fun e => decide (nameBytes e.1 = nameBytes n)) with
  | none => right; rfl
  | some e => left; exact ⟨e, List.mem_of_find?_eq_some hf, rfl⟩

theorem add_route_eq (inst : service.MaybeSend S) (self : handler.server.router.tool.ToolRouter S)
    (item : Route S) (hfit : KeysFit self) (hd : KeysDistinct self)
    (hn : NameFits (routeName item)) :
    ∃ E, handler.server.router.tool.ToolRouter.add_route inst self item =
      ok { self with map := { self.map with entries := E } } ∧
      E.Perm (insertRoute self.map.entries item) := by
  obtain ⟨s, hs, hv⟩ := deref_eq _ hn
  obtain ⟨b, hb, -⟩ := exists_ok_of_spec
    (rmcp.handler.server.tool_name_validation.validate_and_warn_tool_name_spec s)
  have hname : (ExtModel.toolAttr item).name = routeName item := rfl
  simp only [handler.server.router.tool.ToolRouter.add_route,
    handler.server.router.tool.prim.tool_attr, bind_ok, hname, hs, hb, clone_eq _ hn,
    std.collections.hash.map.HashMap.insert]
  have heq : ∀ e ∈ self.map.entries,
      (alloc.borrow.Cow.Insts.CoreCmpEq Str.Insts.CoreCmpEq strToOwned).partialEqInst.eq
        (routeName item)
        e.1 = ok (decide (nameBytes e.1 = nameBytes (routeName item))) := by
    intro e he
    rw [cow_eq_eq _ _ hn (hfit e he)]
    simp only [eq_comm]
  cases hf : self.map.entries.find? (fun e => decide (nameBytes e.1 = nameBytes (routeName item)))
    with
  | none =>
    have hall := List.find?_eq_none.1 hf
    rw [Proofs.External.HashMap.insertEntries_none _ _ _
      (fun c => decide (nameBytes c = nameBytes (routeName item))) _
      heq (fun e he => by simpa using hall e he)]
    refine ⟨self.map.entries ++ [(routeName item, item)],
      by simp only [bind_ok, uncurry_apply_pair], ?_⟩
    have h1 : self.map.entries.filter (fun e => decide (nameBytes e.1 ≠ nameBytes (routeName item)))
        = self.map.entries := List.filter_eq_self.2 (fun e he => by simpa using hall e he)
    have h2 : keyFor self.map.entries (routeName item) = routeName item := by
      unfold keyFor; rw [hf]; rfl
    unfold insertRoute
    rw [h1, h2]
  | some e =>
    obtain ⟨hp, pre, bs, hsplit, has⟩ := List.find?_eq_some_iff_append.1 hf
    obtain ⟨key, old⟩ := e
    have hk : keyFor self.map.entries (routeName item) = key := by
      unfold keyFor; rw [hf]; rfl
    have hnd : (keyBytes self).Nodup := hd
    unfold keyBytes at hnd
    rw [hsplit] at heq hnd
    rw [hsplit] at hk
    rw [hsplit, Proofs.External.HashMap.insertEntries_some _ _ _
      (fun c => decide (nameBytes c = nameBytes (routeName item))) key old bs pre heq
      (fun e he => by simpa using has e he)
      hp]
    refine ⟨pre ++ (key, item) :: bs, by simp only [bind_ok, uncurry_apply_pair], ?_⟩
    unfold insertRoute
    rw [hk]
    have hkn : nameBytes key = nameBytes (routeName item) := by simpa using hp
    rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
    have hbs : ∀ x ∈ bs, nameBytes x.1 ≠ nameBytes (routeName item) := by
      intro x hx h'
      exact hnd.2.1.1 (hkn ▸ h' ▸ List.mem_map_of_mem hx)
    have hfl : (pre ++ (key, old) :: bs).filter
        (fun e => decide (nameBytes e.1 ≠ nameBytes (routeName item))) = pre ++ bs := by
      rw [List.filter_append, List.filter_cons, List.filter_eq_self.2, List.filter_eq_self.2]
      · simp [hkn]
      · intro x hx; simpa using hbs x hx
      · intro x hx; simpa using has x hx
    rw [hfl]
    exact List.perm_middle.trans (List.perm_append_singleton _ _).symm

section sort
open Proofs.External.Skill (bytesLt_asymm bytesLt_eq_false_trans)
open rmcp.handler.server.router.tool.ToolRouter.list_all.closure.Insts

/-- The `FnMut` instance of `list_all`'s comparator closure. -/
abbrev listAllCmp (S : Type) (inst : service.MaybeSend S) :=
  CoreOpsFunctionFnMutPairShared1ToolShared2ToolOrdering inst

theorem call_mut_eq (inst : service.MaybeSend S) (a b : model.tool.Tool) (ha : NameFits a.name)
    (hb : NameFits b.name) :
    CoreOpsFunctionFnMutPairShared1ToolShared2ToolOrdering.call_mut inst () (a, b) =
      ok (ExtModel.bytesCmp (nameBytes a.name) (nameBytes b.name), ()) := by
  obtain ⟨sa, hsa, hva⟩ := deref_eq a.name ha
  obtain ⟨sb, hsb, hvb⟩ := deref_eq b.name hb
  unfold CoreOpsFunctionFnMutPairShared1ToolShared2ToolOrdering.call_mut
  simp only [uncurry_apply_pair]
  simp only [alloc.borrow.Cow.Insts.CoreCmpOrd.cmp, hsa, hsb, bind_ok, Str.Insts.CoreCmpOrd.cmp,
    hva, hvb]

/-- `a` may precede `b`: `b` is not less than `a`. -/
def NameLe (a b : model.tool.Tool) : Prop :=
  ExtModel.bytesLt (nameBytes b.name) (nameBytes a.name) = false

theorem sortByInsert_eq (inst : service.MaybeSend S) (x : model.tool.Tool) (hx : NameFits x.name) :
    ∀ (l : List model.tool.Tool), (∀ t ∈ l, NameFits t.name) → l.Pairwise NameLe →
    ∃ r, ExtModel.sortByInsert (listAllCmp S inst) () x l = ok (r, ()) ∧ r.Perm (x :: l) ∧
      r.Pairwise NameLe
  | [], _, _ => ⟨[x], rfl, List.Perm.refl _, List.pairwise_singleton _ _⟩
  | y :: rest, hl, hs => by
    rw [List.pairwise_cons] at hs
    have hy := hl y (by simp)
    simp only [ExtModel.sortByInsert, call_mut_eq inst y x hy hx, bind_ok, uncurry_apply_pair]
    cases hc : ExtModel.bytesCmp (nameBytes y.name) (nameBytes x.name) with
    | lt =>
      have hlt := (Proofs.External.ElicitationSchema.bytesCmp_eq_lt_iff _ _).1 hc
      obtain ⟨r, hr, hp, hpw⟩ := sortByInsert_eq inst x hx rest
        (fun t ht => hl t (by simp [ht])) hs.2
      refine ⟨y :: r, by simp only [hr, bind_ok, uncurry_apply_pair], ?_, ?_⟩
      · exact (hp.cons y).trans (List.Perm.swap x y rest)
      · refine List.pairwise_cons.2 ⟨fun z hz => ?_, hpw⟩
        rcases List.mem_cons.1 (hp.subset hz) with rfl | hz'
        · exact bytesLt_asymm hlt
        · exact hs.1 z hz'
    | eq | gt =>
      have hnl : ExtModel.bytesLt (nameBytes y.name) (nameBytes x.name) = false := by
        cases h : ExtModel.bytesLt (nameBytes y.name) (nameBytes x.name)
        · rfl
        · rw [(Proofs.External.ElicitationSchema.bytesCmp_eq_lt_iff _ _).2 h] at hc; cases hc
      refine ⟨x :: y :: rest, rfl, List.Perm.refl _, ?_⟩
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_cons.2 hs⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact hnl
      · exact bytesLt_eq_false_trans (hs.1 z hz') hnl

theorem sortBy_eq (inst : service.MaybeSend S) :
    ∀ (l : List model.tool.Tool), (∀ t ∈ l, NameFits t.name) →
    ∃ r, ExtModel.sortBy (listAllCmp S inst) () l = ok (r, ()) ∧ r.Perm l ∧ r.Pairwise NameLe
  | [], _ => ⟨[], rfl, List.Perm.refl _, List.Pairwise.nil⟩
  | x :: rest, hl => by
    obtain ⟨s, hs, hp, hpw⟩ := sortBy_eq inst rest (fun t ht => hl t (by simp [ht]))
    obtain ⟨r, hr, hp', hpw'⟩ := sortByInsert_eq inst x (hl x (by simp)) s
      (fun t ht => hl t (by simp [hp.subset ht])) hpw
    refine ⟨r, ?_, hp'.trans (hp.cons x), hpw'⟩
    simp only [ExtModel.sortBy, hs, bind_ok, uncurry_apply_pair, hr]

end sort

theorem visible_filter_eq (self : handler.server.router.tool.ToolRouter S) :
    (self.map.entries.map (fun e => ExtModel.toolAttr e.2)).filter
      (fun t => !(self.disabled.elements.any
        (fun d => decide (ExtModel.cowStrUtf8 d = ExtModel.cowStrUtf8 t.name)))) =
      visibleTools self := by
  unfold visibleTools
  apply List.filter_congr
  intro t _
  have hc : ∀ c : CowStr, ExtModel.cowStrUtf8 c = nameBytes c := fun c => by cases c <;> rfl
  simp only [hc, any_nameBytes, disabledBytes, ← decide_not]
  exact decide_eq_decide.2 Iff.rfl

/-! ### `merge` -/

theorem foldl_insertName_eq (L : List CowStr) : ∀ (os : List CowStr), (os.map nameBytes).Nodup →
    os.foldl insertName L = unionNames L os
  | [], _ => by simp [unionNames]
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.foldl_cons]
    by_cases hx : nameBytes x ∈ L.map nameBytes
    · rw [show insertName L x = L from ite_eq_left_of_eq_true _ _ (eq_true hx),
        foldl_insertName_eq L xs h.2]
      unfold unionNames
      rw [List.filter_cons]
      simp [hx]
    · rw [show insertName L x = L ++ [x] from ite_eq_right_of_eq_false _ _ (eq_false hx),
        foldl_insertName_eq (L ++ [x]) xs h.2]
      unfold unionNames
      rw [List.filter_cons, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hx)),
        List.append_assoc, List.singleton_append]
      congr 2
      apply List.filter_congr
      intro y hy
      have hyx : nameBytes y ≠ nameBytes x := fun h' => h.1 (h' ▸ List.mem_map_of_mem hy)
      simp [hyx]

theorem extend_names_eq (d o : std.collections.hash.set.HashSet CowStr std.hash.random.RandomState
      alloc.alloc.Global) (h : (o.elements.map nameBytes).Nodup) :
    handler.server.router.tool.prim.extend_names d o =
      ok { d with elements := unionNames d.elements o.elements } := by
  have hc : ∀ c : CowStr, ExtModel.cowStrUtf8 c = nameBytes c := fun c => by cases c <;> rfl
  have hadd : (fun (l : List CowStr) (x : CowStr) =>
      if l.any (fun d => decide (ExtModel.cowStrUtf8 d = ExtModel.cowStrUtf8 x)) then l
      else l ++ [x]) = insertName := by
    funext l x
    simp only [hc, any_nameBytes, insertName, decide_eq_true_eq]
  unfold handler.server.router.tool.prim.extend_names
  simp only [hadd, foldl_insertName_eq d.elements o.elements h]

theorem keyFor_insertRoute_of_ne (E : List (CowStr × Route S)) (r : Route S) (m : CowStr)
    (h : nameBytes m ≠ nameBytes (routeName r)) :
    keyFor (insertRoute E r) m = keyFor E m := by
  have h1 : (E.filter (fun e => decide (nameBytes e.1 ≠ nameBytes (routeName r)))).find?
      (fun e => decide (nameBytes e.1 = nameBytes m)) =
      E.find? (fun e => decide (nameBytes e.1 = nameBytes m)) := by
    apply Proofs.External.List.find?_filter_of_imp
    intro a ha
    simp only [decide_eq_true_eq] at ha
    simp [ha, h]
  have h2 : [(keyFor E (routeName r), r)].find? (fun e => decide (nameBytes e.1 = nameBytes m)) =
      none := by
    simp [nameBytes_keyFor, Ne.symm h]
  have h3 : (insertRoute E r).find? (fun e => decide (nameBytes e.1 = nameBytes m)) =
      E.find? (fun e => decide (nameBytes e.1 = nameBytes m)) := by
    unfold insertRoute
    rw [List.find?_append, h1, h2, Option.or_none]
  unfold keyFor
  rw [h3]

theorem keyFor_perm {E1 E2 : List (CowStr × Route S)} (hp : E1.Perm E2)
    (hd : (E1.map fun e => nameBytes e.1).Nodup) (m : CowStr) : keyFor E1 m = keyFor E2 m := by
  unfold keyFor
  cases h1 : E1.find? (fun e => decide (nameBytes e.1 = nameBytes m)) <;>
    cases h2 : E2.find? (fun e => decide (nameBytes e.1 = nameBytes m))
  · rfl
  · rename_i e
    have := List.find?_eq_none.1 h1 e (hp.symm.subset (List.mem_of_find?_eq_some h2))
    exact absurd (List.find?_some h2) this
  · rename_i e
    have := List.find?_eq_none.1 h2 e (hp.subset (List.mem_of_find?_eq_some h1))
    exact absurd (List.find?_some h1) this
  · rename_i e1 e2
    have he1 := List.mem_of_find?_eq_some h1
    have he2 := hp.symm.subset (List.mem_of_find?_eq_some h2)
    have hb1 : nameBytes e1.1 = nameBytes m := by simpa using List.find?_some h1
    have hb2 : nameBytes e2.1 = nameBytes m := by simpa using List.find?_some h2
    have := List.inj_on_of_nodup_map hd he1 he2 (hb1.trans hb2.symm)
    subst this
    rfl

theorem insertRoute_fit (E : List (CowStr × Route S)) (r : Route S) (hf : ∀ e ∈ E, NameFits e.1)
    (hn : NameFits (routeName r)) : ∀ e ∈ insertRoute E r, NameFits e.1 := by
  intro e he
  unfold insertRoute at he
  rcases List.mem_append.1 he with he | he
  · exact hf e (List.mem_of_mem_filter he)
  · rw [List.mem_singleton] at he
    subst he
    rcases keyFor_mem_or E (routeName r) with ⟨e', he', hk⟩ | hk
    · rw [hk]; exact hf e' he'
    · rw [hk]; exact hn

theorem insertRoute_nodup (E : List (CowStr × Route S)) (r : Route S)
    (hd : (E.map fun e => nameBytes e.1).Nodup) :
    ((insertRoute E r).map fun e => nameBytes e.1).Nodup := by
  unfold insertRoute
  rw [List.map_append, List.nodup_append]
  refine ⟨(hd.sublist (List.filter_sublist.map _)), by simp, ?_⟩
  intro a ha b hb
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  have := (List.mem_filter.1 he).2
  simp only [ne_eq, decide_eq_true_eq] at this
  rw [hb, nameBytes_keyFor]
  exact this

theorem mergeEntries_cons (E : List (CowStr × Route S)) (x : CowStr × Route S)
    (os : List (CowStr × Route S))
    (hx : nameBytes (routeName x.2) ∉ os.map fun o => nameBytes (routeName o.2)) :
    mergeEntries (insertRoute E x.2) os = mergeEntries E (x :: os) := by
  have hk : os.map (fun o => (keyFor (insertRoute E x.2) (routeName o.2), o.2)) =
      os.map (fun o => (keyFor E (routeName o.2), o.2)) := by
    apply List.map_congr_left
    intro o ho
    rw [keyFor_insertRoute_of_ne]
    intro h'
    exact hx (h' ▸ List.mem_map_of_mem ho)
  unfold mergeEntries
  rw [hk]
  rw [insertRoute, List.filter_append, List.filter_filter, List.map_cons]
  have hsing : [(keyFor E (routeName x.2), x.2)].filter
      (fun e => decide (nameBytes e.1 ∉ os.map fun o => nameBytes (routeName o.2))) =
      [(keyFor E (routeName x.2), x.2)] := by
    simp [nameBytes_keyFor, hx]
  rw [hsing, List.append_assoc, List.singleton_append]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [List.mem_cons, not_or, ne_eq, Bool.decide_and, Bool.and_comm]

theorem mergeEntries_perm {E1 E2 : List (CowStr × Route S)} (hp : E1.Perm E2)
    (hd : (E1.map fun e => nameBytes e.1).Nodup) (os : List (CowStr × Route S)) :
    (mergeEntries E1 os).Perm (mergeEntries E2 os) := by
  have hk : os.map (fun o => (keyFor E1 (routeName o.2), o.2)) =
      os.map (fun o => (keyFor E2 (routeName o.2), o.2)) := by
    apply List.map_congr_left
    intro o _
    rw [keyFor_perm hp hd (routeName o.2)]
  unfold mergeEntries
  rw [hk]
  exact (hp.filter _).append_right _

theorem merge_loop_eq (inst : service.MaybeSend S) (b : Bool)
    (hs : std.collections.hash.set.HashSet CowStr std.hash.random.RandomState alloc.alloc.Global)
    (o : Option handler.server.router.tool.prim.Notifier) :
    ∀ (os : List (CowStr × Route S))
    (iter : std.collections.hash.map.IntoValues CowStr (Route S) alloc.alloc.Global)
    (hm : std.collections.hash.map.HashMap CowStr (Route S) std.hash.random.RandomState
      alloc.alloc.Global),
    iter.values = os.map Prod.snd →
    (∀ e ∈ hm.entries, NameFits e.1) → (hm.entries.map fun e => nameBytes e.1).Nodup →
    (∀ x ∈ os, NameFits (routeName x.2)) →
    (os.map fun x => nameBytes (routeName x.2)).Nodup →
    ∃ E, handler.server.router.tool.ToolRouter.merge_loop inst iter hm b hs o =
      ok ({ hm with entries := E }, b, hs, o) ∧ E.Perm (mergeEntries hm.entries os)
  | [], iter, hm, hiter, _, _, _, _ => by
    refine ⟨hm.entries, ?_, by simp [mergeEntries]⟩
    rw [handler.server.router.tool.ToolRouter.merge_loop]
    apply Proofs.External.ElicitationSchema.loop_eq_of_done
    show handler.server.router.tool.ToolRouter.merge_loop.body inst iter hm b hs o = _
    simp only [handler.server.router.tool.ToolRouter.merge_loop.body,
      std.collections.hash.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next, hiter,
      List.map_nil, bind_ok, uncurry_apply_pair]
  | x :: os, iter, hm, hiter, hfit, hd, hn, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨E1, hE1, hp1⟩ := add_route_eq inst
      { map := hm, transparent_when_not_found := b, disabled := hs, notifier := o } x.2
      hfit hd (hn x (by simp))
    have hfit1 : ∀ e ∈ E1, NameFits e.1 := fun e he =>
      insertRoute_fit hm.entries x.2 hfit (hn x (by simp)) e (hp1.subset he)
    have hd1 : (E1.map fun e => nameBytes e.1).Nodup :=
      ((hp1.map _).nodup_iff).2 (insertRoute_nodup hm.entries x.2 hd)
    obtain ⟨E, hE, hp⟩ := merge_loop_eq inst b hs o os { iter with values := os.map Prod.snd }
      { hm with entries := E1 } rfl hfit1 hd1 (fun y hy => hn y (by simp [hy])) hnd.2
    refine ⟨E, ?_, ?_⟩
    · rw [handler.server.router.tool.ToolRouter.merge_loop] at hE ⊢
      rw [Proofs.External.ElicitationSchema.loop_eq_of_cont _ _
        ({ iter with values := os.map Prod.snd }, { hm with entries := E1 }, b, hs, o)]
      · exact hE
      · show handler.server.router.tool.ToolRouter.merge_loop.body inst iter hm b hs o = _
        simp only [handler.server.router.tool.ToolRouter.merge_loop.body,
          std.collections.hash.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next, hiter,
          List.map_cons, bind_ok, uncurry_apply_pair, hE1]
    · refine hp.trans ((mergeEntries_perm hp1 hd1 os).trans ?_)
      rw [mergeEntries_cons hm.entries x os hnd.1]

theorem merge_eq (inst : service.MaybeSend S) (self other : handler.server.router.tool.ToolRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self) (h_names_fit : RouteNamesFit other)
    (h_names : RouteNamesDistinct other) (h_disabled : DisabledDistinct other) :
    ∃ E, handler.server.router.tool.ToolRouter.merge inst self other =
      ok { self with
        map := { self.map with entries := E }
        disabled := { self.disabled with
          elements := unionNames self.disabled.elements other.disabled.elements } } ∧
      E.Perm (mergeEntries self.map.entries other.map.entries) := by
  obtain ⟨E, hE, hp⟩ := merge_loop_eq inst self.transparent_when_not_found
    { self.disabled with elements := unionNames self.disabled.elements other.disabled.elements }
    self.notifier other.map.entries
    { alloc := other.map.alloc, values := other.map.entries.map Prod.snd } self.map rfl
    h_keys_fit h_keys h_names_fit h_names
  refine ⟨E, ?_, hp⟩
  simp only [handler.server.router.tool.ToolRouter.merge, extend_names_eq _ _ h_disabled, bind_ok,
    std.collections.hash.map.HashMap.into_values, hE, uncurry_apply_pair]

/-! ### `merge`, order-free -/

theorem mem_keys_insertRoute (E : List (CowStr × Route S)) (r : Route S) (bb : List U8) :
    bb ∈ (insertRoute E r).map (fun e => nameBytes e.1) ↔
      bb ∈ E.map (fun e => nameBytes e.1) ∨ bb = nameBytes (routeName r) := by
  unfold insertRoute
  simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton,
    nameBytes_keyFor, List.mem_map, List.mem_filter, ne_eq, decide_eq_true_eq]
  constructor
  · rintro (⟨e, ⟨he, -⟩, rfl⟩ | h)
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr h
  · rintro (⟨e, he, rfl⟩ | h)
    · by_cases hn : nameBytes e.1 = nameBytes (routeName r)
      · exact Or.inr hn
      · exact Or.inl ⟨e, ⟨he, hn⟩, rfl⟩
    · exact Or.inr h

theorem merge_loop_unordered (inst : service.MaybeSend S) (b : Bool)
    (hs : std.collections.hash.set.HashSet CowStr std.hash.random.RandomState alloc.alloc.Global)
    (o : Option handler.server.router.tool.prim.Notifier) :
    ∀ (os : List (CowStr × Route S))
    (iter : std.collections.hash.map.IntoValues CowStr (Route S) alloc.alloc.Global)
    (hm : std.collections.hash.map.HashMap CowStr (Route S) std.hash.random.RandomState
      alloc.alloc.Global),
    iter.values = os.map Prod.snd →
    (∀ e ∈ hm.entries, NameFits e.1) → (hm.entries.map fun e => nameBytes e.1).Nodup →
    (∀ x ∈ os, NameFits (routeName x.2)) →
    ∃ E, handler.server.router.tool.ToolRouter.merge_loop inst iter hm b hs o =
      ok ({ hm with entries := E }, b, hs, o) ∧
      (E.map fun e => nameBytes e.1).Nodup ∧
      (∀ bb, bb ∈ E.map (fun e => nameBytes e.1) ↔ bb ∈ hm.entries.map (fun e => nameBytes e.1) ∨
        bb ∈ os.map (fun x => nameBytes (routeName x.2))) ∧
      (∀ e ∈ E, (e ∈ hm.entries ∧ nameBytes e.1 ∉ os.map (fun x => nameBytes (routeName x.2))) ∨
        (nameBytes e.1 = nameBytes (routeName e.2) ∧ ∃ x ∈ os, x.2 = e.2))
  | [], iter, hm, hiter, _, hd, _ => by
    refine ⟨hm.entries, ?_, hd, by simp, fun e he => Or.inl ⟨he, by simp⟩⟩
    rw [handler.server.router.tool.ToolRouter.merge_loop]
    apply Proofs.External.ElicitationSchema.loop_eq_of_done
    show handler.server.router.tool.ToolRouter.merge_loop.body inst iter hm b hs o = _
    simp only [handler.server.router.tool.ToolRouter.merge_loop.body,
      std.collections.hash.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next, hiter,
      List.map_nil, bind_ok, uncurry_apply_pair]
  | x :: os, iter, hm, hiter, hfit, hd, hn => by
    obtain ⟨E1, hE1, hp1⟩ := add_route_eq inst
      { map := hm, transparent_when_not_found := b, disabled := hs, notifier := o } x.2
      hfit hd (hn x (by simp))
    have hfit1 : ∀ e ∈ E1, NameFits e.1 := fun e he =>
      insertRoute_fit hm.entries x.2 hfit (hn x (by simp)) e (hp1.subset he)
    have hd1 : (E1.map fun e => nameBytes e.1).Nodup :=
      ((hp1.map _).nodup_iff).2 (insertRoute_nodup hm.entries x.2 hd)
    obtain ⟨E, hE, hnd, hmem, hent⟩ := merge_loop_unordered inst b hs o os
      { iter with values := os.map Prod.snd } { hm with entries := E1 } rfl hfit1 hd1
      (fun y hy => hn y (by simp [hy]))
    refine ⟨E, ?_, hnd, ?_, ?_⟩
    · rw [handler.server.router.tool.ToolRouter.merge_loop] at hE ⊢
      rw [Proofs.External.ElicitationSchema.loop_eq_of_cont _ _
        ({ iter with values := os.map Prod.snd }, { hm with entries := E1 }, b, hs, o)]
      · exact hE
      · show handler.server.router.tool.ToolRouter.merge_loop.body inst iter hm b hs o = _
        simp only [handler.server.router.tool.ToolRouter.merge_loop.body,
          std.collections.hash.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next, hiter,
          List.map_cons, bind_ok, uncurry_apply_pair, hE1]
    · intro bb
      rw [hmem bb]
      have h1 : bb ∈ E1.map (fun e => nameBytes e.1) ↔
          bb ∈ (insertRoute hm.entries x.2).map (fun e => nameBytes e.1) :=
        (hp1.map _).mem_iff
      rw [h1, mem_keys_insertRoute, List.map_cons, List.mem_cons]
      tauto
    · intro e he
      rcases hent e he with ⟨he1, hno⟩ | ⟨hk, y, hy, hye⟩
      · have he1' := hp1.subset he1
        unfold insertRoute at he1'
        rcases List.mem_append.1 he1' with hf | hs1
        · obtain ⟨hem, hne⟩ := List.mem_filter.1 hf
          simp only [ne_eq, decide_eq_true_eq] at hne
          left
          refine ⟨hem, ?_⟩
          rw [List.map_cons, List.mem_cons]
          rintro (h' | h')
          · exact hne h'
          · exact hno h'
        · rw [List.mem_singleton] at hs1
          subst hs1
          right
          exact ⟨nameBytes_keyFor _ _, x, by simp, rfl⟩
      · right
        exact ⟨hk, y, by simp [hy], hye⟩

end Proofs.Handler.Server.Router.Tool

open Proofs.Handler.Server.Router.Tool

namespace rmcp.handler.server.router.tool

/-! ## TRR17: `ToolRoute::name` (upstream lines 211–213; patched 261–263) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRoute::name`** (TRR17)

The text of the route's name: the bytes of `&self.attr.name` (upstream line 212; patched
`&prim::tool_attr(self).name`, line 262, hunk A, with `prim::tool_attr` the field read
`&route.attr`, lines 182–184), dereferenced from `Cow<'static, str>` to `&str` (`Deref for Cow`).
Premise: an owned name fits a slice (`NameFits`, the bound of the model of `String::as_bytes`;
every Rust `String` meets it). Placement: top-level (no target calls it; `add_route` and `get` read
`attr` through `prim::tool_attr`). Restated as `Theorems.tool.ToolRoute.name`. -/
@[step]
theorem ToolRoute.name_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : handler.server.router.tool.ToolRoute S) (h_fits : NameFits (routeName self)) :
    ToolRoute.name serviceMaybeSendInst self ⦃ (result : Str) =>
      result.val = nameBytes (routeName self) ⦄ := by
  obtain ⟨s, hs, hv⟩ := deref_eq _ h_fits
  have hn : (ExtModel.toolAttr self).name = routeName self := rfl
  simp only [ToolRoute.name, handler.server.router.tool.prim.tool_attr, bind_ok, hn, hs,
    WP.spec_ok]
  exact hv

/-! ## TRR02: `Default for ToolRouter` (upstream lines 350–359, `fn` 351–358; patched 400–409,
`fn` 401–408) -/

/-- **Spec theorem for `<ToolRouter<S> as Default>::default`** (TRR02)

The router with no route (`HashMap::new()`, upstream line 353, patched 403), the flag
`transparent_when_not_found` `false` (line 354, patched 404), no disabled name (`HashSet::new()`,
line 355, patched 405) and no notifier (line 356, patched 406). Nothing is stated about the
`hash_builder` of the map and the set (the opaque `ExtModel.randomState`, whose review rule forbids
it). No premise; inherited exception (N), not a premise (human decision TRRD11):
`RandomState::new` panics if the operating system's random source fails; the models of
`HashMap::new` and `HashSet::new` never fail. Placement: internal
(intermediate: `new` calls it, upstream line 390). Restated as
`Theorems.tool.ToolRouter.Insts.CoreDefaultDefault.default`. -/
@[step]
theorem ToolRouter.Insts.CoreDefaultDefault.default_spec (S : Type) :
    ToolRouter.Insts.CoreDefaultDefault.default S ⦃ (result : ToolRouter S) =>
      result.map.entries = [] ∧ result.transparent_when_not_found = false ∧
      result.disabled.elements = [] ∧ result.notifier = none ⦄ := by
  simp [ToolRouter.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVRandomStateGlobal.new,
    std.collections.hash.set.HashSetTRandomStateGlobal.new]

/-! ## TRR01: `ToolRouter::new` (upstream lines 389–391; patched 439–441) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::new`** (TRR01)

As TRR02 (`Self::default()`, upstream line 390, patched 440): no route, flag `false`, no disabled
name, no notifier; nothing about the `hash_builder`s. The statement names no intermediate function.
No premise; inherited exception (N), as TRR02 (TRRD11). Placement: top-level. Restated as
`Theorems.tool.ToolRouter.new`. -/
@[step]
theorem ToolRouter.new_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S) :
    ToolRouter.new serviceMaybeSendInst ⦃ (result : ToolRouter S) =>
      result.map.entries = [] ∧ result.transparent_when_not_found = false ∧
      result.disabled.elements = [] ∧ result.notifier = none ⦄ := by
  exact ToolRouter.Insts.CoreDefaultDefault.default_spec S

/-! ## TRR03: `ToolRouter::add_route` (upstream lines 436–440; patched 486–490) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::add_route`** (TRR03)

The route stored under its `attr.name` (`new_name = &item.attr.name`, upstream line 437; patched
`prim::tool_attr`, line 487, hunk A): the entries are, up to order, `insertRoute self.map.entries
item`: the entry whose key has the text of the name, if any, is replaced by the route under the
stored key (`HashMap::insert` keeps it; the replaced route is dropped), otherwise the route is added
under `new_name.clone()` (line 439, an equal `Cow`). Everything else is unchanged: the map's
`hash_builder` and allocator, the flag, the disabled set and the notifier (`calls` included).

`validate_and_warn_tool_name(new_name)` (line 438; HS01) is called and its result discarded: the
name is not rejected (H70: an empty, over-long or non-conforming name is registered, and `list_all`
lists it as is, unless that name is disabled). When the name draws warnings, and only then
(`tool_name_validation.rs` lines 127–129), `issue_tool_name_warning` (lines 110–121) emits `tracing`
events: a header naming the tool, one line per validation warning and three fixed lines; modelled as
`ok ()`, so nothing is stated about them (the name is logged unescaped, H74). A later route with the
name of an earlier one replaces it silently (H70). No notifier call (H85: the visible tool list can
change, but `add_route` never calls `notify_if_visible`); the notifier is unchanged. A name that is
in the disabled set stays disabled, so the new route is hidden (doc comment of `remove_route`, lines
449–455). Agent-safety note: a tool registered later under the name of an earlier one shadows it
without a warning about the replacement (H70; HS01 may warn about the name's format), and a client
that holds the tool list is not told of the change (H85), so an agent can keep calling a name whose
handler has changed, until it lists the tools again.

Premises: the keys and the new name fit (`KeysFit self`, `NameFits (routeName item)`; every
comparison derefs both names) and the keys are pairwise distinct (`KeysDistinct self`, the `HashMap`
invariant; the model replaces only the first equal key). Inherited exception (P), not a premise: the
replaced route is dropped (line 439), which runs the `Drop` of its handler closure (caller code) and
may panic. Inherited exception (N), not a premise, through HS01 (human decision TRRD12):
`validate_tool_name`, which HS01 calls for every name, builds for a name of 1 to 128 bytes (the
earlier returns, lines 32–44, skip it) a `HashSet::new()` and a collected `HashSet<char>`
(`tool_name_validation.rs` lines 71–75), each taking `RandomState::new`, which panics if the
operating system's random source fails; the model (through `invalid_chars_message`) never fails. Not
covered, as for HS01 (TRUSTED_BASE, "Tracing events"): a caller-installed `tracing` subscriber that
panics or blocks on these events (`tool_name_validation.rs` lines 110–121, 127–129); TRRD13. Not
covered, as in the module docstring (TRRD15): the drop of the replaced route's `Tool` (line 439),
recursive through its `serde_json` values, which may overflow the stack on a deeply nested value.
Placement: internal (intermediate: `merge` calls it, line 445). Restated as
`Theorems.tool.ToolRouter.add_route`. -/
@[step]
theorem ToolRouter.add_route_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) (item : handler.server.router.tool.ToolRoute S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_name : NameFits (routeName item)) :
    ToolRouter.add_route serviceMaybeSendInst self item ⦃ (result : ToolRouter S) =>
      ∃ entries, entries.Perm (insertRoute self.map.entries item) ∧
        result = { self with map := { self.map with entries } } ⦄ := by
  obtain ⟨E, hE, hp⟩ := add_route_eq serviceMaybeSendInst self item h_keys_fit h_keys h_name
  rw [hE, WP.spec_ok]
  exact ⟨E, hp, rfl⟩

/-! ## TRR04: `ToolRouter::merge` (upstream lines 442–447; patched 492–497) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::merge`** (TRR04)

The disabled names of `other` added to self's (`self.disabled.extend(other.disabled)`, upstream line
443; patched `prim::extend_names`, line 493, hunk M): up to order `unionNames`, self's names then
those of `other` whose text self lacks (a stored name is kept). Then each route of `other`
(`other.map.into_values()`, line 444) added by `add_route` (line 445): up to order the entries are
`mergeEntries self.map.entries other.map.entries`, self's entries whose key is the name of no route
of `other`, then each route of `other` under its `attr.name` (self's stored key of that text, if
any; the route it replaces is the one stored under that key, whose own `attr.name` may differ,
O1). Everything else is self's: the map's `hash_builder` and allocator, the flag
`transparent_when_not_found` and the notifier, `calls` included.

Recorded: O1 (re-keying): a route of `other` stored under a key other than its name ends up under
its name, and silently replaces a route of self of that name (H70). O2: `other`'s notifier and flag
are dropped; the result keeps self's (TRRSR-1). H85: no notifier call although the visible list
can change. The routes of `other` whose name is disabled (in self or in `other`) are registered and
stay hidden. Agent-safety note: a router merged in later silently shadows self's tools of the same
names, also through routes it stores under other keys (O1, H70), and connected clients are not told
(H85).

Premises: self's keys fit and are pairwise distinct (`KeysFit self`, `KeysDistinct self`); the
route names of `other` fit (`RouteNamesFit other`); `other`'s disabled names are pairwise distinct
(`DisabledDistinct other`, the `HashSet` invariant; the model of `extend` keeps the first of equal
names); and the route names of `other` are pairwise distinct (`RouteNamesDistinct other`): the
order exclusion of the `into_values` model (Rust's order is the unspecified table order; with two
routes of one name the surviving one depends on it; see `merge_spec_unordered` for that case).
Inherited exception (P), not a premise: the replaced routes and `other`'s notifier are dropped,
which runs caller `Drop` impls that may panic; inherited exception (N), not a premise, through
`add_route` and HS01, as TRR03 (TRRD12); and the `tracing` boundary, not covered, as TRR03
(TRRD13). Not covered, as in the module docstring (TRRD15): the drop of the replaced routes'
`Tool`s (lines 444–446, through line 439), which may overflow the stack on a deeply nested value.
Placement: internal (intermediate: `Add::add` and
`AddAssign::add_assign` call it, lines 611, 621). Restated as `Theorems.tool.ToolRouter.merge`. -/
@[step]
theorem ToolRouter.merge_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self other : ToolRouter S) (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other)
    (h_disabled : DisabledDistinct other) :
    ToolRouter.merge serviceMaybeSendInst self other ⦃ (result : ToolRouter S) =>
      ∃ entries elements, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        elements.Perm (unionNames self.disabled.elements other.disabled.elements) ∧
        result = { self with map := { self.map with entries },
                             disabled := { self.disabled with elements } } ⦄ := by
  obtain ⟨E, hE, hp⟩ := merge_eq serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit
    h_names h_disabled
  rw [hE, WP.spec_ok]
  exact ⟨E, _, hp, List.Perm.refl _, rfl⟩

/-- **Order-free companion of TRR04 for `ToolRouter::merge`** (TRR04)

Without the premise `RouteNamesDistinct other` (two routes of `other` may carry one name, O1), what
does not depend on the order of `into_values` (upstream line 444): the keys of the result are
pairwise distinct and their texts are those of self's keys and of `other`'s route names; each entry
is either an entry of self whose key is the name of no route of `other`, or a route of `other`
stored under a key with the text of its `attr.name` (O1); with several routes of `other` of one
name, one of them survives, which one is not stated. The map's `hash_builder`, the flag and the
notifier are self's (O2, H85); the disabled names as in TRR04. All of it is `IsMergeOf self other
result`, the definition shared with the companions of TRR15 and TRR16 (TRRD11), so that the three
cannot drift. Agent-safety note as TRR04. Premises as TRR04 without `RouteNamesDistinct other`;
inherited exceptions (P), (N), as TRR04, and the `tracing` boundary, not covered, as TRR03 (TRRD13);
the drop of the replaced routes' `Tool`s, not covered, as TRR04 (TRRD15). Placement: internal (names
an intermediate function). Restated as
`Theorems.tool.ToolRouter.merge_unordered`. -/
theorem ToolRouter.merge_spec_unordered {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self other : ToolRouter S) (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_disabled : DisabledDistinct other) :
    ToolRouter.merge serviceMaybeSendInst self other ⦃ (result : ToolRouter S) =>
      IsMergeOf self other result ⦄ := by
  obtain ⟨E, hE, hnd, hmem, hent⟩ := merge_loop_unordered serviceMaybeSendInst
    self.transparent_when_not_found
    { self.disabled with elements := unionNames self.disabled.elements other.disabled.elements }
    self.notifier other.map.entries
    { alloc := other.map.alloc, values := other.map.entries.map Prod.snd } self.map rfl
    h_keys_fit h_keys h_names_fit
  simp only [ToolRouter.merge, extend_names_eq _ _ h_disabled, bind_ok,
    std.collections.hash.map.HashMap.into_values, hE, uncurry_apply_pair, WP.spec_ok]
  unfold IsMergeOf
  exact ⟨hnd, hmem, hent, rfl, rfl, ⟨_, List.Perm.refl _, rfl⟩, rfl⟩

/-! ## TRR05: `ToolRouter::remove_route` (upstream lines 456–458; patched 506–508) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::remove_route`** (TRR05)

The entry whose key has the text `name` removed, if any (`self.map.remove(name)`, upstream line 457;
the removed route is dropped): up to order the other entries. Everything else is unchanged: the
map's `hash_builder` and allocator, the flag, the disabled set (a disabled `name` stays disabled, as
the doc comment, lines 449–455, says) and the notifier, `calls` included (H85: no notifier call when
a visible tool is removed). The key is matched, not the route's `attr.name` (O1, a bug, low;
TRRD14). Agent-safety note: a client that listed the removed tool is not told (H85), so an agent can
keep offering a tool that no longer exists, until it lists the tools again.

Premises: the keys fit and are pairwise distinct (`KeysFit self`, `KeysDistinct self`; the model
removes only the first equal key). Inherited exception (P), not a premise: the removed route is
dropped (line 457), which runs the `Drop` of its handler closure (caller code) and may panic. Not
covered, as in the module docstring (TRRD15): the drop of the removed route's `Tool` (line 457),
recursive through its `serde_json` values, which may overflow the stack on a deeply nested value.
Placement: top-level. Restated as
`Theorems.tool.ToolRouter.remove_route`. -/
@[step]
theorem ToolRouter.remove_route_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_keys : KeysDistinct self) :
    ToolRouter.remove_route serviceMaybeSendInst self «name» ⦃ (result : ToolRouter S) =>
      ∃ entries, entries.Perm (self.map.entries.filter fun e => nameBytes e.1 ≠ «name».val) ∧
        result = { self with map := { self.map with entries } } ⦄ := by
  have hr := Proofs.External.HashMap.removeFirst_eq
    (alloc.borrow.Cow.Insts.CoreBorrowBorrow strToOwned)
    Str.Insts.CoreCmpEq «name»
    (fun c => decide (nameBytes c = «name».val)) self.map.entries (fun e he => by
      obtain ⟨s, hs, hv⟩ := deref_eq e.1 (h_keys_fit e he)
      exact ⟨s, hs, by simp only [Str.Insts.CoreCmpPartialEqStr.eq, hv, eq_comm]⟩)
  have h2 := Proofs.External.List.eraseP_eq_filter
    (fun e : CowStr × Route S => nameBytes e.1) «name».val
    self.map.entries h_keys
  simp only [ToolRouter.remove_route, std.collections.hash.map.HashMap.remove, hr, h2, bind_ok,
    uncurry_apply_pair, WP.spec_ok]
  exact ⟨_, List.Perm.refl _, rfl⟩

/-! ## TRR06: `ToolRouter::has_route` (upstream lines 462–464; patched 512–514) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::has_route`** (TRR06)

`true` exactly when `name` is a key of the map and not a disabled name
(`self.map.contains_key(name) && !self.disabled.contains(name)`, upstream line 463; texts compared
by bytes). The key is checked, not the route's `attr.name` (O1, a bug, low): a route stored under
another key is reported by its key, and disabling its `attr.name` does not change the result.
Agent-safety note: the name a client sees in `tools/list` (the `attr.name`) and the name this check
and `call` use (the key) can differ (O1), so `true` here does not mean the listed tool of that name
is the one that runs.

Premises: the keys and the disabled names fit (`KeysFit self`, `DisabledFit self`). Placement:
top-level. Restated as `Theorems.tool.ToolRouter.has_route`. -/
@[step]
theorem ToolRouter.has_route_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_disabled_fit : DisabledFit self) :
    ToolRouter.has_route serviceMaybeSendInst self «name» ⦃ (result : Bool) =>
      result = decide («name».val ∈ keyBytes self ∧ «name».val ∉ disabledBytes self) ⦄ := by
  simp only [ToolRouter.has_route, contains_key_str self _ h_keys_fit, bind_ok]
  by_cases hk : «name».val ∈ keyBytes self
  · simp [hk, contains_str self _ h_disabled_fit]
  · simp [hk]

/-! ## TRR07: `ToolRouter::disable_route` (upstream lines 472–479; patched 522–529) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::disable_route`** (TRR07)

With `n` the caller's conversion of `name` (`name.into()`, upstream line 473): the result is `true`
exactly when no disabled name had the text of `n` (`self.disabled.insert(name)`, line 478), and the
disabled names are, up to order, `insertName self.disabled.elements n` (`n` added unless its text
was there; the name is recorded also when no route has it, as the doc comment, lines 466–471, says).
The notifier, if one is installed, is called once (`calls` plus one, `notifyOnce`) exactly when `n`
was visible by key, i.e. a key of the map and not disabled (`was_visible`, line 474, then
`notify_if_visible`, line 476, whose own key check, line 553, holds again); otherwise it is
unchanged. The map and the flag are unchanged.

Recorded: O3 (recorded behaviour): when the notifier is called, it is before the insert (lines
475–478); in the model this order is not visible (`calls` only shows that one call happened). A Rust
callback can panic (the SDK's own outside a Tokio runtime: O5, a bug, low) or not return (a caller's
callback that blocks); neither is modelled (TRRD14). O1 (a bug, low): the check is by key, while
`list_all` filters by `attr.name`: disabling the `attr.name` of a route stored under another key
hides it from `list_all`, with a notifier call only if that name is also a key; disabling a key that
is not disabled calls the notifier (if one is installed) even when no route has that `attr.name`,
and then `list_all` is unchanged. Agent-safety note: disabling fails open: when the SDK callback
panics (outside a Tokio runtime, O5) the panic comes before the insert and the tool stays enabled
and callable, and disabling by a name that is not the route's key leaves `call` running it (O1).

Premises: caller code (`h_into`: the caller's `into()` returns `n`), and the texts fit (`NameFits
n`, `KeysFit self`, `DisabledFit self`). Inherited exception (I), not a premise: a caller conversion
with side effects outside its argument (line 473; human decision TRRD13). Placement: top-level (it
calls the private TRR07a). Restated as `Theorems.tool.ToolRouter.disable_route`. -/
@[step]
theorem ToolRouter.disable_route_spec {S T1 : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (coreconvertIntoT1CowStaticStrStringInst : core.convert.Into T1 (alloc.borrow.Cow Str String))
    (self : ToolRouter S) («name» : T1) (n : alloc.borrow.Cow Str String)
    (h_into : coreconvertIntoT1CowStaticStrStringInst.into «name» = ok n)
    (h_name : NameFits n) (h_keys_fit : KeysFit self) (h_disabled_fit : DisabledFit self) :
    ToolRouter.disable_route serviceMaybeSendInst coreconvertIntoT1CowStaticStrStringInst self
      «name» ⦃ (result : Bool × ToolRouter S) =>
      result.1 = decide (nameBytes n ∉ disabledBytes self) ∧
      ∃ elements, elements.Perm (insertName self.disabled.elements n) ∧
        result.2 = { self with
          disabled := { self.disabled with elements },
          notifier :=
            if nameBytes n ∈ keyBytes self ∧ nameBytes n ∉ disabledBytes self then
              notifyOnce self.notifier
            else self.notifier } ⦄ := by
  have hins := set_insert_cow self.disabled n h_name h_disabled_fit
  simp only [ToolRouter.disable_route, h_into, bind_ok,
    contains_key_cow self n h_name h_keys_fit, contains_cow self n h_name h_disabled_fit]
  by_cases hk : nameBytes n ∈ keyBytes self
  · by_cases hd : nameBytes n ∈ disabledBytes self
    · have hd' : nameBytes n ∈ self.disabled.elements.map nameBytes := hd
      simp only [hk, hd, decide_true, decide_not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind_ok, uncurry_apply_pair, hins, WP.spec_ok]
      refine ⟨by simp [hd'], _, List.Perm.refl _, ?_⟩
      simp
    · have hd' : nameBytes n ∉ self.disabled.elements.map nameBytes := hd
      obtain ⟨s, hs, hv⟩ := deref_eq n h_name
      simp only [hk, hd, decide_true, decide_false, decide_not, Bool.not_false, ↓reduceIte, bind_ok,
        hs, notify_if_visible_eq _ _ _ h_keys_fit]
      simp only [hv, hk, ↓reduceIte, Bool.false_eq_true, decide_false, Bool.not_false, hins,
        bind_ok, uncurry_apply_pair, WP.spec_ok]
      refine ⟨by simp [hd'], _, List.Perm.refl _, ?_⟩
      simp
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair,
      hins, WP.spec_ok]
    refine ⟨by simp [disabledBytes], _, List.Perm.refl _, ?_⟩
    simp

/-! ## TRR08: `ToolRouter::enable_route` (upstream lines 483–489; patched 533–539) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::enable_route`** (TRR08)

The result is `true` exactly when a disabled name had the text `name` (`self.disabled.remove(name)`,
upstream line 484), and the disabled names are, up to order, those without that text. The notifier,
if one is installed, is called once (`notifyOnce`) exactly when a name was removed and `name` is a
key of the map (`notify_if_visible(name)`, line 486, with its key check, line 553); otherwise it is
unchanged (a disabled name that is not a key gives `true` and no call). The map and the flag are
unchanged.

Recorded: O3 (recorded behaviour): when the notifier is called, it is after the removal (lines
484–487); the order is not visible in the model (`calls` only shows that one call happened). O1 (a
bug, low): the check is by key, while `list_all` filters by `attr.name`: enabling the `attr.name` of
a route stored under another key lists it again, with a notifier call only if that name is also a
key; enabling a disabled key calls the notifier (if one is installed) even when no route has that
`attr.name`. A Rust callback can panic (the SDK's own outside a Tokio runtime: O5, a bug, low) or
not return (a caller's callback that blocks); neither is modelled (TRRD14); a panic here follows the
removal, so the tool is enabled. Agent-safety note: enabling can expose a tool without telling
clients: under O1, enabling the `attr.name` of a route stored under another key lists it again (line
585), with no notifier call unless that name is also a key (line 553); under O5 a panicking callback
leaves the name removed, so the route stored under the key `name` is accepted by `call` (line 565)
and is listed unless its `attr.name` is disabled (line 585, O1), although `enable_route` panicked
and the router sent no `list_changed`.

Premises: the texts fit (`KeysFit self`, `DisabledFit self`) and the disabled names are pairwise
distinct (`DisabledDistinct self`, the `HashSet` invariant; the model removes only the first equal
name). Placement: top-level (it calls the private TRR07a). Restated as
`Theorems.tool.ToolRouter.enable_route`. -/
@[step]
theorem ToolRouter.enable_route_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_disabled_fit : DisabledFit self) (h_disabled : DisabledDistinct self) :
    ToolRouter.enable_route serviceMaybeSendInst self «name» ⦃ (result : Bool × ToolRouter S) =>
      result.1 = decide («name».val ∈ disabledBytes self) ∧
      ∃ elements,
        elements.Perm (self.disabled.elements.filter fun d => nameBytes d ≠ «name».val) ∧
        result.2 = { self with
          disabled := { self.disabled with elements },
          notifier :=
            if «name».val ∈ disabledBytes self ∧ «name».val ∈ keyBytes self then
              notifyOnce self.notifier
            else self.notifier } ⦄ := by
  simp only [ToolRouter.enable_route, set_remove_str self.disabled «name» h_disabled_fit h_disabled,
    bind_ok, uncurry_apply_pair]
  by_cases hd : «name».val ∈ disabledBytes self
  · have hd' : «name».val ∈ self.disabled.elements.map nameBytes := hd
    simp only [hd', decide_true, ↓reduceIte]
    simp only [notify_if_visible_eq serviceMaybeSendInst { self with disabled :=
      { self.disabled with
        elements := self.disabled.elements.filter fun d => nameBytes d ≠ «name».val } }
      «name» h_keys_fit, bind_ok, WP.spec_ok]
    refine ⟨by simp [hd], _, List.Perm.refl _, ?_⟩
    by_cases hk : «name».val ∈ keyBytes self
    · have hk' : «name».val ∈ self.map.entries.map fun e => nameBytes e.1 := hk
      simp [keyBytes, hk', hd]
    · have hk' : «name».val ∉ self.map.entries.map fun e => nameBytes e.1 := hk
      simp [keyBytes, hk', hd]
  · have hd' : «name».val ∉ self.disabled.elements.map nameBytes := hd
    simp only [hd', decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨by simp [hd], _, List.Perm.refl _, ?_⟩
    simp [hd]

/-! ## TRR09: `ToolRouter::is_disabled` (upstream lines 494–496; patched 544–546) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::is_disabled`** (TRR09)

`true` exactly when `name` is a key of the map and a disabled name
(`self.map.contains_key(name) && self.disabled.contains(name)`, upstream line 495): `false` for a
name disabled without a route, as the doc comment (lines 491–493) says. The key is checked, not the
route's `attr.name` (O1, a bug, low). Agent-safety note: this checks the key while `list_all`
filters by `attr.name` (O1), so `false` here does not mean the tool is listed, nor `true` that it
is hidden from the list.

Premises: the keys and the disabled names fit (`KeysFit self`, `DisabledFit self`). Placement:
top-level. Restated as `Theorems.tool.ToolRouter.is_disabled`. -/
@[step]
theorem ToolRouter.is_disabled_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_disabled_fit : DisabledFit self) :
    ToolRouter.is_disabled serviceMaybeSendInst self «name» ⦃ (result : Bool) =>
      result = decide («name».val ∈ keyBytes self ∧ «name».val ∈ disabledBytes self) ⦄ := by
  simp only [ToolRouter.is_disabled, contains_key_str self _ h_keys_fit, bind_ok]
  by_cases hk : «name».val ∈ keyBytes self
  · simp [hk, contains_str self _ h_disabled_fit]
  · simp [hk]

/-! ## TRR10: `ToolRouter::with_disabled` (upstream lines 503–506; patched 553–556) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::with_disabled`** (TRR10)

With `n` the caller's conversion of `name` (`name.into()`, upstream line 504): the router with the
disabled names, up to order, `insertName self.disabled.elements n` (`self.disabled.insert(..)`, line
504, result discarded); everything else unchanged, the notifier included (O4, a recorded behaviour:
no notifier call, also when `n` hides a visible tool of a router that has a notifier;
`disable_route` would call it when `n` is a visible key (lines 474–476), not when `n` is only the
`attr.name` of a route stored under another key (O1)). Agent-safety note: hiding a visible tool this
way does not notify (O4), so a client that has listed the tools can keep a stale list until it
lists the tools again, as for H85.

Premises: caller code (`h_into`), and the texts fit (`NameFits n`, `DisabledFit self`). Inherited
exception (I), not a premise: a caller conversion with side effects outside its argument (line
504; human decision TRRD13).
Placement: top-level. Restated as `Theorems.tool.ToolRouter.with_disabled`. -/
@[step]
theorem ToolRouter.with_disabled_spec {S T1 : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (coreconvertIntoT1CowStaticStrStringInst : core.convert.Into T1 (alloc.borrow.Cow Str String))
    (self : ToolRouter S) («name» : T1) (n : alloc.borrow.Cow Str String)
    (h_into : coreconvertIntoT1CowStaticStrStringInst.into «name» = ok n)
    (h_name : NameFits n) (h_disabled_fit : DisabledFit self) :
    ToolRouter.with_disabled serviceMaybeSendInst coreconvertIntoT1CowStaticStrStringInst self
      «name» ⦃ (result : ToolRouter S) =>
      ∃ elements, elements.Perm (insertName self.disabled.elements n) ∧
        result = { self with disabled := { self.disabled with elements } } ⦄ := by
  simp only [ToolRouter.with_disabled, h_into, bind_ok,
    set_insert_cow self.disabled n h_name h_disabled_fit, uncurry_apply_pair, WP.spec_ok]
  exact ⟨_, List.Perm.refl _, rfl⟩

/-! ## TRR11: `ToolRouter::set_notifier` (upstream lines 509–511; patched 559–561) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::set_notifier`** (TRR11)

The router with some notifier installed that has had no call (`calls = 0`; `Some(Arc::new(f))`,
upstream line 510; patched `Some(prim::notifier(f))`, line 560, hunk N1); everything else unchanged.
`f` is not called. The previous notifier, if any, is replaced (and dropped). By the rule "Notifier
counter", this is all that is said about the new notifier: nothing relates it to another notifier or
to `f`. No premise; inherited exception (P), not a premise: dropping the previous callback (line
510) runs its `Drop` (caller code), which may panic. Agent-safety note: on a `Router`'s
`tool_router`, `set_notifier` with another callback drops the deferred peer notifier of
`Router::new` (`router.rs` lines 32–34; if `tool_router` still holds it); later tool-list changes
are then announced by the router only if the new callback announces them (`bind_peer_notifier`'s
callback spawns a task sending `notifications/tools/list_changed` when called inside a Tokio
runtime, lines 519–529, and panics outside one, O5; only `disable_route` and `enable_route` call a
notifier, H85; TRRSR-1). Placement: top-level. Restated as `Theorems.tool.ToolRouter.set_notifier`.
-/
@[step]
theorem ToolRouter.set_notifier_spec {S T1 : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (coreopsfunctionFnT1TupleTupleInst : core.ops.function.Fn T1 Unit Unit)
    (self : ToolRouter S) (f : T1) :
    ToolRouter.set_notifier serviceMaybeSendInst coreopsfunctionFnT1TupleTupleInst self f
      ⦃ (result : ToolRouter S) =>
      ∃ n : handler.server.router.tool.prim.Notifier,
        n.calls = 0 ∧ result = { self with notifier := some n } ⦄ := by
  simp [ToolRouter.set_notifier, handler.server.router.tool.prim.notifier]

/-! ## TRR12: `ToolRouter::clear_notifier` (upstream lines 513–515; patched 563–565) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::clear_notifier`** (TRR12)

The router with no notifier (`self.notifier = None`, upstream line 514); everything else unchanged.
No premise; inherited exception (P), not a premise: dropping the previous callback (line 514) runs
its `Drop` (caller code), which may panic. Agent-safety note: on a `Router`'s `tool_router`,
`clear_notifier` drops the deferred peer notifier of `Router::new` (`router.rs` lines 32–34; if
`tool_router` still holds it), so the router announces no later tool-list change until a notifier is
installed again (as TRRSR-1).
Placement: top-level. Restated as `Theorems.tool.ToolRouter.clear_notifier`. -/
@[step]
theorem ToolRouter.clear_notifier_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) :
    ToolRouter.clear_notifier serviceMaybeSendInst self ⦃ (result : ToolRouter S) =>
      result = { self with notifier := none } ⦄ := by
  simp [ToolRouter.clear_notifier]

/-! ## TRR07a: `ToolRouter::notify_if_visible` (private; upstream lines 552–558; patched 602–608) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::notify_if_visible`**
(TRR07a)

If `name` is a key of the map (`self.map.contains_key(name)`, upstream line 553): the notifier, if
any, called once (`notifyOnce`: `calls` plus one; `notifier()`, line 556; patched
`prim::notify(notifier)`, line 606, hunk N2); otherwise the router unchanged. The map, the flag and
the disabled set are unchanged. Despite its name, the function checks only the key, not the disabled
set (its callers check visibility first, `disable_route` line 474, or call it after removing the
name, `enable_route` line 486). Upstream it takes `&self` (line 552); patch 25 (hunk N2) makes it
`&mut self` (Aeneas issue tool-router-2, unsupported nested borrows), which also lets the model's
`notify` thread the ghost counter (TRRD3); by the rule "Notifier counter" nothing here concludes
that the result differs from the argument. O5 (a bug, low): this is where the callback runs
(upstream line 556, patched 606); a Rust callback can panic (O5; the SDK's own, outside a Tokio
runtime: `bind_peer_notifier`'s always, the deferred one of `Router::new` once a peer is bound;
lines 523, 542) or not return (a caller's callback that blocks); neither is modelled (TRRD14), the
model's `notify` is always `ok`.

Premise: the keys fit (`KeysFit self`). Placement: internal (private). Restated as
`Theorems.tool.ToolRouter.notify_if_visible`. -/
@[step]
theorem ToolRouter.notify_if_visible_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self) :
    ToolRouter.notify_if_visible serviceMaybeSendInst self «name» ⦃ (result : ToolRouter S) =>
      result =
        if «name».val ∈ keyBytes self then { self with notifier := notifyOnce self.notifier }
        else self ⦄ := by
  simp only [ToolRouter.notify_if_visible, contains_key_str self _ h_keys_fit, bind_ok]
  by_cases hk : «name».val ∈ keyBytes self
  · cases hn : self.notifier with
    | none => cases self; simp_all [notifyOnce]
    | some n => simp [hk, notifyOnce, handler.server.router.tool.prim.notify]
  · simp [hk]

/-! ## TRR13: `ToolRouter::list_all` (upstream lines 581–590; patched 631–635) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::list_all`** (TRR13)

The tools of `visibleTools self` (upstream lines 582–587; patched `prim::visible_tools`, line 632,
hunk L): the `attr` of each route whose `attr.name` is not a disabled name, each once per route,
sorted by name (`tools.sort_by(|a, b| a.name.cmp(&b.name))`, line 588, patched 633): a permutation
of them in which no tool's name text is greater than that of a later tool (Rust's `Ord for str`, the
lexicographic order of the bytes: upper case before lower case, `""` first). In Lean, `a ≤ b` on
`List U8` is Mathlib's lexicographic order (`List.LE'`, by definition `a = b ∨ List.Lex (· < ·) a
b`, so `a ≤ b ↔ ¬ b < a` by `not_lt`), with `<` the strict lexicographic order `List.Lex (· < ·)`
on bytes by value; `a ≤ b` holds exactly when `ExtModel.bytesCmp b a ≠ .lt`, the model of `Ord for
str` (line 588). The comparator is a total
preorder in the model (module docstring), so the TRRD4 exception does not apply. The order of tools
with equal names is not stated (rule "`HashSet` order"). The names are listed as stored: not
validated (H70).

Recorded: O1 (a bug, low): the filter is by `attr.name`, not by the key (`has_route`, `get` use the
key), and routes of equal `attr.name` (stored under different keys through the public field `map`)
are all listed (unless that name is disabled), so a name can appear more than once (TRRSR-2, under
O1: in an unspecified relative order). Agent-safety note: a listed name is not necessarily the key
that `call` looks up, so an agent calling an advertised name can run another route's handler, and a
name listed twice is listed in an order that can change between runs (O1). Each listed tool is a
clone of the route's `attr` (line 586); the clone is equal to it (derived `Clone`), and a stack
overflow while cloning a deeply nested `_meta` is not modelled (TRUSTED_BASE, "`ToolRouter`
registration and visibility", item (6)).

Premises: the visible tools have at most `usize::MAX` elements (the size convention of the models
of `visible_tools` and `sort_by`; every Rust `Vec` meets it) and their names fit (`NameFits`, the
comparator derefs them). Placement: top-level. Restated as `Theorems.tool.ToolRouter.list_all`. -/
@[step]
theorem ToolRouter.list_all_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) (h_len : (visibleTools self).length ≤ Usize.max)
    (h_names_fit : ∀ t ∈ visibleTools self, NameFits t.name) :
    ToolRouter.list_all serviceMaybeSendInst self ⦃ (result : alloc.vec.Vec model.tool.Tool) =>
      result.val.Perm (visibleTools self) ∧
      result.val.Pairwise (fun a b => nameBytes a.name ≤ nameBytes b.name) ⦄ := by
  have hv : handler.server.router.tool.prim.visible_tools self.map self.disabled =
      ok (alloc.vec.Vec.from (visibleTools self) h_len) := by
    unfold handler.server.router.tool.prim.visible_tools
    simp only [visible_filter_eq, h_len, ↓reduceDIte]
  obtain ⟨r, hr, hp, hpw⟩ := sortBy_eq serviceMaybeSendInst (visibleTools self) h_names_fit
  have hlen : r.length ≤ Usize.max := hp.length_eq ▸ h_len
  simp only [ToolRouter.list_all, hv, bind_ok, lift, uncurry_apply_pair,
    alloc.vec.Vec.deref_mut, alloc.slice.Slice.sort_by]
  have hsv : ((alloc.vec.Vec.from (visibleTools self) h_len).slice : List model.tool.Tool) =
      visibleTools self := by simp [alloc.vec.Vec.from]
  simp only [hsv, hr, bind_ok, uncurry_apply_pair, hlen, ↓reduceDIte, WP.spec_ok]
  have hval : (({ slice := Slice.from r hlen } : alloc.vec.Vec model.tool.Tool) :
      List model.tool.Tool) = r := by simp [alloc.vec.Vec.val]
  rw [hval]
  refine ⟨hp, hpw.imp ?_⟩
  intro a b hab
  have := Proofs.Model.Initialization.decide_le_eq_not_bytesLt (nameBytes a.name) (nameBytes b.name)
  rw [hab] at this
  simpa using this

/-! ## TRR14: `ToolRouter::get` (upstream lines 596–601; patched 641–649) -/

/-- **Spec theorem for `rmcp::handler::server::router::tool::ToolRouter::get`** (TRR14)

`None` if `name` is a disabled name (`self.disabled.contains(name)`, upstream lines 597–599);
otherwise the `attr` of the route stored under the key with the text `name` (`self.map.get(name)
.map(|r| &r.attr)`, line 600; patched a `match` with `prim::tool_attr`, lines 645–648, hunk A),
`None` if there is none. The key is checked, not the route's `attr.name` (O1): the result is the
`attr` of that route, whose name may differ from `name`, and a disabled `attr.name` does not hide
it (O1, a bug, low). The disabled set is checked first and for the queried text, also when no route
has it. Agent-safety note: the `Tool` returned for a name can carry another name (O1), so a host
must not take it as the description of the tool listed under `name`.

Premises: the texts fit (`KeysFit self`, `DisabledFit self`) and the keys are pairwise distinct
(`KeysDistinct self`, the `HashMap` invariant). The model does not need `KeysDistinct` (its `get`
returns the value of the first equal key); it is kept so that the statement does not depend on the
model's entry order (human decision TRRD11). Placement: top-level. Restated as
`Theorems.tool.ToolRouter.get`. -/
@[step]
theorem ToolRouter.get_spec {S : Type} (serviceMaybeSendInst : service.MaybeSend S)
    (self : ToolRouter S) («name» : Str) (h_keys_fit : KeysFit self)
    (h_disabled_fit : DisabledFit self) (h_keys : KeysDistinct self) :
    ToolRouter.get serviceMaybeSendInst self «name» ⦃ (result : Option model.tool.Tool) =>
      result =
        if «name».val ∈ disabledBytes self then none
        else (self.map.entries.find? fun e => nameBytes e.1 = «name».val).map
          fun e => ExtModel.toolAttr e.2 ⦄ := by
  -- `h_keys` is a premise of the signed-off statement (TRRD11 (3)); the proof does not use it.
  have _ := h_keys
  simp only [ToolRouter.get, contains_str self _ h_disabled_fit, bind_ok]
  by_cases hd : «name».val ∈ disabledBytes self
  · simp [hd]
  · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte,
      std.collections.hash.map.HashMap.get, find_str _ _ h_keys_fit, bind_ok]
    cases hf : self.map.entries.find? (fun e => decide (nameBytes e.1 = «name».val)) with
    | none => simp
    | some e => simp [handler.server.router.tool.prim.tool_attr]

/-! ## TRR15: `Add for ToolRouter` (upstream lines 604–614, `fn add` 610–613; patched 652–662,
`fn add` 658–661) -/

/-- **Spec theorem for `<ToolRouter<S> as Add>::add`** (TRR15)

As TRR04 (`self.merge(other); self`, upstream lines 611–612, patched 659–660): up to order the
entries `mergeEntries self.map.entries other.map.entries` and the disabled names `unionNames
self.disabled.elements other.disabled.elements`; everything else is self's (the left operand's),
the flag and the notifier with its `calls` included. The statement names no intermediate function.

Recorded: H70 and O1 (a bug, low; re-keying and silent replacement, as TRR04), O2 (a recorded
behaviour: the right operand's notifier and flag are dropped), H85 (no notifier call), TRRSR-1 (a
consequence of O2, cross-reference H85: `router.tool_router + other`, like `router.tool_router +=
other`, keeps the deferred notifier that `Router::new` installs, `router.rs` lines 32–34, if
`tool_router` still holds it, while `other + router.tool_router` drops it). Agent-safety note: the
right operand's tools silently shadow the left operand's of the same names (H70, O1), and no client
is told (H85).

Premises as TRR04 (including the order exclusion `RouteNamesDistinct other`; for the case it
excludes see `add_spec_unordered`). Inherited exceptions (P), (N), as TRR04, and the `tracing`
boundary, not covered, as TRR03 (TRRD13); the drop of the replaced routes' `Tool`s, not covered, as
TRR04 (TRRD15). Placement: top-level. Restated as
`Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add`. -/
@[step]
theorem ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_spec {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : ToolRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other)
    (h_disabled : DisabledDistinct other) :
    ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add serviceMaybeSendInst self other
      ⦃ (result : ToolRouter S) =>
      ∃ entries elements, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        elements.Perm (unionNames self.disabled.elements other.disabled.elements) ∧
        result = { self with map := { self.map with entries },
                             disabled := { self.disabled with elements } } ⦄ := by
  exact ToolRouter.merge_spec serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit
    h_names h_disabled

/-- **Order-free companion of TRR15 for `<ToolRouter<S> as Add>::add`** (TRR15)

As the TRR04 companion `merge_spec_unordered` (`self.merge(other); self`, upstream lines 611–612,
patched 659–660), without the premise `RouteNamesDistinct other`: `IsMergeOf self other result`,
what does not depend on the order of the right operand's routes (two of them may carry one name, O1;
which one survives is not stated). Recorded and agent-safety note as TRR15. Premises as TRR04
without `RouteNamesDistinct other`; inherited exceptions (P), (N), as TRR04, and the `tracing`
boundary, not covered, as TRR03 (TRRD13); the drop of the replaced routes' `Tool`s, not covered, as
TRR04 (TRRD15). Placement: top-level (the companion exists by human decision TRRD11 (2)). Restated
as `Theorems.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_unordered`. -/
theorem ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add_spec_unordered {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : ToolRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_disabled : DisabledDistinct other) :
    ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add serviceMaybeSendInst self other
      ⦃ (result : ToolRouter S) =>
      IsMergeOf self other result ⦄ := by
  exact ToolRouter.merge_spec_unordered serviceMaybeSendInst self other h_keys_fit h_keys
    h_names_fit h_disabled

/-! ## TRR16: `AddAssign for ToolRouter` (upstream lines 616–623, `fn add_assign` 620–622; patched
664–671, `fn add_assign` 668–670) -/

/-- **Spec theorem for `<ToolRouter<S> as AddAssign>::add_assign`** (TRR16)

As TRR04 (`self.merge(other)`, upstream line 621, patched 669; the `&mut self` is threaded as the
result): the same post-state as TRR15. Recorded: H70, O1, O2, H85 and TRRSR-1 as TRR15
(`router.tool_router += other` keeps the deferred notifier of `Router::new`, if `tool_router` still
holds it). Agent-safety note as
TRR15. Premises as TRR04 (for the case `RouteNamesDistinct other` excludes see
`add_assign_spec_unordered`); inherited exceptions (P), (N), as TRR04, and the `tracing` boundary,
not covered, as TRR03 (TRRD13); the drop of the replaced routes' `Tool`s, not covered, as TRR04
(TRRD15). Placement: top-level. Restated as
`Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign`. -/
@[step]
theorem ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_spec {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : ToolRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_names : RouteNamesDistinct other)
    (h_disabled : DisabledDistinct other) :
    ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign serviceMaybeSendInst self other
      ⦃ (result : ToolRouter S) =>
      ∃ entries elements, entries.Perm (mergeEntries self.map.entries other.map.entries) ∧
        elements.Perm (unionNames self.disabled.elements other.disabled.elements) ∧
        result = { self with map := { self.map with entries },
                             disabled := { self.disabled with elements } } ⦄ := by
  exact ToolRouter.merge_spec serviceMaybeSendInst self other h_keys_fit h_keys h_names_fit
    h_names h_disabled

/-- **Order-free companion of TRR16 for `<ToolRouter<S> as AddAssign>::add_assign`** (TRR16)

As the TRR04 companion `merge_spec_unordered` (`self.merge(other)`, upstream line 621, patched 669),
without the premise `RouteNamesDistinct other`: `IsMergeOf self other result`. Recorded and
agent-safety note as TRR16. Premises as TRR04 without `RouteNamesDistinct other`; inherited
exceptions (P), (N), as TRR04, and the `tracing` boundary, not covered, as TRR03 (TRRD13); the drop
of the replaced routes' `Tool`s, not covered, as TRR04 (TRRD15). Placement: top-level (the companion
exists by human decision TRRD11 (2)). Restated as
`Theorems.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_unordered`. -/
theorem ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign_spec_unordered {S : Type}
    (serviceMaybeSendInst : service.MaybeSend S) (self other : ToolRouter S)
    (h_keys_fit : KeysFit self) (h_keys : KeysDistinct self)
    (h_names_fit : RouteNamesFit other) (h_disabled : DisabledDistinct other) :
    ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign serviceMaybeSendInst self other
      ⦃ (result : ToolRouter S) =>
      IsMergeOf self other result ⦄ := by
  exact ToolRouter.merge_spec_unordered serviceMaybeSendInst self other h_keys_fit h_keys
    h_names_fit h_disabled

end rmcp.handler.server.router.tool
