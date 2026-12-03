/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.External.WP
public import Proofs.External.Iter
public import Proofs.External.String
public import Proofs.External.Std
public import Proofs.External.Resource
public import Proofs.External.Base64Std
public import Proofs.External.Vec

@[expose] public section

/-!
# Spec theorems for the sampling API of `model.rs` (O01–O45)

The `pub` functions of `model.rs` that build and check sampling requests and results:
`ToolChoice` (O01 `auto`, O02 `required`, O03 `none`), `SamplingContent` (O04 `Default`, O05
`iter`, O09 `From<T>`, O10 `From<Vec<T>>`, O24 `TryFrom<ContentBlock>`),
`SamplingMessageContentBlock` (O06 `as_text`, O07 `as_tool_use`, O08 `as_tool_result`, O11
`text`, O12 `tool_use`, O13 `tool_result`, O20 `From<TextContent>`, O21 `From<String>`, O22
`From<&str>`, O23 `TryFrom<ContentBlock>`), `SamplingMessage` (O14 `new`, O15 `new_multiple`, O16
`user_text`, O17 `assistant_text`, O18 `user_tool_result`, O19 `assistant_tool_use`),
`CreateMessageRequestParams` (O25 `new`, O26–O33 the eight setters, O34 `validate`),
`ModelPreferences` (O35 `new`, O36–O39 the four setters, O40 `Default`), `ModelHint` (O41 `new`)
and `CreateMessageResult` (O42 `new`, O43 `with_stop_reason`, O44 `with_model`, O45 `validate`);
the helpers of O34: the private `validate_tool_use_result_balance` (O34a) and the patch-only
`validate_messages` (O34b), `validate_message` (O34c), `collect_pending` (O34d),
`push_tool_use_ids` (O34e) and `take_tool_result_ids` (O34f) of hunks V1 and V2 of translation
patch 18; the failure companions, the `Ok` corollaries of O34, twelve concrete vectors of O34 and
six compositions. Statements as signed off on 2026-12-03 (decision OS1), 100 in all. The 71
top-level statements are restated in `formal/specs/Specs/Model.lean`, the 29 about intermediate,
private or patch-only functions in `formal/proofs/Proofs/Internal/Model.lean`. The theorem
docstrings below are the signed-off text, with the bug numbers of decision OS2 added (OR1: bug
H51, OR4: bug H52; OR12, bug H53, concerns the SDK's callers, which no statement covers). The
definitions they use are in `formal/specs/Defs/Sampling.lean` (namespace `Defs.Sampling`).

Proved by unfolding the translated bodies with the external models, through the rewrite lemmas
of the namespace `Proofs.Model.Sampling` below and the library lemmas of `Proofs/External/Vec.lean`
(`vec::IntoIter::next`, the default `Iterator::any`, collecting a slice iterator, the decisions
and kept elements of the `Vec::retain` model, `?` on `Err`, the `String` deref). The loops of the
helpers by induction on the remaining items: `validate_message_loop_eq` (the role rule item by
item, then the two `any` calls of the mixing rule), `validate_messages_loop_eq`, `take_loop_eq`
(each `ToolResult` against the pending ids, `Vec::retain` through `retain_eq`), `push_loop_eq`
and `push_loop_fail` (`Vec::push` and its bound), `collect_loop_eq` and `collect_loop_fail_pending`
(the balance pass, message by message). The two error texts go through `unmatchedOutcome` (the
`String` deref of the id, then the model of `prim::unmatched_tool_result_message`), whose four
cases are `unmatchedOutcome_eq_ok`, `unmatchedOutcome_eq_fail_of_not_usizeFits` and
`unmatchedOutcome_eq_panic`, and through the model of `prim::unbalanced_tool_use_message`
(`ExtModel.growString`); `balance_eq`, `balance_eq_ok` and `balance_fail_pending` give
`validate_tool_use_result_balance`, `validate_eq_balance` and `validate_eq_err` give `validate`.
The concrete vectors evaluate `validateResult` by `simp` (the balance text of ASCII ids through
`ExtModel.strDebugChar`), their size premises by `decide +kernel`; the compositions rewrite the
successful calls with the spec theorems of the builders (`name_into_eq_ok_of_assistant_tool_use`
recovers the conversion of the tool name from a successful `assistant_tool_use`).

Source: "crates/rmcp/src/model.rs", upstream `7caec76`, lines 2894–3489 and 4499–4533 (per-target
lines in `formal/specs/Specs/Model.lean`, "Sampling API (O01–O45)", "Source lines"). O05 through
hunk E1, O34 and its helpers through hunks V1 and V2 (with the functions
`prim::unmatched_tool_result_message` and `prim::unbalanced_tool_use_message`, patched lines
3765–3777) and O42–O45 through hunks R1–R3 of translation patch 18 (patched copy
`.llbc/work/crates/rmcp/src/model.rs`); linkage `patch-18` for O05, O34 with its helpers and
O42–O45 (O43 only through the type of hunk R1), `ORIGINAL` for the other 39 targets (decision
OD1). The per-function lines in the theorem docstrings are upstream lines unless marked
"patched". Bugs H51, H52, H53, the recorded behaviours OR2, OR3, OR5–OR11, premises and external
models: see `formal/specs/Specs/Model.lean`, "Sampling API (O01–O45)".
-/

open Aeneas Aeneas.Std Result
open rmcp

open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)
open Defs.Sampling

/-! ## Rewrite lemmas -/

namespace Proofs.Model.Sampling

open Proofs.External.WP (exists_ok_of_spec bind_eq_ok_iff push_eq_ok push_eq_fail vec_new_val)

/-- `usize::MAX` is positive. -/
theorem usize_max_pos : 0 < Usize.max := by scalar_tac

/-- `SamplingContent::iter` returns the iterator over `contentItems`. -/
theorem iter_eq {T : Type} (self : model.SamplingContent T) :
    ∃ it : alloc.vec.into_iter.IntoIter T, model.SamplingContent.iter self = ok it ∧
      (it : alloc.vec.Vec T).val = contentItems self := by
  rcases self with item | items
  · simp only [model.SamplingContent.iter,
      push_eq_ok (alloc.vec.Vec.new T) item (by rw [vec_new_val]; exact usize_max_pos), bind_ok,
      alloc.vec.IntoIteratorVec.into_iter]
    exact ⟨_, rfl, by simp [contentItems]⟩
  · simp only [model.SamplingContent.iter, core.slice.Slice.iter, bind_ok,
      core.iter.traits.iterator.Iterator.collect.default,
      alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter]
    rw [alloc.vec.FromIteratorVec.iterToList_sliceIter _ _ 0 [] rfl]
    simp only [alloc.vec.IntoIteratorVec.into_iter, alloc.vec.Vec.deref]
    have hl : ([].reverse ++ List.drop 0 (Slice.from items.val items.property).val).length ≤
        Usize.max := by simp
    rw [bind_ok, dite_eq_left hl, bind_ok]
    exact ⟨_, rfl, by simp [contentItems]⟩

theorem role_eq_self (a : model.Role) :
    model.Role.Insts.CoreCmpPartialEqRole.eq a a = ok true := by
  cases a <;> simp [model.Role.Insts.CoreCmpPartialEqRole.eq, model.Role.read_discriminant]

theorem role_eq_user_assistant :
    model.Role.Insts.CoreCmpPartialEqRole.eq .User .Assistant = ok false := by
  simp [model.Role.Insts.CoreCmpPartialEqRole.eq, model.Role.read_discriminant]

theorem role_eq_assistant_user :
    model.Role.Insts.CoreCmpPartialEqRole.eq .Assistant .User = ok false := by
  simp [model.Role.Insts.CoreCmpPartialEqRole.eq, model.Role.read_discriminant]

/-! ### `validate_message` -/

theorem validate_message_loop_unfold
    (it : alloc.vec.into_iter.IntoIter model.SamplingMessageContentBlock)
    (r : model.Role) (sc : model.SamplingContent model.SamplingMessageContentBlock) :
    model.CreateMessageRequestParams.validate_message_loop it r sc =
      (do
        let c ← model.CreateMessageRequestParams.validate_message_loop.body r sc it
        match c with
        | .done y => ok y
        | .cont it' => model.CreateMessageRequestParams.validate_message_loop it' r sc) := by
  conv_lhs => unfold model.CreateMessageRequestParams.validate_message_loop; rw [loop]
  congr 1
  funext c
  rcases c with it' | y <;> rfl

theorem validate_message_loop_eq (r : model.Role)
    (sc : model.SamplingContent model.SamplingMessageContentBlock) :
    ∀ (l : List model.SamplingMessageContentBlock)
      (it : alloc.vec.into_iter.IntoIter model.SamplingMessageContentBlock),
      (it : alloc.vec.Vec _).val = l →
      model.CreateMessageRequestParams.validate_message_loop it r sc =
        ok (match l.findSome? (roleError r) with
          | some e => .Err e
          | none =>
            if (contentItems sc).any isToolResult &&
                (contentItems sc).any (fun item => !isToolResult item) then
              .Err mixedContentMessage
            else .Ok ())
  | [], it, h => by
    obtain ⟨ii, hii, hv⟩ := iter_eq sc
    obtain ⟨it1, h1⟩ := core.iter.traits.iterator.Iterator.any.default_eq_ok
      model.CreateMessageRequestParams.validate_message.closure.Insts.CoreOpsFunctionFnMutTupleShared1SamplingMessageContentBlockBool
      isToolResult (fun f x => ⟨(), by cases x <;> rfl⟩) _ ii () hv
    obtain ⟨it2, h2⟩ := core.iter.traits.iterator.Iterator.any.default_eq_ok
      model.CreateMessageRequestParams.validate_message.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1SamplingMessageContentBlockBool
      (fun x => !isToolResult x) (fun f x => ⟨(), by
        cases x <;> simp [model.CreateMessageRequestParams.validate_message.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1SamplingMessageContentBlockBool.call_mut,
          isToolResult]⟩) _ ii () hv
    rw [validate_message_loop_unfold]
    simp only [model.CreateMessageRequestParams.validate_message_loop.body,
      alloc.vec.into_iter.IteratorIntoIter.next_eq_none it h,
      bind_ok, hii, h1, h2, List.findSome?_nil, Proofs.External.Resource.into_toStr,
      mixedContentMessage]
    cases (contentItems sc).any isToolResult <;>
      cases (contentItems sc).any (fun x => !isToolResult x) <;> simp
  | x :: l, it, h => by
    obtain ⟨it1, h1, h1v⟩ := alloc.vec.into_iter.IteratorIntoIter.next_eq_some it x l h
    have ih := validate_message_loop_eq r sc l it1 h1v
    rw [validate_message_loop_unfold]
    simp only [model.CreateMessageRequestParams.validate_message_loop.body, h1, bind_ok]
    rcases x with t | t | t | t | t <;> cases r <;>
      simp only [role_eq_self, role_eq_user_assistant, role_eq_assistant_user, roleError,
        toolUseRoleMessage, toolResultRoleMessage,
        Proofs.External.Resource.into_toStr, List.findSome?_cons, bind_ok, uncurry_apply_pair, ih,
        Bool.false_eq_true, ↓reduceIte]

theorem validate_message_eq (msg : model.SamplingMessage) :
    model.CreateMessageRequestParams.validate_message msg =
      ok (match messageError msg with
        | some e => .Err e
        | none => .Ok ()) := by
  obtain ⟨it, hit, hv⟩ := iter_eq msg.content
  rw [model.CreateMessageRequestParams.validate_message, hit, bind_ok,
    validate_message_loop_eq msg.role msg.content _ it hv]
  unfold messageError
  rcases (contentItems msg.content).findSome? (roleError msg.role) with _ | e
  · by_cases hc : ((contentItems msg.content).any isToolResult &&
        (contentItems msg.content).any (fun item => !isToolResult item)) = true
    · simp only [hc, ↓reduceIte]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-! ### `validate_messages` -/

theorem validate_messages_loop_unfold (iter : core.slice.iter.Iter model.SamplingMessage) :
    model.CreateMessageRequestParams.validate_messages_loop iter =
      (do
        let c ← model.CreateMessageRequestParams.validate_messages_loop.body iter
        match c with
        | .done y => ok y
        | .cont it' => model.CreateMessageRequestParams.validate_messages_loop it') := by
  conv_lhs => unfold model.CreateMessageRequestParams.validate_messages_loop; rw [loop]
  congr 1
  funext c
  rcases c with it' | y <;> rfl

theorem validate_messages_loop_eq (s : Slice model.SamplingMessage) :
    ∀ (n i : Nat), s.val.length - i = n →
      model.CreateMessageRequestParams.validate_messages_loop ⟨s, i⟩ =
        ok (match (s.val.drop i).findSome? messageError with
          | some e => .Err e
          | none => .Ok ())
  | 0, i, hn => by
    have hge : s.val.length ≤ i := by omega
    rw [validate_messages_loop_unfold, model.CreateMessageRequestParams.validate_messages_loop.body,
      core.slice.iter.IteratorSliceIter.next_eq_none_of_le s i hge]
    simp [List.drop_eq_nil_of_le hge]
  | n + 1, i, hn => by
    have hlt : i < s.val.length := by omega
    rw [validate_messages_loop_unfold, model.CreateMessageRequestParams.validate_messages_loop.body,
      core.slice.iter.IteratorSliceIter.next_eq_some_of_lt s i hlt, List.drop_eq_getElem_cons hlt]
    simp only [bind_ok, uncurry_apply_pair, validate_message_eq, List.findSome?_cons]
    rcases messageError s.val[i] with _ | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact validate_messages_loop_eq s n (i + 1) (by omega)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_err]

theorem validate_messages_eq (messages : Slice model.SamplingMessage) :
    model.CreateMessageRequestParams.validate_messages messages =
      ok (match messagesError messages.val with
        | some e => .Err e
        | none => .Ok ()) := by
  rw [model.CreateMessageRequestParams.validate_messages,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok,
    validate_messages_loop_eq messages _ 0 rfl, List.drop_zero]
  rfl

/-! ### The unmatched text -/

/-- The two steps that build the unmatched text: `String` deref, then the `prim` model. -/
def unmatchedOutcome (id : String) : Result String := do
  let s ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref id
  model.prim.unmatched_tool_result_message s

theorem utf8ByteSize_le_of_messageFits {id : String} (h : MessageFits (unmatchedMessage id)) :
    id.utf8ByteSize ≤ Usize.max := by
  have h1 := Proofs.External.Utf8.maxStringBytes_le_usize_max
  unfold MessageFits unmatchedMessage at h
  simp only [String.utf8ByteSize_append] at h
  omega

theorem unmatchedOutcome_of_usizeFits {id : String} (h : id.utf8ByteSize ≤ Usize.max) :
    unmatchedOutcome id = ExtModel.growString (unmatchedMessage id) := by
  obtain ⟨s, hs, hsv⟩ := alloc.string.String.Insts.CoreOpsDerefDerefStr.exists_deref_eq_ok h
  rw [unmatchedOutcome, hs, bind_ok, model.prim.unmatched_tool_result_message, hsv,
    Proofs.External.Utf8.strOfBytes?_utf8]
  rfl

theorem unmatchedOutcome_eq_ok {id : String} (h : MessageFits (unmatchedMessage id)) :
    unmatchedOutcome id = ok (unmatchedMessage id) := by
  unfold MessageFits at h
  rw [unmatchedOutcome_of_usizeFits (utf8ByteSize_le_of_messageFits h), ExtModel.growString]
  simp only [h, ↓reduceIte]

theorem unmatchedOutcome_eq_fail_of_not_usizeFits {id : String} (h : ¬ Defs.Skill.UsizeFits id) :
    unmatchedOutcome id = fail .maximumSizeExceeded := by
  unfold Defs.Skill.UsizeFits at h
  rw [unmatchedOutcome,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_fail id (by omega), bind_fail]

theorem unmatchedOutcome_eq_panic {id : String} (h1 : Defs.Skill.UsizeFits id)
    (h2 : ¬ MessageFits (unmatchedMessage id)) :
    unmatchedOutcome id = fail .panic := by
  unfold MessageFits at h2
  rw [unmatchedOutcome_of_usizeFits h1, ExtModel.growString]
  simp only [h2, ↓reduceIte]

theorem unmatchedOutcome_cases (id : String) :
    (∃ m, unmatchedOutcome id = ok m) ∨ ∃ e, unmatchedOutcome id = fail e := by
  by_cases h1 : Defs.Skill.UsizeFits id
  · by_cases h2 : MessageFits (unmatchedMessage id)
    · exact Or.inl ⟨_, unmatchedOutcome_eq_ok h2⟩
    · exact Or.inr ⟨_, unmatchedOutcome_eq_panic h1 h2⟩
  · exact Or.inr ⟨_, unmatchedOutcome_eq_fail_of_not_usizeFits h1⟩

/-! ### `Vec::retain` with the closure of `take_tool_result_ids` -/

theorem retainDecisions_eq (tr : model.content.ToolResultContent) (l : List String) :
    ExtModel.retainDecisions
      model.CreateMessageRequestParams.take_tool_result_ids.closure.Insts.CoreOpsFunctionFnMutTupleShared3StringBool
      l tr = ok (l.map (fun id => !decide (id = tr.tool_use_id))) :=
  ExtModel.retainDecisions_eq_map _ tr _ (fun _ => by
    simp [model.CreateMessageRequestParams.take_tool_result_ids.closure.Insts.CoreOpsFunctionFnMutTupleShared3StringBool.call_mut,
      alloc.string.String.Insts.CoreCmpPartialEqString.eq]) l

theorem retain_eq (pending : alloc.vec.Vec String) (tr : model.content.ToolResultContent) :
    ∃ v : alloc.vec.Vec String,
      alloc.vec.Vec.retain alloc.alloc.Global
        model.CreateMessageRequestParams.take_tool_result_ids.closure.Insts.CoreOpsFunctionFnMutTupleShared3StringBool
        pending tr = ok v ∧
      v.val = pending.val.filter (fun id => !decide (id = tr.tool_use_id)) := by
  rw [alloc.vec.Vec.retain, retainDecisions_eq tr, bind_ok]
  exact ⟨_, rfl, by rw [alloc.vec.Vec.from_val, ExtModel.keptElements_map]⟩

/-! ### `take_tool_result_ids` -/

theorem take_loop_unfold
    (it : alloc.vec.into_iter.IntoIter model.SamplingMessageContentBlock)
    (pending : alloc.vec.Vec String) :
    model.CreateMessageRequestParams.take_tool_result_ids_loop it pending =
      (do
        let c ← model.CreateMessageRequestParams.take_tool_result_ids_loop.body it pending
        match c with
        | .done y => ok y
        | .cont (it',
          p') => model.CreateMessageRequestParams.take_tool_result_ids_loop it' p') := by
  conv_lhs => unfold model.CreateMessageRequestParams.take_tool_result_ids_loop; rw [loop]
  congr 1
  funext c
  rcases c with ⟨it', p'⟩ | y <;> rfl

theorem take_loop_eq :
    ∀ (l : List model.SamplingMessageContentBlock)
      (it : alloc.vec.into_iter.IntoIter model.SamplingMessageContentBlock)
      (pending : alloc.vec.Vec String),
      (it : alloc.vec.Vec _).val = l →
      ∃ v : alloc.vec.Vec String, v.val = (takeToolResults pending.val l).1 ∧
        model.CreateMessageRequestParams.take_tool_result_ids_loop it pending =
          match (takeToolResults pending.val l).2 with
          | none => ok (.Ok (), v)
          | some id => do
            let m ← unmatchedOutcome id
            ok (.Err m, v)
  | [], it, pending, h => by
    refine ⟨pending, rfl, ?_⟩
    rw [take_loop_unfold, model.CreateMessageRequestParams.take_tool_result_ids_loop.body,
      alloc.vec.into_iter.IteratorIntoIter.next_eq_none it h]
    simp [takeToolResults]
  | x :: l, it, pending, h => by
    obtain ⟨it1, h1, h1v⟩ := alloc.vec.into_iter.IteratorIntoIter.next_eq_some it x l h
    rcases x with t | t | t | t | tr
    · obtain ⟨v, hv, hl⟩ := take_loop_eq l it1 pending h1v
      refine ⟨v, by simpa [takeToolResults] using hv, ?_⟩
      rw [take_loop_unfold, model.CreateMessageRequestParams.take_tool_result_ids_loop.body, h1]
      simpa [takeToolResults] using hl
    · obtain ⟨v, hv, hl⟩ := take_loop_eq l it1 pending h1v
      refine ⟨v, by simpa [takeToolResults] using hv, ?_⟩
      rw [take_loop_unfold, model.CreateMessageRequestParams.take_tool_result_ids_loop.body, h1]
      simpa [takeToolResults] using hl
    · obtain ⟨v, hv, hl⟩ := take_loop_eq l it1 pending h1v
      refine ⟨v, by simpa [takeToolResults] using hv, ?_⟩
      rw [take_loop_unfold, model.CreateMessageRequestParams.take_tool_result_ids_loop.body, h1]
      simpa [takeToolResults] using hl
    · obtain ⟨v, hv, hl⟩ := take_loop_eq l it1 pending h1v
      refine ⟨v, by simpa [takeToolResults] using hv, ?_⟩
      rw [take_loop_unfold, model.CreateMessageRequestParams.take_tool_result_ids_loop.body, h1]
      simpa [takeToolResults] using hl
    · by_cases hm : tr.tool_use_id ∈ pending.val
      · obtain ⟨v1, hr, hv1⟩ := retain_eq pending tr
        obtain ⟨v, hv, hl⟩ := take_loop_eq l it1 v1 h1v
        rw [hv1] at hv hl
        refine ⟨v, by simpa [takeToolResults, hm] using hv, ?_⟩
        rw [take_loop_unfold, model.CreateMessageRequestParams.take_tool_result_ids_loop.body, h1]
        simp only [bind_ok, uncurry_apply_pair, alloc.vec.Vec.deref,
          core.slice.Slice.contains_string_eq, Slice.from_val, hm, decide_true, ↓reduceIte, hr]
        simpa [takeToolResults, hm] using hl
      · refine ⟨pending, by simp [takeToolResults, hm], ?_⟩
        rw [take_loop_unfold, model.CreateMessageRequestParams.take_tool_result_ids_loop.body, h1]
        simp only [bind_ok, uncurry_apply_pair, alloc.vec.Vec.deref,
          core.slice.Slice.contains_string_eq, Slice.from_val, hm, decide_false,
          Bool.false_eq_true, ↓reduceIte, takeToolResults]
        by_cases hu : tr.tool_use_id.utf8ByteSize ≤ Usize.max
        · obtain ⟨s, hs,
            hsv⟩ := alloc.string.String.Insts.CoreOpsDerefDerefStr.exists_deref_eq_ok hu
          rw [unmatchedOutcome_of_usizeFits hu, hs, bind_ok,
            model.prim.unmatched_tool_result_message,
            hsv, Proofs.External.Utf8.strOfBytes?_utf8]
          by_cases hm2 : (unmatchedMessage tr.tool_use_id).utf8ByteSize ≤ ExtModel.maxStringBytes
          · simp only [unmatchedMessage] at hm2
            simp [ExtModel.growString, unmatchedMessage]
          · simp only [unmatchedMessage] at hm2
            simp [ExtModel.growString, unmatchedMessage]
        · rw [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_fail _ (by omega), bind_fail,
            unmatchedOutcome_eq_fail_of_not_usizeFits (by unfold Defs.Skill.UsizeFits; omega)]
          simp

theorem take_tool_result_ids_eq (msg : model.SamplingMessage) (pending : alloc.vec.Vec String) :
    ∃ v : alloc.vec.Vec String,
      v.val = (takeToolResults pending.val (contentItems msg.content)).1 ∧
        model.CreateMessageRequestParams.take_tool_result_ids msg pending =
          (match (takeToolResults pending.val (contentItems msg.content)).2 with
          | none => ok (.Ok (), v)
          | some id => do
            let m ← unmatchedOutcome id
            ok (.Err m, v)) := by
  obtain ⟨it, hit, hv⟩ := iter_eq msg.content
  obtain ⟨v, hvv, hl⟩ := take_loop_eq _ it pending hv
  exact ⟨v, hvv, by rw [model.CreateMessageRequestParams.take_tool_result_ids, hit, bind_ok, hl]⟩

/-! ### `push_tool_use_ids` -/

theorem toolUseIds_nil : toolUseIds [] = [] := rfl

theorem toolUseIds_toolUse_cons (tu : model.content.ToolUseContent)
    (l : List model.SamplingMessageContentBlock) :
    toolUseIds (.ToolUse tu :: l) = tu.id :: toolUseIds l := by
  simp [toolUseIds]

theorem toolUseIds_text_cons (t : model.content.TextContent)
    (l : List model.SamplingMessageContentBlock) :
    toolUseIds (.Text t :: l) = toolUseIds l := by
  simp [toolUseIds]

theorem toolUseIds_image_cons (t : model.content.ImageContent)
    (l : List model.SamplingMessageContentBlock) :
    toolUseIds (.Image t :: l) = toolUseIds l := by
  simp [toolUseIds]

theorem toolUseIds_audio_cons (t : model.content.AudioContent)
    (l : List model.SamplingMessageContentBlock) :
    toolUseIds (.Audio t :: l) = toolUseIds l := by
  simp [toolUseIds]

theorem toolUseIds_toolResult_cons (t : model.content.ToolResultContent)
    (l : List model.SamplingMessageContentBlock) :
    toolUseIds (.ToolResult t :: l) = toolUseIds l := by
  simp [toolUseIds]

theorem push_loop_unfold
    (it : alloc.vec.into_iter.IntoIter model.SamplingMessageContentBlock)
    (pending : alloc.vec.Vec String) :
    model.CreateMessageRequestParams.push_tool_use_ids_loop it pending =
      (do
        let c ← model.CreateMessageRequestParams.push_tool_use_ids_loop.body it pending
        match c with
        | .done y => ok y
        | .cont (it', p') => model.CreateMessageRequestParams.push_tool_use_ids_loop it' p') := by
  conv_lhs => unfold model.CreateMessageRequestParams.push_tool_use_ids_loop; rw [loop]
  congr 1
  funext c
  rcases c with ⟨it', p'⟩ | y <;> rfl

theorem push_loop_eq :
    ∀ (l : List model.SamplingMessageContentBlock)
      (it : alloc.vec.into_iter.IntoIter model.SamplingMessageContentBlock)
      (pending : alloc.vec.Vec String),
      (it : alloc.vec.Vec _).val = l →
      pending.val.length + (toolUseIds l).length ≤ Usize.max →
      ∃ v : alloc.vec.Vec String,
        model.CreateMessageRequestParams.push_tool_use_ids_loop it pending = ok v ∧
          v.val = pending.val ++ toolUseIds l
  | [], it, pending, h, _ => by
    refine ⟨pending, ?_, by simp [toolUseIds_nil]⟩
    rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body,
      alloc.vec.into_iter.IteratorIntoIter.next_eq_none it h]
    simp
  | x :: l, it, pending, h, hfit => by
    obtain ⟨it1, h1, h1v⟩ := alloc.vec.into_iter.IteratorIntoIter.next_eq_some it x l h
    rcases x with t | t | t | tu | t
    · obtain ⟨v, hl, hv⟩ := push_loop_eq l it1 pending h1v (by simpa [toolUseIds_text_cons,
        toolUseIds_image_cons, toolUseIds_audio_cons, toolUseIds_toolResult_cons] using hfit)
      refine ⟨v, ?_, by simpa [toolUseIds_text_cons, toolUseIds_image_cons, toolUseIds_audio_cons,
        toolUseIds_toolResult_cons] using hv⟩
      rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body, h1]
      simpa using hl
    · obtain ⟨v, hl, hv⟩ := push_loop_eq l it1 pending h1v (by simpa [toolUseIds_text_cons,
        toolUseIds_image_cons, toolUseIds_audio_cons, toolUseIds_toolResult_cons] using hfit)
      refine ⟨v, ?_, by simpa [toolUseIds_text_cons, toolUseIds_image_cons, toolUseIds_audio_cons,
        toolUseIds_toolResult_cons] using hv⟩
      rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body, h1]
      simpa using hl
    · obtain ⟨v, hl, hv⟩ := push_loop_eq l it1 pending h1v (by simpa [toolUseIds_text_cons,
        toolUseIds_image_cons, toolUseIds_audio_cons, toolUseIds_toolResult_cons] using hfit)
      refine ⟨v, ?_, by simpa [toolUseIds_text_cons, toolUseIds_image_cons, toolUseIds_audio_cons,
        toolUseIds_toolResult_cons] using hv⟩
      rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body, h1]
      simpa using hl
    · have hfit' : pending.val.length + 1 + (toolUseIds l).length ≤ Usize.max := by
        simp only [toolUseIds_toolUse_cons, List.length_cons] at hfit; omega
      have hlt : pending.val.length < Usize.max := by omega
      obtain ⟨v, hl, hv⟩ := push_loop_eq l it1
        (alloc.vec.Vec.from (pending.val ++ [tu.id]) (by rw [List.length_append]; exact hlt)) h1v
        (by rw [alloc.vec.Vec.from_val, List.length_append, List.length_singleton]; exact hfit')
      refine ⟨v, ?_, by rw [hv, alloc.vec.Vec.from_val, toolUseIds_toolUse_cons]; simp⟩
      rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body, h1]
      simp only [bind_ok, uncurry_apply_pair, alloc.string.String.Insts.CoreCloneClone.clone,
        push_eq_ok pending tu.id hlt]
      simpa using hl
    · obtain ⟨v, hl, hv⟩ := push_loop_eq l it1 pending h1v (by simpa [toolUseIds_text_cons,
        toolUseIds_image_cons, toolUseIds_audio_cons, toolUseIds_toolResult_cons] using hfit)
      refine ⟨v, ?_, by simpa [toolUseIds_text_cons, toolUseIds_image_cons, toolUseIds_audio_cons,
        toolUseIds_toolResult_cons] using hv⟩
      rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body, h1]
      simpa using hl

theorem push_loop_fail :
    ∀ (l : List model.SamplingMessageContentBlock)
      (it : alloc.vec.into_iter.IntoIter model.SamplingMessageContentBlock)
      (pending : alloc.vec.Vec String),
      (it : alloc.vec.Vec _).val = l →
      Usize.max < pending.val.length + (toolUseIds l).length →
      model.CreateMessageRequestParams.push_tool_use_ids_loop it pending =
        fail .maximumSizeExceeded
  | [], it, pending, h, hfit => by
    have := pending.property
    simp [toolUseIds_nil] at hfit
    omega
  | x :: l, it, pending, h, hfit => by
    obtain ⟨it1, h1, h1v⟩ := alloc.vec.into_iter.IteratorIntoIter.next_eq_some it x l h
    rcases x with t | t | t | tu | t
    · rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body, h1]
      simpa using push_loop_fail l it1 pending h1v (by simpa [toolUseIds_text_cons,
        toolUseIds_image_cons, toolUseIds_audio_cons, toolUseIds_toolResult_cons] using hfit)
    · rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body, h1]
      simpa using push_loop_fail l it1 pending h1v (by simpa [toolUseIds_text_cons,
        toolUseIds_image_cons, toolUseIds_audio_cons, toolUseIds_toolResult_cons] using hfit)
    · rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body, h1]
      simpa using push_loop_fail l it1 pending h1v (by simpa [toolUseIds_text_cons,
        toolUseIds_image_cons, toolUseIds_audio_cons, toolUseIds_toolResult_cons] using hfit)
    · rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body, h1]
      by_cases hlt : pending.val.length < Usize.max
      · have := push_loop_fail l it1
          (alloc.vec.Vec.from (pending.val ++ [tu.id]) (by rw [List.length_append]; exact hlt)) h1v
          (by rw [alloc.vec.Vec.from_val, List.length_append, List.length_singleton]
              simp only [toolUseIds_toolUse_cons, List.length_cons] at hfit; omega)
        simp only [bind_ok, uncurry_apply_pair, alloc.string.String.Insts.CoreCloneClone.clone,
          push_eq_ok pending tu.id hlt]
        simpa using this
      · simp only [bind_ok, uncurry_apply_pair, alloc.string.String.Insts.CoreCloneClone.clone,
          push_eq_fail pending tu.id hlt, bind_fail]
    · rw [push_loop_unfold, model.CreateMessageRequestParams.push_tool_use_ids_loop.body, h1]
      simpa using push_loop_fail l it1 pending h1v (by simpa [toolUseIds_text_cons,
        toolUseIds_image_cons, toolUseIds_audio_cons, toolUseIds_toolResult_cons] using hfit)

/-! ### `collect_pending` -/

theorem collect_loop_unfold (iter : core.slice.iter.Iter model.SamplingMessage)
    (pending : alloc.vec.Vec String) :
    model.CreateMessageRequestParams.collect_pending_loop iter pending =
      (do
        let c ← model.CreateMessageRequestParams.collect_pending_loop.body iter pending
        match c with
        | .done y => ok y
        | .cont (it', p') => model.CreateMessageRequestParams.collect_pending_loop it' p') := by
  conv_lhs => unfold model.CreateMessageRequestParams.collect_pending_loop; rw [loop]
  congr 1
  funext c
  rcases c with ⟨it', p'⟩ | y <;> rfl

theorem push_tool_use_ids_eq (msg : model.SamplingMessage) (pending : alloc.vec.Vec String)
    (h : pending.val.length + (toolUseIds (contentItems msg.content)).length ≤ Usize.max) :
    ∃ v : alloc.vec.Vec String,
      model.CreateMessageRequestParams.push_tool_use_ids msg pending = ok v ∧
        v.val = pending.val ++ toolUseIds (contentItems msg.content) := by
  obtain ⟨it, hit, hv⟩ := iter_eq msg.content
  obtain ⟨v, hl, hvv⟩ := push_loop_eq _ it pending hv h
  exact ⟨v, by rw [model.CreateMessageRequestParams.push_tool_use_ids, hit, bind_ok, hl], hvv⟩

theorem push_tool_use_ids_eq_fail (msg : model.SamplingMessage) (pending : alloc.vec.Vec String)
    (h : Usize.max < pending.val.length + (toolUseIds (contentItems msg.content)).length) :
    model.CreateMessageRequestParams.push_tool_use_ids msg pending = fail .maximumSizeExceeded := by
  obtain ⟨it, hit, hv⟩ := iter_eq msg.content
  rw [model.CreateMessageRequestParams.push_tool_use_ids, hit, bind_ok,
    push_loop_fail _ it pending hv h]

theorem collect_loop_eq (s : Slice model.SamplingMessage) :
    ∀ (n i : Nat) (pending : alloc.vec.Vec String), s.val.length - i = n →
      PendingFits pending.val (s.val.drop i) →
      ∃ v : alloc.vec.Vec String, v.val = (collectPending pending.val (s.val.drop i)).1 ∧
        model.CreateMessageRequestParams.collect_pending_loop ⟨s, i⟩ pending =
          (match (collectPending pending.val (s.val.drop i)).2 with
          | none => ok (.Ok (), v)
          | some id => do
            let m ← unmatchedOutcome id
            ok (.Err m, v))
  | 0, i, pending, hn, _ => by
    have hge : s.val.length ≤ i := by omega
    refine ⟨pending, by simp [List.drop_eq_nil_of_le hge, collectPending], ?_⟩
    rw [collect_loop_unfold, model.CreateMessageRequestParams.collect_pending_loop.body,
      core.slice.iter.IteratorSliceIter.next_eq_none_of_le s i hge]
    simp [List.drop_eq_nil_of_le hge, collectPending]
  | n + 1, i, pending, hn, hpf => by
    have hlt : i < s.val.length := by omega
    have ih := collect_loop_eq s n (i + 1)
    rw [List.drop_eq_getElem_cons hlt] at hpf ⊢
    rw [collect_loop_unfold, model.CreateMessageRequestParams.collect_pending_loop.body,
      core.slice.iter.IteratorSliceIter.next_eq_some_of_lt s i hlt]
    simp only [bind_ok, uncurry_apply_pair]
    generalize s.val[i] = msg at hpf ⊢
    rcases msg with ⟨role, content, mt⟩
    cases role
    · -- User
      simp only [role_eq_user_assistant, role_eq_self, bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v1, hv1, htake⟩ := take_tool_result_ids_eq ⟨.User, content, mt⟩ pending
      rw [htake]
      simp only [PendingFits, collectPending] at hpf ⊢
      revert hv1 hpf
      rcases takeToolResults pending.val (contentItems content) with ⟨p', _ | id⟩
      · intro hpf hv1
        obtain ⟨v, hv, hl⟩ := ih v1 (by omega) (by rw [hv1]; exact hpf)
        rw [hv1] at hv hl
        refine ⟨v, hv, ?_⟩
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
        exact hl
      · intro _ hv1
        refine ⟨v1, hv1, ?_⟩
        rcases unmatchedOutcome_cases id with ⟨m, hm⟩ | ⟨e, he⟩
        · simp [hm, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_err]
        · simp [he]
    · -- Assistant
      simp only [PendingFits, collectPending] at hpf ⊢
      obtain ⟨v1, hpush, hv1⟩ := push_tool_use_ids_eq ⟨.Assistant, content, mt⟩ pending hpf.1
      simp only [role_eq_self, hpush, bind_ok, ↓reduceIte]
      obtain ⟨v, hv, hl⟩ := ih v1 (by omega) (by rw [hv1]; exact hpf.2)
      rw [hv1] at hv hl
      exact ⟨v, hv, hl⟩

theorem collect_loop_fail_pending (s : Slice model.SamplingMessage) :
    ∀ (n i : Nat) (pending : alloc.vec.Vec String), s.val.length - i = n →
      ¬ PendingFits pending.val (s.val.drop i) →
      model.CreateMessageRequestParams.collect_pending_loop ⟨s, i⟩ pending =
        fail .maximumSizeExceeded
  | 0, i, pending, hn, hpf => by
    have hge : s.val.length ≤ i := by omega
    simp [List.drop_eq_nil_of_le hge, PendingFits] at hpf
  | n + 1, i, pending, hn, hpf => by
    have hlt : i < s.val.length := by omega
    have ih := collect_loop_fail_pending s n (i + 1)
    rw [List.drop_eq_getElem_cons hlt] at hpf
    rw [collect_loop_unfold, model.CreateMessageRequestParams.collect_pending_loop.body,
      core.slice.iter.IteratorSliceIter.next_eq_some_of_lt s i hlt]
    simp only [bind_ok, uncurry_apply_pair]
    generalize s.val[i] = msg at hpf ⊢
    rcases msg with ⟨role, content, mt⟩
    cases role
    · simp only [role_eq_user_assistant, role_eq_self, bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v1, hv1, htake⟩ := take_tool_result_ids_eq ⟨.User, content, mt⟩ pending
      rw [htake]
      simp only [PendingFits] at hpf
      revert hv1 hpf
      rcases takeToolResults pending.val (contentItems content) with ⟨p', _ | id⟩
      · intro hpf hv1
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
        exact ih v1 (by omega) (by rw [hv1]; exact hpf)
      · intro hpf _
        exact absurd trivial hpf
    · simp only [PendingFits, not_and_or] at hpf
      by_cases hlen : pending.val.length + (toolUseIds (contentItems content)).length ≤ Usize.max
      · obtain ⟨v1, hpush, hv1⟩ := push_tool_use_ids_eq ⟨.Assistant, content, mt⟩ pending hlen
        simp only [role_eq_self, hpush, bind_ok, ↓reduceIte]
        exact ih v1 (by omega) (by rw [hv1]; exact hpf.resolve_left (not_not.2 hlen))
      · have hlen' :
            Usize.max < pending.val.length + (toolUseIds (contentItems content)).length := by
          omega
        simp only [role_eq_self, bind_ok, ↓reduceIte,
          push_tool_use_ids_eq_fail ⟨.Assistant, content, mt⟩ pending hlen', bind_fail]

theorem collect_pending_eq (messages : Slice model.SamplingMessage)
    (pending : alloc.vec.Vec String) (h : PendingFits pending.val messages.val) :
    ∃ v : alloc.vec.Vec String, v.val = (collectPending pending.val messages.val).1 ∧
      model.CreateMessageRequestParams.collect_pending messages pending =
        (match (collectPending pending.val messages.val).2 with
        | none => ok (.Ok (), v)
        | some id => do
          let m ← unmatchedOutcome id
          ok (.Err m, v)) := by
  obtain ⟨v, hv, hl⟩ := collect_loop_eq messages _ 0 pending rfl (by rw [List.drop_zero]; exact h)
  rw [List.drop_zero] at hv hl
  refine ⟨v, hv, ?_⟩
  rw [model.CreateMessageRequestParams.collect_pending,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok, hl]

theorem collect_pending_fail (messages : Slice model.SamplingMessage)
    (pending : alloc.vec.Vec String) (h : ¬ PendingFits pending.val messages.val) :
    model.CreateMessageRequestParams.collect_pending messages pending =
      fail .maximumSizeExceeded := by
  rw [model.CreateMessageRequestParams.collect_pending,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok,
    collect_loop_fail_pending messages _ 0 pending rfl (by rw [List.drop_zero]; exact h)]

/-! ### `validate_tool_use_result_balance` and `validate` -/

theorem balance_eq (self : model.CreateMessageRequestParams)
    (h : PendingFits [] self.messages.val) :
    model.CreateMessageRequestParams.validate_tool_use_result_balance self =
      (match collectPending [] self.messages.val with
      | (_, some id) => do
        let m ← unmatchedOutcome id
        ok (.Err m)
      | (ids, none) =>
        if ids = [] then ok (.Ok ())
        else do
          let m ← ExtModel.growString (unbalancedMessage ids)
          ok (.Err m)) := by
  obtain ⟨v, hv, hc⟩ := collect_pending_eq (alloc.vec.Vec.deref self.messages)
    (alloc.vec.Vec.new String) (by simpa [alloc.vec.Vec.deref, vec_new_val] using h)
  simp only [alloc.vec.Vec.deref, Slice.from_val, vec_new_val] at hv hc
  rw [model.CreateMessageRequestParams.validate_tool_use_result_balance]
  simp only [alloc.vec.Vec.deref] at *
  rw [hc]
  revert hv
  rcases collectPending [] self.messages.val with ⟨ids, _ | id⟩
  · intro hv
    obtain ⟨b, hb, hbv⟩ := exists_ok_of_spec (alloc.vec.Vec.is_empty_spec v)
    simp only [bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hb]
    rw [hbv, hv]
    by_cases hids : ids = []
    · simp [hids]
    · simp only [hids, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [model.prim.unbalanced_tool_use_message, hv]
      rfl
  · intro hv
    rcases unmatchedOutcome_cases id with ⟨m, hm⟩ | ⟨e, he⟩
    · simp [hm, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_err]
    · simp [he]

theorem balance_fail_pending (self : model.CreateMessageRequestParams)
    (h : ¬ PendingFits [] self.messages.val) :
    model.CreateMessageRequestParams.validate_tool_use_result_balance self =
      fail .maximumSizeExceeded := by
  rw [model.CreateMessageRequestParams.validate_tool_use_result_balance,
    collect_pending_fail _ _ (by simpa [alloc.vec.Vec.deref, vec_new_val] using h), bind_fail]

theorem validate_eq_balance (self : model.CreateMessageRequestParams)
    (h : messagesError self.messages.val = none) :
    model.CreateMessageRequestParams.validate self =
      model.CreateMessageRequestParams.validate_tool_use_result_balance self := by
  rw [model.CreateMessageRequestParams.validate, validate_messages_eq]
  simp only [alloc.vec.Vec.deref, Slice.from_val, h, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  conv_rhs =>
    rw [← Aeneas.Std.bind_pure
      (model.CreateMessageRequestParams.validate_tool_use_result_balance self)]
  congr 1
  funext r1
  cases r1 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_err]

theorem validate_eq_err (self : model.CreateMessageRequestParams) (e : String)
    (h : messagesError self.messages.val = some e) :
    model.CreateMessageRequestParams.validate self = ok (.Err e) := by
  rw [model.CreateMessageRequestParams.validate, validate_messages_eq]
  simp only [alloc.vec.Vec.deref, Slice.from_val, h, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_err]

/-! ### Vectors and compositions -/

theorem thousand_le_maxStringBytes : 1000 ≤ ExtModel.maxStringBytes :=
  Proofs.External.Base64Std.thousand_le_maxStringBytes

theorem three_le_usize_max : 3 ≤ Usize.max := by scalar_tac

theorem roleError_eq_none {r : model.Role} {item : model.SamplingMessageContentBlock}
    (h1 : isToolUse item = false) (h2 : isToolResult item = false) : roleError r item = none := by
  cases r <;> cases item <;> simp_all [isToolUse, isToolResult, roleError]

theorem toolUseIds_eq_nil :
    ∀ items : List model.SamplingMessageContentBlock,
      (∀ item ∈ items, isToolUse item = false) → toolUseIds items = []
  | [], _ => rfl
  | x :: l, h => by
    have ih := toolUseIds_eq_nil l (fun item hi => h item (List.mem_cons_of_mem _ hi))
    have hx := h x List.mem_cons_self
    rcases x with t | t | t | t | t
    · rw [toolUseIds_text_cons, ih]
    · rw [toolUseIds_image_cons, ih]
    · rw [toolUseIds_audio_cons, ih]
    · simp [isToolUse] at hx
    · rw [toolUseIds_toolResult_cons, ih]

theorem takeToolResults_eq_self (pending : List String) :
    ∀ items : List model.SamplingMessageContentBlock,
      (∀ item ∈ items, isToolResult item = false) → takeToolResults pending items = (pending, none)
  | [], _ => rfl
  | x :: l, h => by
    have ih := takeToolResults_eq_self pending l (fun item hi => h item (List.mem_cons_of_mem _ hi))
    have hx := h x List.mem_cons_self
    rcases x with t | t | t | t | t
    · simpa [takeToolResults] using ih
    · simpa [takeToolResults] using ih
    · simpa [takeToolResults] using ih
    · simpa [takeToolResults] using ih
    · simp [isToolResult] at hx

theorem no_tool_items :
    ∀ msgs : List model.SamplingMessage,
      (∀ msg ∈ msgs, ∀ item ∈ contentItems msg.content,
        isToolUse item = false ∧ isToolResult item = false) →
      messagesError msgs = none ∧ collectPending [] msgs = ([], none) ∧ PendingFits [] msgs
  | [], _ => ⟨rfl, rfl, trivial⟩
  | msg :: rest, h => by
    obtain ⟨ih1, ih2, ih3⟩ := no_tool_items rest (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have hmsg := h msg List.mem_cons_self
    have hU : toolUseIds (contentItems msg.content) = [] :=
      toolUseIds_eq_nil _ (fun item hi => (hmsg item hi).1)
    have hR : takeToolResults [] (contentItems msg.content) = ([], none) :=
      takeToolResults_eq_self [] _ (fun item hi => (hmsg item hi).2)
    have hE : messageError msg = none := by
      unfold messageError
      have hf : (contentItems msg.content).findSome? (roleError msg.role) = none := by
        rw [List.findSome?_eq_none_iff]
        intro item hi
        exact roleError_eq_none (hmsg item hi).1 (hmsg item hi).2
      have ha : (contentItems msg.content).any isToolResult = false := by
        rw [List.any_eq_false]
        intro item hi
        simp [(hmsg item hi).2]
      simp [hf, ha]
    refine ⟨?_, ?_, ?_⟩
    · simp only [messagesError] at ih1 ⊢
      simp [hE, ih1]
    · rcases hr : msg.role
      · simp [collectPending, hr, hR, ih2]
      · simp [collectPending, hr, hU, ih2]
    · rcases hr : msg.role
      · simp [PendingFits, hr, hR, ih3]
      · simp [PendingFits, hr, hU, ih3, usize_max_pos.le]

/-- A successful `user_text` or `assistant_text` builds a message holding one text item. -/
theorem content_of_text_eq_ok {T0 : Type} (inst : core.convert.Into T0 String) (text : T0)
    (msg : model.SamplingMessage) (role : model.Role)
    (h : (do
      let smcb ← model.SamplingMessageContentBlock.text inst text
      model.SamplingMessage.new (core.convert.IntoFrom (core.convert.FromSame
        model.SamplingMessageContentBlock)) role smcb) = ok msg) :
    msg.role = role ∧ ∃ t, msg.content = .Single (.Text t) := by
  obtain ⟨smcb, h1, h2⟩ := bind_eq_ok_iff.1 h
  obtain ⟨tc, _, h3⟩ := bind_eq_ok_iff.1 h1
  rw [ok.injEq] at h3
  subst h3
  simp only [model.SamplingMessage.new, core.convert.IntoFrom.into,
    core.convert.FromSame.from, bind_ok, ok.injEq] at h2
  subst h2
  exact ⟨rfl, tc, rfl⟩

/-- `validate_tool_use_result_balance` returns `balanceResult` under (B), as an equation. -/
theorem balance_eq_ok (self : model.CreateMessageRequestParams)
    (h : BalanceFits self.messages.val) :
    model.CreateMessageRequestParams.validate_tool_use_result_balance self =
      ok (balanceResult self.messages.val) := by
  obtain ⟨hp, hm⟩ := h
  rw [balance_eq self hp]
  revert hm
  unfold balanceResult
  rcases collectPending [] self.messages.val with ⟨ids, _ | id⟩
  · rcases ids with _ | ⟨x, xs⟩
    · intro _
      simp only [↓reduceIte]
    · intro hm
      unfold MessageFits at hm
      simp only [reduceCtorEq, ↓reduceIte, ExtModel.growString, hm, bind_ok]
  · intro hm
    dsimp only at hm ⊢
    rw [unmatchedOutcome_eq_ok hm, bind_ok]

/-- The balance text of no id fits. -/
theorem messageFits_unbalancedMessage_nil : MessageFits (unbalancedMessage []) := by
  have hm := thousand_le_maxStringBytes
  have he : unbalancedMessage [] = "ToolUse with id(s) [] not balanced with ToolResult" := by
    simp [unbalancedMessage, ExtModel.stringsDebug]
  unfold MessageFits
  rw [he]
  exact le_trans (by decide +kernel) hm

/-- A successful `assistant_tool_use` call converted its `name`. -/
theorem name_into_eq_ok_of_assistant_tool_use {T0 T1 : Type}
    (inst0 : core.convert.Into T0 String) (inst1 : core.convert.Into T1 String) (id : T0)
    («name» : T1) (input : serde_json.map.Map String serde_json.value.Value)
    (msg : model.SamplingMessage)
    (h : model.SamplingMessage.assistant_tool_use inst0 inst1 id «name» input = ok msg) :
    ∃ n, inst1.into «name» = ok n := by
  simp only [model.SamplingMessage.assistant_tool_use, model.SamplingMessageContentBlock.tool_use,
    model.content.ToolUseContent.new] at h
  cases h1 : inst0.into id <;> cases h2 : inst1.into «name» <;> simp_all

end Proofs.Model.Sampling

/-! ## `ToolChoice` (upstream lines 2894–2912) -/

namespace rmcp.model.ToolChoice

/-- **Spec theorem for `rmcp::model::ToolChoice::auto`** (O01)

`ToolChoice { mode: Some(ToolChoiceMode::Auto) }` (upstream lines 2895–2899). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem auto_spec :
    auto ⦃ (result : model.ToolChoice) =>
      result = { mode := some model.ToolChoiceMode.Auto } ⦄ := by
  simp only [auto, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ToolChoice::required`** (O02)

`ToolChoice { mode: Some(ToolChoiceMode::Required) }` (upstream lines 2901–2905). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem required_spec :
    required ⦃ (result : model.ToolChoice) =>
      result = { mode := some model.ToolChoiceMode.Required } ⦄ := by
  simp only [required, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ToolChoice::none`** (O03)

`ToolChoice { mode: Some(ToolChoiceMode::None) }` (upstream lines 2907–2911): the mode "must not
use tools" (line 2876), not the absent mode `{ mode: None }` of the derived `Default` (line 2881;
recorded behaviour OR10). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem none_spec :
    model.ToolChoice.none ⦃ (result : model.ToolChoice) =>
      result = { mode := some model.ToolChoiceMode.None } ⦄ := by
  simp only [model.ToolChoice.none, WP.spec_ok]

end rmcp.model.ToolChoice

/-! ## `SamplingContent` (upstream lines 2950–3011) -/

namespace rmcp.model.SamplingContent

/-- **Spec theorem for `rmcp::model::SamplingContent::default`** (O04)

`SamplingContent::Multiple(Vec::new())`, the empty content (upstream lines 2950–2954; recorded
behaviour OR11). Generic in `T`. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec (T : Type) :
    Insts.CoreDefaultDefault.default T ⦃ (result : model.SamplingContent T) =>
      result = .Multiple (alloc.vec.Vec.new T) ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SamplingContent::iter`** (O05, intermediate, patch 18)

The iterator yields the items of the content in order (`contentItems`): `[item]` for
`Single(item)`, the vector's elements for `Multiple(items)` (upstream lines 2966–2972; patched
lines 3010–3020, hunk E1: `Vec::new()` and `push(item)` instead of `vec![item]`, the same
one-element vector). The returned `vec::IntoIter` is stated by its list (the Aeneas library's
`IntoIter` is the vector). No premise (a vector built from a `Single` has one element, one built
from a `Multiple` as many as the source vector). Placement: intermediate (called by
`validate_message`, `push_tool_use_ids`, `take_tool_result_ids` of O34), `Internal`. -/
@[step]
theorem iter_spec {T : Type} (self : model.SamplingContent T) :
    iter self ⦃ (result : alloc.vec.into_iter.IntoIter T) =>
      (result : alloc.vec.Vec T).val = contentItems self ⦄ := by
  obtain ⟨it, h, hv⟩ := Proofs.Model.Sampling.iter_eq self
  rw [h]
  exact (WP.spec_ok (α := alloc.vec.into_iter.IntoIter T) _).2 hv

/-- **Spec theorem for `rmcp::model::SamplingContent::from`** (`From<T>`, O09)

`SamplingContent::Single(item)` (upstream lines 3001–3005). Generic in `T`: for `T` a vector
type, `From<T>` (not `From<Vec<T>>`) gives a `Single` holding the vector when the caller names
this impl. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreConvertFrom.from_spec {T : Type} (item : T) :
    Insts.CoreConvertFrom.from item ⦃ (result : model.SamplingContent T) =>
      result = .Single item ⦄ := by
  simp only [Insts.CoreConvertFrom.from, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SamplingContent::from`** (`From<Vec<T>>`, O10)

`SamplingContent::Multiple(items)`, the vector unchanged (upstream lines 3007–3011). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreConvertFromVec.from_spec {T : Type} (items : alloc.vec.Vec T) :
    Insts.CoreConvertFromVec.from items ⦃ (result : model.SamplingContent T) =>
      result = .Multiple items ⦄ := by
  simp only [Insts.CoreConvertFromVec.from, WP.spec_ok]

end rmcp.model.SamplingContent

/-! ## `SamplingMessageContentBlock` accessors and constructors (upstream lines 2975–3066) -/

namespace rmcp.model.SamplingMessageContentBlock

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::as_text`** (O06)

`Some(text)` for `Text(text)`, `None` for every other variant (upstream lines 2977–2982). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem as_text_spec (self : model.SamplingMessageContentBlock) :
    as_text self ⦃ (result : Option model.content.TextContent) =>
      result =
        match self with
        | .Text text => some text
        | _ => none ⦄ := by
  cases self <;> simp only [as_text, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::as_tool_use`** (O07)

`Some(tool_use)` for `ToolUse(tool_use)`, `None` for every other variant (upstream lines
2985–2990). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem as_tool_use_spec (self : model.SamplingMessageContentBlock) :
    as_tool_use self ⦃ (result : Option model.content.ToolUseContent) =>
      result =
        match self with
        | .ToolUse tool_use => some tool_use
        | _ => none ⦄ := by
  cases self <;> simp only [as_tool_use, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::as_tool_result`** (O08)

`Some(tool_result)` for `ToolResult(tool_result)`, `None` for every other variant (upstream lines
2993–2998). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem as_tool_result_spec (self : model.SamplingMessageContentBlock) :
    as_tool_result self ⦃ (result : Option model.content.ToolResultContent) =>
      result =
        match self with
        | .ToolResult tool_result => some tool_result
        | _ => none ⦄ := by
  cases self <;> simp only [as_tool_result, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::text`** (O11, intermediate)

`Text(TextContent::new(text))` (upstream lines 3055–3057): `Text { text: text_string, meta: None,
annotations: None }` (`TextContent::new`, `model/content.rs` lines 38–44). Premise: the caller's
conversion returns `text_string` (caller code). Placement: intermediate (called by `user_text`,
`assistant_text` and the `From<String>`, `From<&str>` impls), `Internal`. -/
@[step]
theorem text_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    model.SamplingMessageContentBlock.text coreconvertIntoT0StringInst text ⦃
      (result : model.SamplingMessageContentBlock) =>
      result = .Text { text := text_string, «meta» := none, annotations := none } ⦄ := by
  simp only [model.SamplingMessageContentBlock.text, model.content.TextContent.new, h_text_into,
    bind_ok, WP.spec_ok]

/-- **O11 failure companion**: if the caller's conversion fails with `e`, `text` fails with `e`
(the only fallible step, inside `TextContent::new`). Placement: `Internal`. -/
theorem text_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (e : Error) (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    model.SamplingMessageContentBlock.text coreconvertIntoT0StringInst text = fail e := by
  simp only [model.SamplingMessageContentBlock.text, model.content.TextContent.new, h_text_into,
    bind_fail]

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::tool_use`** (O12, intermediate)

`ToolUse(ToolUseContent::new(id, name, input))` (upstream lines 3059–3061): `ToolUse { id:
id_string, name: name_string, input, meta: None }` (`ToolUseContent::new`, `model/content.rs` lines
216–223: `id.into()` before `name.into()`). Premises: the two conversions return `id_string`,
`name_string` (caller code). Placement: intermediate (called by `assistant_tool_use`), `Internal`.
-/
@[step]
theorem tool_use_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string name_string : String)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = ok name_string) :
    tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input ⦃
      (result : model.SamplingMessageContentBlock) =>
      result = .ToolUse { id := id_string, «name» := name_string, input, «meta» := none } ⦄ := by
  simp only [tool_use, model.content.ToolUseContent.new, h_id_into, h_name_into, bind_ok,
    WP.spec_ok]

/-- **O12 failure companion (`id`)**: if the conversion of `id` fails with `e`, `tool_use` fails
with `e` (`id` is converted first; `name` is not converted). Placement: `Internal`. -/
theorem tool_use_fail_id {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = fail e) :
    tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input =
      fail e := by
  simp only [tool_use, model.content.ToolUseContent.new, h_id_into, bind_fail]

/-- **O12 failure companion (`name`)**: if `id` converts and the conversion of `name` fails with
`e`, `tool_use` fails with `e`. Placement: `Internal`. -/
theorem tool_use_fail_name {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string : String) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = fail e) :
    tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input =
      fail e := by
  simp only [tool_use, model.content.ToolUseContent.new, h_id_into, h_name_into, bind_ok,
    bind_fail]

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::tool_result`** (O13,
intermediate)

`ToolResult(ToolResultContent::new(tool_use_id, content))` (upstream lines 3063–3065):
`ToolResult { meta: None, tool_use_id: tool_use_id_string, content, structured_content: None,
is_error: None }` (`ToolResultContent::new`, `model/content.rs` lines 227–235). Premise: the
conversion returns `tool_use_id_string` (caller code). Placement: intermediate (called by
`user_tool_result`), `Internal`. -/
@[step]
theorem tool_result_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock)
    (tool_use_id_string : String)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = ok tool_use_id_string) :
    tool_result coreconvertIntoT0StringInst tool_use_id content ⦃
      (result : model.SamplingMessageContentBlock) =>
      result =
        .ToolResult
          { «meta» := none, tool_use_id := tool_use_id_string, content,
            structured_content := none, is_error := none } ⦄ := by
  simp only [tool_result, model.content.ToolResultContent.new, h_tool_use_id_into, bind_ok,
    WP.spec_ok]

/-- **O13 failure companion**: if the conversion of `tool_use_id` fails with `e`, `tool_result`
fails with `e`. Placement: `Internal`. -/
theorem tool_result_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock) (e : Error)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = fail e) :
    tool_result coreconvertIntoT0StringInst tool_use_id content = fail e := by
  simp only [tool_result, model.content.ToolResultContent.new, h_tool_use_id_into, bind_fail]

end rmcp.model.SamplingMessageContentBlock

/-! ## `SamplingMessage` constructors (upstream lines 3068–3110) -/

namespace rmcp.model.SamplingMessage

/-- **Spec theorem for `rmcp::model::SamplingMessage::new`** (O14, intermediate)

`SamplingMessage { role, content: SamplingContent::Single(content.into()), meta: None }` (upstream
lines 3069–3075). Premise: the caller's `Into<SamplingMessageContentBlock>` returns `block`
(caller code; any instance, the SDK's callers O16–O19 pass the identity). Placement: intermediate
(called by `user_text`, `assistant_text`, `user_tool_result`, `assistant_tool_use`), `Internal`. -/
@[step]
theorem new_spec {T0 : Type}
    (coreconvertIntoT0SamplingMessageContentBlockInst :
      core.convert.Into T0 model.SamplingMessageContentBlock)
    (role : model.Role) (content : T0) (block : model.SamplingMessageContentBlock)
    (h_content_into : coreconvertIntoT0SamplingMessageContentBlockInst.into content = ok block) :
    new coreconvertIntoT0SamplingMessageContentBlockInst role content ⦃
      (result : model.SamplingMessage) =>
      result = { role, content := .Single block, «meta» := none } ⦄ := by
  simp only [new, h_content_into, bind_ok, WP.spec_ok]

/-- **O14 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`.
Placement: `Internal`. -/
theorem new_fail {T0 : Type}
    (coreconvertIntoT0SamplingMessageContentBlockInst :
      core.convert.Into T0 model.SamplingMessageContentBlock)
    (role : model.Role) (content : T0) (e : Error)
    (h_content_into : coreconvertIntoT0SamplingMessageContentBlockInst.into content = fail e) :
    new coreconvertIntoT0SamplingMessageContentBlockInst role content = fail e := by
  simp only [new, h_content_into, bind_fail]

/-- **Spec theorem for `rmcp::model::SamplingMessage::new_multiple`** (O15)

`SamplingMessage { role, content: SamplingContent::Multiple(contents), meta: None }` (upstream
lines 3077–3083), the vector unchanged (also empty, OR5). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem new_multiple_spec (role : model.Role)
    (contents : alloc.vec.Vec model.SamplingMessageContentBlock) :
    new_multiple role contents ⦃ (result : model.SamplingMessage) =>
      result = { role, content := .Multiple contents, «meta» := none } ⦄ := by
  simp only [new_multiple, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SamplingMessage::user_text`** (O16)

`SamplingMessage::new(Role::User, SamplingMessageContentBlock::text(text))` (upstream lines
3085–3087): role `User`, one item `Text { text: text_string, meta: None, annotations: None }`
(`TextContent::new`, `model/content.rs` lines 38–44), no meta. Premise: the caller's conversion
returns `text_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem user_text_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    user_text coreconvertIntoT0StringInst text ⦃ (result : model.SamplingMessage) =>
      result =
        { role := .User,
          content := .Single (.Text { text := text_string, «meta» := none, annotations := none }),
          «meta» := none } ⦄ := by
  simp only [user_text, model.SamplingMessageContentBlock.text, model.content.TextContent.new,
    h_text_into, bind_ok, new, core.convert.IntoFrom.into,
    core.convert.FromSame.from, WP.spec_ok]

/-- **O16 failure companion**: if the caller's conversion fails with `e`, `user_text` fails with
`e`. Placement: top-level, `Specs`. -/
theorem user_text_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (e : Error) (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    user_text coreconvertIntoT0StringInst text = fail e := by
  simp only [user_text, model.SamplingMessageContentBlock.text, model.content.TextContent.new,
    h_text_into, bind_fail]

/-- **Spec theorem for `rmcp::model::SamplingMessage::assistant_text`** (O17)

`SamplingMessage::new(Role::Assistant, SamplingMessageContentBlock::text(text))` (upstream lines
3089–3091): role `Assistant`, one item `Text { text: text_string, meta: None, annotations: None }`
(`TextContent::new`, `model/content.rs` lines 38–44), no meta. Premise: the caller's conversion
returns `text_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem assistant_text_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    assistant_text coreconvertIntoT0StringInst text ⦃ (result : model.SamplingMessage) =>
      result =
        { role := .Assistant,
          content := .Single (.Text { text := text_string, «meta» := none, annotations := none }),
          «meta» := none } ⦄ := by
  simp only [assistant_text, model.SamplingMessageContentBlock.text,
    model.content.TextContent.new, h_text_into, bind_ok, new, 
    core.convert.IntoFrom.into, core.convert.FromSame.from, WP.spec_ok]

/-- **O17 failure companion**: if the caller's conversion fails with `e`, `assistant_text` fails
with `e`. Placement: top-level, `Specs`. -/
theorem assistant_text_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (text : T0) (e : Error)
    (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    assistant_text coreconvertIntoT0StringInst text = fail e := by
  simp only [assistant_text, model.SamplingMessageContentBlock.text,
    model.content.TextContent.new, h_text_into, bind_fail]

/-- **Spec theorem for `rmcp::model::SamplingMessage::user_tool_result`** (O18)

`SamplingMessage::new(Role::User, SamplingMessageContentBlock::tool_result(tool_use_id, content))`
(upstream lines 3093–3098): role `User`, one item `ToolResult { meta: None, tool_use_id:
tool_use_id_string, content, structured_content: None, is_error: None }` (`ToolResultContent::new`,
`model/content.rs` lines 227–235), no meta. Premise: the conversion returns `tool_use_id_string`
(caller code). Placement: top-level, `Specs`. -/
@[step]
theorem user_tool_result_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (tool_use_id : T0)
    (content : alloc.vec.Vec model.content.ContentBlock) (tool_use_id_string : String)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = ok tool_use_id_string) :
    user_tool_result coreconvertIntoT0StringInst tool_use_id content ⦃
      (result : model.SamplingMessage) =>
      result =
        { role := .User,
          content :=
            .Single
              (.ToolResult
                { «meta» := none, tool_use_id := tool_use_id_string, content,
                  structured_content := none, is_error := none }),
          «meta» := none } ⦄ := by
  simp only [user_tool_result, model.SamplingMessageContentBlock.tool_result,
    model.content.ToolResultContent.new, h_tool_use_id_into, bind_ok, new, 
    core.convert.IntoFrom.into, core.convert.FromSame.from, WP.spec_ok]

/-- **O18 failure companion**: if the conversion of `tool_use_id` fails with `e`,
`user_tool_result` fails with `e`. Placement: top-level, `Specs`. -/
theorem user_tool_result_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (tool_use_id : T0)
    (content : alloc.vec.Vec model.content.ContentBlock) (e : Error)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = fail e) :
    user_tool_result coreconvertIntoT0StringInst tool_use_id content = fail e := by
  simp only [user_tool_result, model.SamplingMessageContentBlock.tool_result,
    model.content.ToolResultContent.new, h_tool_use_id_into, bind_fail]

/-- **Spec theorem for `rmcp::model::SamplingMessage::assistant_tool_use`** (O19)

`SamplingMessage::new(Role::Assistant, SamplingMessageContentBlock::tool_use(id, name, input))`
(upstream lines 3100–3109): role `Assistant`, one item `ToolUse { id: id_string, name:
name_string, input, meta: None }` (`ToolUseContent::new`, `model/content.rs` lines 216–223, `id`
converted before `name`), no meta. Premises: the two conversions return `id_string`,
`name_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem assistant_tool_use_spec {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string name_string : String)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = ok name_string) :
    assistant_tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input ⦃
      (result : model.SamplingMessage) =>
      result =
        { role := .Assistant,
          content :=
            .Single (.ToolUse { id := id_string, «name» := name_string, input, «meta» := none }),
          «meta» := none } ⦄ := by
  simp only [assistant_tool_use, model.SamplingMessageContentBlock.tool_use,
    model.content.ToolUseContent.new, h_id_into, h_name_into, bind_ok, new,
    core.convert.IntoFrom.into, 
    core.convert.FromSame.from, WP.spec_ok]

/-- **O19 failure companion (`id`)**: if the conversion of `id` fails with `e`,
`assistant_tool_use` fails with `e` (`id` first; `name` is not converted). Placement: top-level,
`Specs`. -/
theorem assistant_tool_use_fail_id {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = fail e) :
    assistant_tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input =
      fail e := by
  simp only [assistant_tool_use, model.SamplingMessageContentBlock.tool_use,
    model.content.ToolUseContent.new, h_id_into, bind_fail]

/-- **O19 failure companion (`name`)**: if `id` converts and the conversion of `name` fails with
`e`, `assistant_tool_use` fails with `e`. Placement: top-level, `Specs`. -/
theorem assistant_tool_use_fail_name {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string : String) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = fail e) :
    assistant_tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input =
      fail e := by
  simp only [assistant_tool_use, model.SamplingMessageContentBlock.tool_use,
    model.content.ToolUseContent.new, h_id_into, h_name_into, bind_ok, bind_fail]

end rmcp.model.SamplingMessage

/-! ## `From` and `TryFrom` impls of the sampling content (upstream lines 3112–3155) -/

namespace rmcp.model.SamplingMessageContentBlock

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::from`** (`From<TextContent>`,
O20)

`SamplingMessageContentBlock::Text(text)`, the content unchanged (upstream lines 3112–3116). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreConvertFromTextContent.from_spec (text : model.content.TextContent) :
    Insts.CoreConvertFromTextContent.from text ⦃ (result : model.SamplingMessageContentBlock) =>
      result = .Text text ⦄ := by
  simp only [Insts.CoreConvertFromTextContent.from, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::from`** (`From<String>`, O21)

`SamplingMessageContentBlock::text(text)` (upstream lines 3119–3123), with the identity
`Into<String>` of `String`: `Text { text, meta: None, annotations: None }`. No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem Insts.CoreConvertFromString.from_spec (text : String) :
    Insts.CoreConvertFromString.from text ⦃ (result : model.SamplingMessageContentBlock) =>
      result = .Text { text, «meta» := none, annotations := none } ⦄ := by
  simp only [Insts.CoreConvertFromString.from, model.SamplingMessageContentBlock.text,
    model.content.TextContent.new, core.convert.IntoFrom.into,
    core.convert.FromSame.from, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::from`** (`From<&str>`, O22)

`SamplingMessageContentBlock::text(text)` (upstream lines 3125–3129), with the `Into<String>` of
`&str` (`From<&str> for String`): `Text { text: text_string, meta: None, annotations: None }` for
the string `text_string` whose UTF-8 bytes `text` holds. Premise (U): `text.val = utf8Bytes
text_string` (every Rust `&str` is UTF-8). Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreConvertFromShared0Str.from_spec (text : Str) (text_string : String)
    (h_utf8 : text.val = utf8Bytes text_string) :
    Insts.CoreConvertFromShared0Str.from text ⦃ (result : model.SamplingMessageContentBlock) =>
      result = .Text { text := text_string, «meta» := none, annotations := none } ⦄ := by
  simp only [Insts.CoreConvertFromShared0Str.from, model.SamplingMessageContentBlock.text,
    model.content.TextContent.new, core.convert.IntoFrom.into,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, h_utf8,
    Proofs.External.Utf8.utf8Bytes_eq_utf8, Proofs.External.Utf8.strOfBytes?_utf8, bind_ok,
    WP.spec_ok]

/-- **O22 failure companion (Lean only)**: if the bytes of `text` are the UTF-8 encoding of no
string (no Rust `&str` is like that), the model of `From<&str> for String` fails with `undef`, so
`from` does. Premise (Ū). Placement: top-level, `Specs`. -/
theorem Insts.CoreConvertFromShared0Str.from_fail (text : Str)
    (h_utf8 : ∀ s : String, text.val ≠ utf8Bytes s) :
    Insts.CoreConvertFromShared0Str.from text = fail .undef := by
  have h : ExtModel.strOfBytes? text.val = none :=
    (Proofs.External.Utf8.strOfBytes?_eq_none_iff _).2 h_utf8
  simp only [Insts.CoreConvertFromShared0Str.from, model.SamplingMessageContentBlock.text,
    model.content.TextContent.new, core.convert.IntoFrom.into,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, h, bind_fail]

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::try_from`**
(`TryFrom<ContentBlock>`, O23, intermediate)

By the variant (upstream lines 3131–3147): `Text`, `Image`, `Audio` are moved unchanged into the
same variant (`Ok`, with their `meta` and `annotations`); `Resource` gives `Err("Resource content
is not supported in sampling messages")` and `ResourceLink` `Err("ResourceLink content is not
supported in sampling messages")`, `&'static str` texts; no content block becomes a `ToolUse` or
`ToolResult` (recorded behaviour OR9). No premise. Placement: intermediate (called by O24),
`Internal`. -/
@[step]
theorem Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from_spec
    (content : model.content.ContentBlock) :
    Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from content ⦃
      (result : core.result.Result model.SamplingMessageContentBlock Str) =>
      result =
        match content with
        | .Text text => .Ok (.Text text)
        | .Image image => .Ok (.Image image)
        | .Audio audio => .Ok (.Audio audio)
        | .Resource _ => .Err (toStr "Resource content is not supported in sampling messages")
        | .ResourceLink _ =>
          .Err (toStr "ResourceLink content is not supported in sampling messages") ⦄ := by
  cases content <;>
    simp only [Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from, WP.spec_ok]

end rmcp.model.SamplingMessageContentBlock

namespace rmcp.model.SamplingContentSamplingMessageContentBlock

/-- **Spec theorem for `rmcp::model::SamplingContent::try_from`** (`TryFrom<ContentBlock> for
SamplingContent<SamplingMessageContentBlock>`, O24)

`Ok(SamplingContent::Single(content.try_into()?))` (upstream lines 3149–3155): the result of O23
wrapped in `Single`, its error passed on unchanged: `Text`, `Image`, `Audio` become a one-item
content; `Resource` and `ResourceLink` give O23's errors (recorded behaviour OR9). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from_spec
    (content : model.content.ContentBlock) :
    Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from content ⦃
      (result : core.result.Result (model.SamplingContent model.SamplingMessageContentBlock) Str) =>
      result =
        match content with
        | .Text text => .Ok (.Single (.Text text))
        | .Image image => .Ok (.Single (.Image image))
        | .Audio audio => .Ok (.Single (.Audio audio))
        | .Resource _ => .Err (toStr "Resource content is not supported in sampling messages")
        | .ResourceLink _ =>
          .Err (toStr "ResourceLink content is not supported in sampling messages") ⦄ := by
  cases content <;>
    simp only [Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from,
      model.SamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_err,
      bind_ok, WP.spec_ok]

end rmcp.model.SamplingContentSamplingMessageContentBlock

/-! ## `CreateMessageRequestParams` (upstream lines 3239–3381) -/

namespace rmcp.model.CreateMessageRequestParams

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::new`** (O25)

Exactly the struct of upstream lines 3241–3255: `messages` and `max_tokens` the arguments,
unchanged (not checked: no messages, `max_tokens` 0 are accepted, OR5), every other field
(`meta`, `model_preferences`, `system_prompt`, `include_context`, `temperature`,
`stop_sequences`, `metadata`, `tools`, `tool_choice`) `None`. No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem new_spec (messages : alloc.vec.Vec model.SamplingMessage) (max_tokens : Std.U32) :
    new messages max_tokens ⦃ (result : model.CreateMessageRequestParams) =>
      result =
        { «meta» := none, messages, model_preferences := none, system_prompt := none,
          include_context := none, temperature := none, max_tokens, stop_sequences := none,
          metadata := none, tools := none, tool_choice := none } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_model_preferences`** (O26)

`self` with `model_preferences := Some(model_preferences)`, every other field unchanged (upstream
lines 3258–3261; replaces a previous value, OR7). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_model_preferences_spec (self : model.CreateMessageRequestParams)
    (model_preferences : model.ModelPreferences) :
    with_model_preferences self model_preferences ⦃
      (result : model.CreateMessageRequestParams) =>
      result = { self with model_preferences := some model_preferences } ⦄ := by
  simp only [with_model_preferences, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_system_prompt`** (O27)

`self` with `system_prompt := Some(system_prompt.into())`, every other field unchanged (upstream
lines 3264–3267). Premise: the caller's conversion returns `system_prompt_string` (caller code).
Placement: top-level, `Specs`. -/
@[step]
theorem with_system_prompt_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.CreateMessageRequestParams) (system_prompt : T0) (system_prompt_string : String)
    (h_system_prompt_into :
      coreconvertIntoT0StringInst.into system_prompt = ok system_prompt_string) :
    with_system_prompt coreconvertIntoT0StringInst self system_prompt ⦃
      (result : model.CreateMessageRequestParams) =>
      result = { self with system_prompt := some system_prompt_string } ⦄ := by
  simp only [with_system_prompt, h_system_prompt_into, bind_ok, WP.spec_ok]

/-- **O27 failure companion**: if the caller's conversion fails with `e`, `with_system_prompt`
fails with `e` (line 3265, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_system_prompt_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.CreateMessageRequestParams) (system_prompt : T0) (e : Error)
    (h_system_prompt_into : coreconvertIntoT0StringInst.into system_prompt = fail e) :
    with_system_prompt coreconvertIntoT0StringInst self system_prompt = fail e := by
  simp only [with_system_prompt, h_system_prompt_into, bind_fail]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_include_context`** (O28)

`self` with `include_context := Some(include_context)`, every other field unchanged (upstream
lines 3270–3273). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_include_context_spec (self : model.CreateMessageRequestParams)
    (include_context : model.ContextInclusion) :
    with_include_context self include_context ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with include_context := some include_context } ⦄ := by
  simp only [with_include_context, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_temperature`** (O29)

`self` with `temperature := Some(temperature)`, the `f32` stored unchanged and unchecked (any
value, also NaN or outside the documented 0.0 to 1.0 of line 3207; recorded behaviour OR7), every
other field unchanged (upstream lines 3276–3279). `F32` is abstract (decisions OD5, XD3): the
statement says which field is set to which value, nothing about the float. No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_temperature_spec (self : model.CreateMessageRequestParams) (temperature : F32) :
    with_temperature self temperature ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with temperature := some temperature } ⦄ := by
  simp only [with_temperature, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_stop_sequences`** (O30)

`self` with `stop_sequences := Some(stop_sequences)`, the vector unchanged (an empty one gives
`Some([])`, OR7), every other field unchanged (upstream lines 3282–3285). No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem with_stop_sequences_spec (self : model.CreateMessageRequestParams)
    (stop_sequences : alloc.vec.Vec String) :
    with_stop_sequences self stop_sequences ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with stop_sequences := some stop_sequences } ⦄ := by
  simp only [with_stop_sequences, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_metadata`** (O31)

`self` with `metadata := Some(metadata)`, every other field unchanged (upstream lines
3288–3291). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_metadata_spec (self : model.CreateMessageRequestParams)
    (metadata : serde_json.value.Value) :
    with_metadata self metadata ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with metadata := some metadata } ⦄ := by
  simp only [with_metadata, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_tools`** (O32)

`self` with `tools := Some(tools)`, the vector unchanged (an empty one gives `Some([])`, OR7),
every other field unchanged (upstream lines 3294–3297). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem with_tools_spec (self : model.CreateMessageRequestParams)
    (tools : alloc.vec.Vec model.tool.Tool) :
    with_tools self tools ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with tools := some tools } ⦄ := by
  simp only [with_tools, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_tool_choice`** (O33)

`self` with `tool_choice := Some(tool_choice)`, every other field unchanged (upstream lines
3300–3303). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_tool_choice_spec (self : model.CreateMessageRequestParams)
    (tool_choice : model.ToolChoice) :
    with_tool_choice self tool_choice ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with tool_choice := some tool_choice } ⦄ := by
  simp only [with_tool_choice, WP.spec_ok]

/-! ### `validate` (O34) and its helpers (O34a–O34f; private upstream or patch-only, hunks V1,
V2), in the source order of the patched copy (lines 3360, 3376, 3413, 3422, 3429, 3443, 3452) -/

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::validate`** (O34, patch 18)

`validateResult self.messages` (upstream lines 3312–3348; patched lines 3360–3367 with the helpers
of hunks V1, V2), the checks in the Rust order:
1. message by message, in order (lines 3313–3342): each item's role, in order (a `ToolUse` in a
   non-`Assistant` message: `Err("ToolUse content is only allowed in assistant messages")`, line
   3318; a `ToolResult` in a non-`User` message: `Err("ToolResult content is only allowed in user
   messages")`, line 3321), then, if the message holds a `ToolResult` and an item that is not one,
   `Err("SamplingMessage with tool result content MUST NOT contain other content types")` (lines
   3327–3341); the first error wins, so a later item's role error beats the mixing error and every
   such error beats the balance errors (OR3);
2. then the balance pass (line 3345, `balanceResult`): assistant tool-use ids become pending in
   order; a user `ToolResult` whose id is not pending gives `Err("ToolResult with toolUseId '<id>'
   has no matching ToolUse")`, the id verbatim (a result before its use, or a second result for an
   answered id, OR2), one whose id is pending removes every pending copy (OR1, bug H51); remaining
   ids give `Err("ToolUse with id(s) <ids> not balanced with ToolResult")`, `<ids>` the `Debug` form
   of the remaining ids in pending order (OR4, bug H52); a tool result may answer any earlier tool
   use (OR6);
3. otherwise `Ok(())` (line 3347).
Only `messages` is read (OR5). Premise (V): `ValidateFits self.messages` (when no message has a role
or mixing error: the pending ids fit, Lean only, and the balance error text fits in `isize::MAX`
bytes). Placement: top-level, `Specs`. -/
@[step]
theorem validate_spec (self : model.CreateMessageRequestParams)
    (h_fits : ValidateFits self.messages.val) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = validateResult self.messages.val ⦄ := by
  cases hme : messagesError self.messages.val with
  | none =>
    rw [Proofs.Model.Sampling.validate_eq_balance self hme,
      Proofs.Model.Sampling.balance_eq_ok self (h_fits hme)]
    simp only [validateResult, hme, WP.spec_ok]
  | some e =>
    rw [Proofs.Model.Sampling.validate_eq_err self e hme]
    simp only [validateResult, hme, WP.spec_ok]

/-- **O34, the `Ok` case**: `validate` returns `Ok(())` exactly when no message has a role or
mixing error and the balance pass from no pending id neither stops at an unmatched id nor leaves
an id pending. Premise (V), as `validate_spec`. Placement: top-level, `Specs`. -/
theorem validate_eq_ok_iff (self : model.CreateMessageRequestParams)
    (h_fits : ValidateFits self.messages.val) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      (result = .Ok () ↔
        messagesError self.messages.val = none ∧
          collectPending [] self.messages.val = ([], none)) ⦄ := by
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec (validate_spec self h_fits)
  rw [hr, WP.spec_ok, hrv]
  unfold validateResult balanceResult
  rcases messagesError self.messages.val with _ | e
  · rcases collectPending [] self.messages.val with ⟨_ | ⟨x, xs⟩, _ | id⟩ <;> simp
  · simp

/-- **O34 failure companion (pending ids, Lean only)**: if no message has a role or mixing error
and the pending ids do not fit (`¬ PendingFits`: some `Assistant` message's pushes, before the
pass stops, take the pending vector past `usize::MAX` entries), `validate` fails with
`maximumSizeExceeded` (the `Vec::push` of the Aeneas library; no Rust value gets there).
Placement: top-level, `Specs`. -/
theorem validate_fail_pending (self : model.CreateMessageRequestParams)
    (h_messages : messagesError self.messages.val = none)
    (h_pending : ¬ PendingFits [] self.messages.val) :
    validate self = fail .maximumSizeExceeded := by
  rw [Proofs.Model.Sampling.validate_eq_balance self h_messages,
    Proofs.Model.Sampling.balance_fail_pending self h_pending]

/-- **O34 failure companion (unmatched id over `usize::MAX` bytes, Lean only)**: if no message has
a role or mixing error, the pending ids fit, and the balance pass stops at an unmatched id of more
than `usize::MAX` UTF-8 bytes, `validate` fails with `maximumSizeExceeded` (the `String` deref of
`&tr.tool_use_id`; no Rust `String` gets there). Placement: top-level, `Specs`. -/
theorem validate_fail_unmatched_id (self : model.CreateMessageRequestParams) (id : String)
    (h_messages : messagesError self.messages.val = none)
    (h_pending : PendingFits [] self.messages.val)
    (h_unmatched : (collectPending [] self.messages.val).2 = some id)
    (h_id : ¬ UsizeFits id) :
    validate self = fail .maximumSizeExceeded := by
  rw [Proofs.Model.Sampling.validate_eq_balance self h_messages,
    Proofs.Model.Sampling.balance_eq self h_pending]
  revert h_unmatched
  rcases collectPending [] self.messages.val with ⟨p, _ | id'⟩
  · intro h; cases h
  · intro h
    cases h
    dsimp only
    rw [Proofs.Model.Sampling.unmatchedOutcome_eq_fail_of_not_usizeFits h_id, bind_fail]

/-- **O34 failure companion (unmatched text over `isize::MAX` bytes)**: as
`validate_fail_unmatched_id`, but with an id of at most `usize::MAX` bytes whose unmatched text has
more than `isize::MAX` bytes: `validate` fails with `panic` (the models' `ExtModel.growString`,
which panics when the text would exceed `isize::MAX` bytes; Rust's amortized growth may panic
earlier, which is not modelled; such an id has at least `2^61` bytes, outside the size convention of
the models). Placement: top-level, `Specs`. -/
theorem validate_fail_unmatched_message (self : model.CreateMessageRequestParams) (id : String)
    (h_messages : messagesError self.messages.val = none)
    (h_pending : PendingFits [] self.messages.val)
    (h_unmatched : (collectPending [] self.messages.val).2 = some id)
    (h_id : UsizeFits id) (h_message : ¬ MessageFits (unmatchedMessage id)) :
    validate self = fail .panic := by
  rw [Proofs.Model.Sampling.validate_eq_balance self h_messages,
    Proofs.Model.Sampling.balance_eq self h_pending]
  revert h_unmatched
  rcases collectPending [] self.messages.val with ⟨p, _ | id'⟩
  · intro h; cases h
  · intro h
    cases h
    dsimp only
    rw [Proofs.Model.Sampling.unmatchedOutcome_eq_panic h_id h_message, bind_fail]

/-- **O34 failure companion (balance text over `isize::MAX` bytes)**: if no message has a role or
mixing error, the pending ids fit, and the balance pass ends without an unmatched id with the ids
`ids` pending, whose balance text has more than `isize::MAX` bytes (so `ids ≠ []`: the text of no id
is short), `validate` fails with `panic` (the models' `ExtModel.growString`, which panics when the
text would exceed `isize::MAX` bytes, reachable only with ids totalling at least about
`isize::MAX / 6` bytes (≈ `2^60.4`) or about `isize::MAX / 4` ids, far beyond the `2^57`-byte
address space of `x86_64-unknown-linux-gnu`, since `Debug` escapes a byte into up to 6; Rust's
amortized growth may panic earlier, which is not modelled). Placement: top-level, `Specs`. -/
theorem validate_fail_unbalanced_message (self : model.CreateMessageRequestParams)
    (ids : List String)
    (h_messages : messagesError self.messages.val = none)
    (h_pending : PendingFits [] self.messages.val)
    (h_unbalanced : collectPending [] self.messages.val = (ids, none))
    (h_message : ¬ MessageFits (unbalancedMessage ids)) :
    validate self = fail .panic := by
  rw [Proofs.Model.Sampling.validate_eq_balance self h_messages,
    Proofs.Model.Sampling.balance_eq self h_pending, h_unbalanced]
  have h_ids : ids ≠ [] := by
    rintro rfl
    exact h_message Proofs.Model.Sampling.messageFits_unbalancedMessage_nil
  unfold MessageFits at h_message
  simp only [h_ids, ↓reduceIte, ExtModel.growString, h_message, bind_fail]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::validate_message`** (O34c,
private, patch-only)

`Err(e)` for the error `e` of the message (`messageError`: the first item, in order, that breaks
the role rule (a `ToolUse` outside an `Assistant` message, a `ToolResult` outside a `User`
message) gives its text; else, if the message holds a `ToolResult` and an item that is not one,
the mixing text), `Ok(())` if it has none (upstream lines 3314–3341, the body of the loop of
`validate`; patched lines 3376–3407, hunk V1: the same checks in the same order, `!(a == b)` for
`a != b`, `any` on `msg.content.iter()` instead of the collected vector). No premise. Placement:
patch-only, reached from O34 only; `Internal`. -/
@[step]
theorem validate_message_spec (msg : model.SamplingMessage) :
    validate_message msg ⦃ (result : core.result.Result Unit String) =>
      result =
        match messageError msg with
        | some e => .Err e
        | none => .Ok () ⦄ := by
  rw [Proofs.Model.Sampling.validate_message_eq, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::validate_tool_use_result_balance`**
(O34a, private)

`balanceResult self.messages`: the balance pass from no pending id; an unmatched tool result gives
`Err("ToolResult with toolUseId '<id>' has no matching ToolUse")` with the id verbatim; otherwise
remaining ids give `Err("ToolUse with id(s) <ids> not balanced with ToolResult")` with the ids in
pending order in `Debug` form (`ExtModel.stringsDebug`; OR4, bug H52), and none gives `Ok(())`
(upstream lines 3350–3380; patched lines 3413–3420, hunk V2). Premise (B): `BalanceFits` (the
pending ids fit, Lean only; the error text fits in `isize::MAX` bytes). Placement: private, reached
from O34 only; `Internal`. -/
@[step]
theorem validate_tool_use_result_balance_spec (self : model.CreateMessageRequestParams)
    (h_fits : BalanceFits self.messages.val) :
    validate_tool_use_result_balance self ⦃ (result : core.result.Result Unit String) =>
      result = balanceResult self.messages.val ⦄ := by
  rw [Proofs.Model.Sampling.balance_eq_ok self h_fits, WP.spec_ok]

/-- **O34a failure companion (pending ids, Lean only)**: if the pending ids do not fit
(`¬ PendingFits` from no pending id), `validate_tool_use_result_balance` fails with
`maximumSizeExceeded` (the `Vec::push` of the Aeneas library; no Rust value gets there).
Complement of (B), first case. Placement: `Internal`. -/
theorem validate_tool_use_result_balance_fail_pending (self : model.CreateMessageRequestParams)
    (h_pending : ¬ PendingFits [] self.messages.val) :
    validate_tool_use_result_balance self = fail .maximumSizeExceeded := by
  exact Proofs.Model.Sampling.balance_fail_pending self h_pending

/-- **O34a failure companion (unmatched id over `usize::MAX` bytes, Lean only)**: if the pending
ids fit and the pass stops at an unmatched id of more than `usize::MAX` UTF-8 bytes,
`validate_tool_use_result_balance` fails with `maximumSizeExceeded` (the `String` deref of
`&tr.tool_use_id`). Complement of (B), second case. Placement: `Internal`. -/
theorem validate_tool_use_result_balance_fail_unmatched_id
    (self : model.CreateMessageRequestParams) (id : String)
    (h_pending : PendingFits [] self.messages.val)
    (h_unmatched : (collectPending [] self.messages.val).2 = some id)
    (h_id : ¬ UsizeFits id) :
    validate_tool_use_result_balance self = fail .maximumSizeExceeded := by
  rw [Proofs.Model.Sampling.balance_eq self h_pending]
  revert h_unmatched
  rcases collectPending [] self.messages.val with ⟨p, _ | id'⟩
  · intro h; cases h
  · intro h
    cases h
    dsimp only
    rw [Proofs.Model.Sampling.unmatchedOutcome_eq_fail_of_not_usizeFits h_id, bind_fail]

/-- **O34a failure companion (unmatched text over `isize::MAX` bytes)**: if the pending ids fit and
the pass stops at an unmatched id of at most `usize::MAX` bytes whose unmatched text has more than
`isize::MAX` bytes, `validate_tool_use_result_balance` fails with `panic` (the models'
`ExtModel.growString`, which panics when the text would exceed `isize::MAX` bytes; Rust's amortized
growth may panic earlier, which is not modelled; such an id has at least `2^61` bytes, outside the
size convention of the models). Complement of (B), third case. Placement: `Internal`. -/
theorem validate_tool_use_result_balance_fail_unmatched_message
    (self : model.CreateMessageRequestParams) (id : String)
    (h_pending : PendingFits [] self.messages.val)
    (h_unmatched : (collectPending [] self.messages.val).2 = some id)
    (h_id : UsizeFits id) (h_message : ¬ MessageFits (unmatchedMessage id)) :
    validate_tool_use_result_balance self = fail .panic := by
  rw [Proofs.Model.Sampling.balance_eq self h_pending]
  revert h_unmatched
  rcases collectPending [] self.messages.val with ⟨p, _ | id'⟩
  · intro h; cases h
  · intro h
    cases h
    dsimp only
    rw [Proofs.Model.Sampling.unmatchedOutcome_eq_panic h_id h_message, bind_fail]

/-- **O34a failure companion (balance text over `isize::MAX` bytes)**: if the pending ids fit and
the pass ends without an unmatched id with the ids `ids` pending, whose balance text has more than
`isize::MAX` bytes (so `ids ≠ []`), `validate_tool_use_result_balance` fails with `panic` (the
models' `ExtModel.growString`, which panics when the text would exceed `isize::MAX` bytes, reachable
only with ids totalling at least about `isize::MAX / 6` bytes (≈ `2^60.4`) or about `isize::MAX / 4`
ids, far beyond the `2^57`-byte address space of `x86_64-unknown-linux-gnu`, since `Debug` escapes a
byte into up to 6; Rust's amortized growth may panic earlier, which is not modelled). Complement of
(B), fourth case. Placement: `Internal`. -/
theorem validate_tool_use_result_balance_fail_unbalanced_message
    (self : model.CreateMessageRequestParams) (ids : List String)
    (h_pending : PendingFits [] self.messages.val)
    (h_unbalanced : collectPending [] self.messages.val = (ids, none))
    (h_message : ¬ MessageFits (unbalancedMessage ids)) :
    validate_tool_use_result_balance self = fail .panic := by
  have h_ids : ids ≠ [] := by
    rintro rfl
    exact h_message Proofs.Model.Sampling.messageFits_unbalancedMessage_nil
  rw [Proofs.Model.Sampling.balance_eq self h_pending, h_unbalanced]
  unfold MessageFits at h_message
  simp only [h_ids, ↓reduceIte, ExtModel.growString, h_message, bind_fail]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::validate_messages`** (O34b,
private, patch-only)

`Err(e)` for the error of the first message, in order, that has one (`messagesError`), `Ok(())`
if none has (upstream line 3313, the loop of `validate` over the messages, with its early
`return`; patched lines 3422–3427, hunk V1). No premise. Placement: patch-only, reached from O34
only; `Internal`. -/
@[step]
theorem validate_messages_spec (messages : Slice model.SamplingMessage) :
    validate_messages messages ⦃ (result : core.result.Result Unit String) =>
      result =
        match messagesError messages.val with
        | some e => .Err e
        | none => .Ok () ⦄ := by
  rw [Proofs.Model.Sampling.validate_messages_eq, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::collect_pending`** (O34d,
private, patch-only)

The balance pass over `messages` from the pending ids given (`collectPending`): an `Assistant`
message appends its tool-use ids, a `User` message takes its tool results; the first unmatched id
stops the pass with `Err` of the unmatched text (`unmatchedMessage`) and the pending ids at that
point; otherwise `Ok(())` and the pending ids at the end (upstream lines 3352–3372, the loop over
the messages; patched lines 3429–3441, hunk V2). Premise (C): the pending ids fit
(`PendingFits`, Lean only) and an unmatched text fits (`MessageFits`). Placement: patch-only,
reached from O34 only; `Internal`. -/
@[step]
theorem collect_pending_spec (messages : Slice model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String)
    (h_pending : PendingFits pending_tool_use_ids.val messages.val)
    (h_fits : ∀ id, (collectPending pending_tool_use_ids.val messages.val).2 = some id →
      MessageFits (unmatchedMessage id)) :
    collect_pending messages pending_tool_use_ids ⦃
      (result : core.result.Result Unit String × alloc.vec.Vec String) =>
      match collectPending pending_tool_use_ids.val messages.val with
      | (pending, none) => result.1 = .Ok () ∧ result.2.val = pending
      | (pending, some id) => result.1 = .Err (unmatchedMessage id) ∧ result.2.val = pending ⦄ := by
  obtain ⟨v, hvv, hl⟩ := Proofs.Model.Sampling.collect_pending_eq messages pending_tool_use_ids
    h_pending
  rw [hl]
  revert hvv h_fits
  rcases collectPending pending_tool_use_ids.val messages.val with ⟨p, _ | id⟩
  · intro _ hvv
    exact (WP.spec_ok _).2 ⟨rfl, hvv⟩
  · intro hf hvv
    dsimp only
    rw [Proofs.Model.Sampling.unmatchedOutcome_eq_ok (hf id rfl), bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, hvv⟩

/-- **O34d failure companion (pending ids, Lean only)**: if the pending ids do not fit
(`¬ PendingFits`: some `Assistant` message's pushes, before the pass stops, take the pending vector
past `usize::MAX` entries), `collect_pending` fails with `maximumSizeExceeded` (the `Vec::push` of
the Aeneas library; no Rust value gets there). Complement of (C), first case. Placement:
`Internal`. -/
theorem collect_pending_fail_pending (messages : Slice model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String)
    (h_pending : ¬ PendingFits pending_tool_use_ids.val messages.val) :
    collect_pending messages pending_tool_use_ids = fail .maximumSizeExceeded := by
  exact Proofs.Model.Sampling.collect_pending_fail messages pending_tool_use_ids h_pending

/-- **O34d failure companion (unmatched id over `usize::MAX` bytes, Lean only)**: if the pending
ids fit and the pass stops at an unmatched id of more than `usize::MAX` UTF-8 bytes,
`collect_pending` fails with `maximumSizeExceeded` (the `String` deref of `&tr.tool_use_id`).
Complement of (C), second case. Placement: `Internal`. -/
theorem collect_pending_fail_unmatched_id (messages : Slice model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String) (id : String)
    (h_pending : PendingFits pending_tool_use_ids.val messages.val)
    (h_unmatched : (collectPending pending_tool_use_ids.val messages.val).2 = some id)
    (h_id : ¬ UsizeFits id) :
    collect_pending messages pending_tool_use_ids = fail .maximumSizeExceeded := by
  obtain ⟨v, _, hl⟩ := Proofs.Model.Sampling.collect_pending_eq messages pending_tool_use_ids
    h_pending
  rw [hl, h_unmatched]
  dsimp only
  rw [Proofs.Model.Sampling.unmatchedOutcome_eq_fail_of_not_usizeFits h_id, bind_fail]

/-- **O34d failure companion (unmatched text over `isize::MAX` bytes)**: if the pending ids fit and
the pass stops at an unmatched id of at most `usize::MAX` bytes whose unmatched text has more than
`isize::MAX` bytes, `collect_pending` fails with `panic` (the models' `ExtModel.growString`, which
panics when the text would exceed `isize::MAX` bytes; Rust's amortized growth may panic earlier,
which is not modelled; such an id has at least `2^61` bytes, outside the size convention of the
models). Complement of (C), third case. Placement: `Internal`. -/
theorem collect_pending_fail_unmatched_message (messages : Slice model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String) (id : String)
    (h_pending : PendingFits pending_tool_use_ids.val messages.val)
    (h_unmatched : (collectPending pending_tool_use_ids.val messages.val).2 = some id)
    (h_id : UsizeFits id) (h_message : ¬ MessageFits (unmatchedMessage id)) :
    collect_pending messages pending_tool_use_ids = fail .panic := by
  obtain ⟨v, _, hl⟩ := Proofs.Model.Sampling.collect_pending_eq messages pending_tool_use_ids
    h_pending
  rw [hl, h_unmatched]
  dsimp only
  rw [Proofs.Model.Sampling.unmatchedOutcome_eq_panic h_id h_message, bind_fail]

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::push_tool_use_ids`** (O34e,
private, patch-only)

The pending ids with the `id` of each `ToolUse` item of `msg` appended, in order, duplicates
kept (`toolUseIds`; upstream lines 3354–3358, `pending_tool_use_ids.push(tu.id.clone())`; patched
lines 3443–3449, hunk V2). Premise (E): the result has at most `usize::MAX` entries (Lean only,
the bound of `Vec::push`). Placement: patch-only, reached from O34 only; `Internal`. -/
@[step]
theorem push_tool_use_ids_spec (msg : model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String)
    (h_fits : pending_tool_use_ids.val.length + (toolUseIds (contentItems msg.content)).length ≤
      Usize.max) :
    push_tool_use_ids msg pending_tool_use_ids ⦃ (result : alloc.vec.Vec String) =>
      result.val = pending_tool_use_ids.val ++ toolUseIds (contentItems msg.content) ⦄ := by
  obtain ⟨v, hv, hvv⟩ := Proofs.Model.Sampling.push_tool_use_ids_eq msg pending_tool_use_ids h_fits
  rw [hv]
  exact (WP.spec_ok _).2 hvv

/-- **O34e failure companion (Lean only)**: if the pending ids and the message's tool-use ids
together exceed `usize::MAX` entries, `push_tool_use_ids` fails with `maximumSizeExceeded` (the
`Vec::push` of the Aeneas library; no Rust vector of `String`s gets there). Premise (Ē).
Placement: `Internal`. -/
theorem push_tool_use_ids_fail (msg : model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String)
    (h_fits : Usize.max <
      pending_tool_use_ids.val.length + (toolUseIds (contentItems msg.content)).length) :
    push_tool_use_ids msg pending_tool_use_ids = fail .maximumSizeExceeded := by
  exact Proofs.Model.Sampling.push_tool_use_ids_eq_fail msg pending_tool_use_ids h_fits

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::take_tool_result_ids`** (O34f,
private, patch-only)

The tool results of `msg`, in order, against the pending ids (`takeToolResults`): each `ToolResult`
whose id is pending removes every pending copy of it (`Vec::retain`, OR1, bug H51); the first one
whose id is not pending stops with `Err` of the unmatched text, the id inserted verbatim
(`unmatchedMessage`, OR4, bug H52), and the pending ids at that point; otherwise `Ok(())` and the
pending ids at the end (upstream lines 3360–3370; patched lines 3452–3465, hunk V2: `!(id == &…)` in
the closure, the text through `prim::unmatched_tool_result_message`). Premise (T): an unmatched text
fits (`MessageFits`; it implies that the id has at most `usize::MAX` bytes). Placement: patch-only,
reached from O34 only; `Internal`. -/
@[step]
theorem take_tool_result_ids_spec (msg : model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String)
    (h_fits : ∀ id, (takeToolResults pending_tool_use_ids.val (contentItems msg.content)).2 =
      some id → MessageFits (unmatchedMessage id)) :
    take_tool_result_ids msg pending_tool_use_ids ⦃
      (result : core.result.Result Unit String × alloc.vec.Vec String) =>
      match takeToolResults pending_tool_use_ids.val (contentItems msg.content) with
      | (pending, none) => result.1 = .Ok () ∧ result.2.val = pending
      | (pending, some id) => result.1 = .Err (unmatchedMessage id) ∧ result.2.val = pending ⦄ := by
  obtain ⟨v, hvv, hl⟩ := Proofs.Model.Sampling.take_tool_result_ids_eq msg pending_tool_use_ids
  rw [hl]
  revert hvv h_fits
  rcases takeToolResults pending_tool_use_ids.val (contentItems msg.content) with ⟨p, _ | id⟩
  · intro _ hvv
    exact (WP.spec_ok _).2 ⟨rfl, hvv⟩
  · intro hf hvv
    dsimp only
    rw [Proofs.Model.Sampling.unmatchedOutcome_eq_ok (hf id rfl), bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, hvv⟩

/-- **O34f failure companion (unmatched id over `usize::MAX` bytes, Lean only)**: if the tool
results of `msg` stop at an unmatched id of more than `usize::MAX` UTF-8 bytes,
`take_tool_result_ids` fails with `maximumSizeExceeded` (the `String` deref of `&tr.tool_use_id`;
no Rust `String` gets there). Complement of (T), first case. Placement: `Internal`. -/
theorem take_tool_result_ids_fail_unmatched_id (msg : model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String) (id : String)
    (h_unmatched : (takeToolResults pending_tool_use_ids.val (contentItems msg.content)).2 =
      some id)
    (h_id : ¬ UsizeFits id) :
    take_tool_result_ids msg pending_tool_use_ids = fail .maximumSizeExceeded := by
  obtain ⟨v, _, hl⟩ := Proofs.Model.Sampling.take_tool_result_ids_eq msg pending_tool_use_ids
  rw [hl, h_unmatched]
  dsimp only
  rw [Proofs.Model.Sampling.unmatchedOutcome_eq_fail_of_not_usizeFits h_id, bind_fail]

/-- **O34f failure companion (unmatched text over `isize::MAX` bytes)**: if the tool results of
`msg` stop at an unmatched id of at most `usize::MAX` bytes whose unmatched text has more than
`isize::MAX` bytes, `take_tool_result_ids` fails with `panic` (the models' `ExtModel.growString`,
which panics when the text would exceed `isize::MAX` bytes; Rust's amortized growth may panic
earlier, which is not modelled; such an id has at least `2^61` bytes, outside the size convention of
the models). Complement of (T), second case. Placement: `Internal`. -/
theorem take_tool_result_ids_fail_unmatched_message (msg : model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String) (id : String)
    (h_unmatched : (takeToolResults pending_tool_use_ids.val (contentItems msg.content)).2 =
      some id)
    (h_id : UsizeFits id) (h_message : ¬ MessageFits (unmatchedMessage id)) :
    take_tool_result_ids msg pending_tool_use_ids = fail .panic := by
  obtain ⟨v, _, hl⟩ := Proofs.Model.Sampling.take_tool_result_ids_eq msg pending_tool_use_ids
  rw [hl, h_unmatched]
  dsimp only
  rw [Proofs.Model.Sampling.unmatchedOutcome_eq_panic h_id h_message, bind_fail]

end rmcp.model.CreateMessageRequestParams

/-! ## `ModelPreferences` and `ModelHint` (upstream lines 3423–3489) -/

namespace rmcp.model.ModelPreferences

/-- **Spec theorem for `rmcp::model::ModelPreferences::new`** (O35, intermediate)

Exactly the struct of upstream lines 3425–3432: `hints`, `cost_priority`, `speed_priority`,
`intelligence_priority` all `None`. No premise. Placement: intermediate (called by O40),
`Internal`. -/
@[step]
theorem new_spec :
    new ⦃ (result : model.ModelPreferences) =>
      result =
        { hints := none, cost_priority := none, speed_priority := none,
          intelligence_priority := none } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ModelPreferences::with_hints`** (O36)

`self` with `hints := Some(hints)`, every other field unchanged (upstream lines 3435–3438). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_hints_spec (self : model.ModelPreferences) (hints : alloc.vec.Vec model.ModelHint) :
    with_hints self hints ⦃ (result : model.ModelPreferences) =>
      result = { self with hints := some hints } ⦄ := by
  simp only [with_hints, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ModelPreferences::with_cost_priority`** (O37)

`self` with `cost_priority := Some(cost_priority)`, the `f32` stored unchanged and unchecked (the
documented range 0.0 to 1.0, lines 3400, 3440, is not checked; OR7), every other field unchanged
(upstream lines 3441–3444). `F32` abstract (OD5): field selection only. No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem with_cost_priority_spec (self : model.ModelPreferences) (cost_priority : F32) :
    with_cost_priority self cost_priority ⦃ (result : model.ModelPreferences) =>
      result = { self with cost_priority := some cost_priority } ⦄ := by
  simp only [with_cost_priority, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ModelPreferences::with_speed_priority`** (O38)

`self` with `speed_priority := Some(speed_priority)`, unchanged and unchecked (lines 3407, 3446;
OR7), every other field unchanged (upstream lines 3447–3450). `F32` abstract (OD5). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_speed_priority_spec (self : model.ModelPreferences) (speed_priority : F32) :
    with_speed_priority self speed_priority ⦃ (result : model.ModelPreferences) =>
      result = { self with speed_priority := some speed_priority } ⦄ := by
  simp only [with_speed_priority, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ModelPreferences::with_intelligence_priority`** (O39)

`self` with `intelligence_priority := Some(intelligence_priority)`, unchanged and unchecked
(lines 3414, 3452; OR7), every other field unchanged (upstream lines 3453–3456). `F32` abstract
(OD5). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_intelligence_priority_spec (self : model.ModelPreferences)
    (intelligence_priority : F32) :
    with_intelligence_priority self intelligence_priority ⦃ (result : model.ModelPreferences) =>
      result = { self with intelligence_priority := some intelligence_priority } ⦄ := by
  simp only [with_intelligence_priority, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ModelPreferences::default`** (O40)

`Self::new()` (upstream lines 3459–3463): every field `None`. No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ModelPreferences) =>
      result =
        { hints := none, cost_priority := none, speed_priority := none,
          intelligence_priority := none } ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, new, WP.spec_ok]

end rmcp.model.ModelPreferences

namespace rmcp.model.ModelHint

/-- **Spec theorem for `rmcp::model::ModelHint::new`** (O41)

`ModelHint { name: Some(name.into()) }` (upstream lines 3484–3488; any text, also empty).
Premise: the caller's conversion returns `name_string` (caller code). Placement: top-level,
`Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (name_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst «name» ⦃ (result : model.ModelHint) =>
      result = { «name» := some name_string } ⦄ := by
  simp only [new, h_name_into, bind_ok, WP.spec_ok]

/-- **O41 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`.
Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst «name» = fail e := by
  simp only [new, h_name_into, bind_fail]

end rmcp.model.ModelHint

/-! ## `CreateMessageResult` (upstream lines 4499–4533) -/

namespace rmcp.model.CreateMessageResult

/-- **Spec theorem for `rmcp::model::CreateMessageResult::new`** (O42, patch 18)

`CreateMessageResult { message, model: model_id, stop_reason: None }` (upstream lines 4501–4507;
patched lines 4621–4627, hunk R2 renames the parameter `model` to `model_id`, and hunk R1 names
the field `model` `model_id` in Lean only): the message is not checked (any role, OR8). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (message : model.SamplingMessage) (model_id : String) :
    new message model_id ⦃ (result : model.CreateMessageResult) =>
      result = { model_id, stop_reason := none, message } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CreateMessageResult::with_stop_reason`** (O43, patch 18)

`self` with `stop_reason := Some(stop_reason.into())`, every other field unchanged (upstream lines
4515–4518; any text, not only the `STOP_REASON_*` constants of lines 4509–4512, OR7). Premise: the
caller's conversion returns `stop_reason_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_stop_reason_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : model.CreateMessageResult)
    (stop_reason : T0) (stop_reason_string : String)
    (h_stop_reason_into : coreconvertIntoT0StringInst.into stop_reason = ok stop_reason_string) :
    with_stop_reason coreconvertIntoT0StringInst self stop_reason ⦃
      (result : model.CreateMessageResult) =>
      result = { self with stop_reason := some stop_reason_string } ⦄ := by
  simp only [with_stop_reason, h_stop_reason_into, bind_ok, WP.spec_ok]

/-- **O43 failure companion**: if the caller's conversion fails with `e`, `with_stop_reason` fails
with `e` (line 4516). Placement: top-level, `Specs`. -/
theorem with_stop_reason_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : model.CreateMessageResult)
    (stop_reason : T0) (e : Error)
    (h_stop_reason_into : coreconvertIntoT0StringInst.into stop_reason = fail e) :
    with_stop_reason coreconvertIntoT0StringInst self stop_reason = fail e := by
  simp only [with_stop_reason, h_stop_reason_into, bind_fail]

/-- **Spec theorem for `rmcp::model::CreateMessageResult::with_model`** (O44, patch 18)

`self` with the model identifier (Rust field `model`, Lean `model_id`, hunk R1) set to
`model_id.into()`, every other field unchanged (upstream lines 4521–4524; patched lines
4641–4644, hunk R2 renames the parameter). Premise: the caller's conversion returns
`model_id_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_model_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : model.CreateMessageResult)
    (model_id : T0) (model_id_string : String)
    (h_model_id_into : coreconvertIntoT0StringInst.into model_id = ok model_id_string) :
    with_model coreconvertIntoT0StringInst self model_id ⦃
      (result : model.CreateMessageResult) =>
      result = { self with model_id := model_id_string } ⦄ := by
  simp only [with_model, h_model_id_into, bind_ok, WP.spec_ok]

/-- **O44 failure companion**: if the caller's conversion fails with `e`, `with_model` fails with
`e` (line 4522). Placement: top-level, `Specs`. -/
theorem with_model_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : model.CreateMessageResult)
    (model_id : T0) (e : Error)
    (h_model_id_into : coreconvertIntoT0StringInst.into model_id = fail e) :
    with_model coreconvertIntoT0StringInst self model_id = fail e := by
  simp only [with_model, h_model_id_into, bind_fail]

/-- **Spec theorem for `rmcp::model::CreateMessageResult::validate`** (O45, patch 18)

`Ok(())` when the message's role is `Assistant`, `Err("CreateMessageResult role must be
'assistant'")` when it is `User` (upstream lines 4527–4532; patched lines 4650–4655, hunk R3:
`!(a == b)` for `a != b`); the content, the model identifier and the stop reason are not read
(OR8). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem validate_spec (self : model.CreateMessageResult) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result =
        match self.message.role with
        | .Assistant => .Ok ()
        | .User => .Err "CreateMessageResult role must be 'assistant'" ⦄ := by
  rcases self with ⟨model_id, stop_reason, ⟨role, content, mt⟩⟩
  cases role <;>
    simp only [validate, Proofs.Model.Sampling.role_eq_self,
      Proofs.Model.Sampling.role_eq_user_assistant, Proofs.External.Resource.into_toStr, bind_ok,
      Bool.false_eq_true, ↓reduceIte, WP.spec_ok]

end rmcp.model.CreateMessageResult

/-! ## Vectors and compositions -/

namespace rmcp.model.CreateMessageRequestParams

/-- `validate` returns `validateResult` (from `validate_spec`), as an equation. -/
private theorem validate_eq_validateResult (self : model.CreateMessageRequestParams)
    (h : ValidateFits self.messages.val) :
    validate self = ok (validateResult self.messages.val) := by
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec (validate_spec self h)
  rw [hr, hrv]

/-- **O34 without tool items**: if no item of any message is a `ToolUse` or a `ToolResult`
(only text, image and audio, or no item), `validate` returns `Ok(())`: no role or mixing rule
applies and nothing becomes pending. No premise (nothing is pushed, no error text is built).
Placement: top-level, `Specs`. -/
theorem validate_eq_ok_of_no_tool_items (self : model.CreateMessageRequestParams)
    (h_items : ∀ msg ∈ self.messages.val, ∀ item ∈ contentItems msg.content,
      isToolUse item = false ∧ isToolResult item = false) :
    validate self ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ := by
  obtain ⟨h1, h2, h3⟩ := Proofs.Model.Sampling.no_tool_items self.messages.val h_items
  have hfits : ValidateFits self.messages.val := fun _ => ⟨h3, by simp [balanceResult, h2]⟩
  rw [validate_eq_validateResult self hfits, WP.spec_ok]
  simp [validateResult, h1, balanceResult, h2]

/-- **O34 vector (OR1, bug H51)**: messages `[assistant use a, assistant use a, user result a]`
(each a `Single` item; every other field of the items and messages arbitrary): `Ok(())`, the one
result removes both pending copies of `a` (upstream line 3368). Rust test `o18_validate_balance`.
Placement: top-level, `Specs`. -/
theorem validate_duplicate_tool_use_ids (self : model.CreateMessageRequestParams)
    (tu₁ tu₂ : model.content.ToolUseContent) (tr : model.content.ToolResultContent)
    (meta₁ meta₂ meta₃ : Option model.meta.MetaObject)
    (h_tu₁ : tu₁.id = "a") (h_tu₂ : tu₂.id = "a") (h_tr : tr.tool_use_id = "a")
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolUse tu₁), «meta» := meta₁ },
       { role := .Assistant, content := .Single (.ToolUse tu₂), «meta» := meta₂ },
       { role := .User, content := .Single (.ToolResult tr), «meta» := meta₃ }]) :
    validate self ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ := by
  have h3 := Proofs.Model.Sampling.three_le_usize_max
  have hfits : ValidateFits self.messages.val := by
    intro _
    rw [h_messages]
    simp [BalanceFits, PendingFits, contentItems, balanceResult, collectPending, toolUseIds,
      takeToolResults, h_tu₁, h_tu₂, h_tr]
    omega
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, isToolResult,
    balanceResult, collectPending, toolUseIds, takeToolResults, List.findSome?_cons, h_tu₁, h_tu₂,
    h_tr]

/-- **O34 vector (OR1, bug H51, one message)**: messages `[assistant [use a, use a], user result
a]`: `Ok(())`. Rust test `o18_validate_balance`. Placement: top-level, `Specs`. -/
theorem validate_duplicate_tool_use_ids_multiple (self : model.CreateMessageRequestParams)
    (tu₁ tu₂ : model.content.ToolUseContent) (tr : model.content.ToolResultContent)
    (items : alloc.vec.Vec model.SamplingMessageContentBlock)
    (meta₁ meta₂ : Option model.meta.MetaObject)
    (h_tu₁ : tu₁.id = "a") (h_tu₂ : tu₂.id = "a") (h_tr : tr.tool_use_id = "a")
    (h_items : items.val = [.ToolUse tu₁, .ToolUse tu₂])
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Multiple items, «meta» := meta₁ },
       { role := .User, content := .Single (.ToolResult tr), «meta» := meta₂ }]) :
    validate self ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ := by
  have h3 := Proofs.Model.Sampling.three_le_usize_max
  have hfits : ValidateFits self.messages.val := by
    intro _
    rw [h_messages]
    simp [BalanceFits, PendingFits, contentItems, balanceResult, collectPending, toolUseIds,
      takeToolResults, h_tu₁, h_tu₂, h_tr, h_items]
    omega
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, isToolResult,
    balanceResult, collectPending, toolUseIds, takeToolResults, List.findSome?_cons, h_tu₁, h_tu₂,
    h_tr, h_items]

/-- **O34 vector (OR2, result before use)**: messages `[user result a, assistant use a]`:
`Err("ToolResult with toolUseId 'a' has no matching ToolUse")` (line 3362: `a` is not yet
pending; the pass stops at the first message, so the later tool use, whatever its id, is never
read). Rust test `o18_validate_balance`. Placement: top-level, `Specs`. -/
theorem validate_tool_result_before_tool_use (self : model.CreateMessageRequestParams)
    (tu : model.content.ToolUseContent) (tr : model.content.ToolResultContent)
    (meta₁ meta₂ : Option model.meta.MetaObject)
    (h_tr : tr.tool_use_id = "a")
    (h_messages : self.messages.val =
      [{ role := .User, content := .Single (.ToolResult tr), «meta» := meta₁ },
       { role := .Assistant, content := .Single (.ToolUse tu), «meta» := meta₂ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolResult with toolUseId 'a' has no matching ToolUse" ⦄ := by
  have h3 := Proofs.Model.Sampling.three_le_usize_max
  have hm := Proofs.Model.Sampling.thousand_le_maxStringBytes
  have hfits : ValidateFits self.messages.val := by
    intro _
    rw [h_messages]
    simp [BalanceFits, PendingFits, MessageFits, contentItems, balanceResult, collectPending,
      takeToolResults, unmatchedMessage, h_tr]
    exact le_trans (by decide +kernel) hm
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, isToolResult,
    balanceResult, collectPending, takeToolResults, unmatchedMessage, List.findSome?_cons, h_tr]

/-- **O34 vector (OR2, repeated result)**: messages `[assistant use a, user result a, user result
a]`: `Err("ToolResult with toolUseId 'a' has no matching ToolUse")` (the first result removed `a`).
Rust test `o18_validate_balance`. Placement: top-level, `Specs`. -/
theorem validate_repeated_tool_result (self : model.CreateMessageRequestParams)
    (tu : model.content.ToolUseContent) (tr₁ tr₂ : model.content.ToolResultContent)
    (meta₁ meta₂ meta₃ : Option model.meta.MetaObject)
    (h_tu : tu.id = "a") (h_tr₁ : tr₁.tool_use_id = "a") (h_tr₂ : tr₂.tool_use_id = "a")
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolUse tu), «meta» := meta₁ },
       { role := .User, content := .Single (.ToolResult tr₁), «meta» := meta₂ },
       { role := .User, content := .Single (.ToolResult tr₂), «meta» := meta₃ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolResult with toolUseId 'a' has no matching ToolUse" ⦄ := by
  have h3 := Proofs.Model.Sampling.three_le_usize_max
  have hm := Proofs.Model.Sampling.thousand_le_maxStringBytes
  have hfits : ValidateFits self.messages.val := by
    intro _
    rw [h_messages]
    simp [BalanceFits, PendingFits, MessageFits, contentItems, balanceResult, collectPending,
      toolUseIds, takeToolResults, unmatchedMessage, h_tu, h_tr₁, h_tr₂]
    exact ⟨by omega, le_trans (by decide +kernel) hm⟩
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, isToolResult,
    balanceResult, collectPending, toolUseIds, takeToolResults, unmatchedMessage,
    List.findSome?_cons, h_tu, h_tr₁, h_tr₂]

/-- **O34 vector (OR3, role error before mixing error)**: one user message `[result, text, use]`:
`Err("ToolUse content is only allowed in assistant messages")`, the third item's role error,
although the message also mixes a tool result with text (lines 3314–3325 before 3327–3341). Rust
test `o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem validate_role_error_before_mixed_content (self : model.CreateMessageRequestParams)
    (tr : model.content.ToolResultContent) (text : model.content.TextContent)
    (tu : model.content.ToolUseContent) (items : alloc.vec.Vec model.SamplingMessageContentBlock)
    (meta₁ : Option model.meta.MetaObject)
    (h_items : items.val = [.ToolResult tr, .Text text, .ToolUse tu])
    (h_messages : self.messages.val =
      [{ role := .User, content := .Multiple items, «meta» := meta₁ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolUse content is only allowed in assistant messages" ⦄ := by
  have hfits : ValidateFits self.messages.val := by
    intro h
    rw [h_messages] at h
    simp [messagesError, messageError, contentItems, roleError, toolUseRoleMessage,
      List.findSome?_cons, h_items] at h
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, toolUseRoleMessage,
    List.findSome?_cons, h_items]

/-- **O34 vector (mixing error)**: one user message `[result, text]`: `Err("SamplingMessage with
tool result content MUST NOT contain other content types")` (lines 3327–3341), whatever the ids.
Rust test `o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem validate_mixed_tool_result_content (self : model.CreateMessageRequestParams)
    (tr : model.content.ToolResultContent) (text : model.content.TextContent)
    (items : alloc.vec.Vec model.SamplingMessageContentBlock)
    (meta₁ : Option model.meta.MetaObject)
    (h_items : items.val = [.ToolResult tr, .Text text])
    (h_messages : self.messages.val =
      [{ role := .User, content := .Multiple items, «meta» := meta₁ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result =
        .Err "SamplingMessage with tool result content MUST NOT contain other content types" ⦄ := by
  have hfits : ValidateFits self.messages.val := by
    intro h
    rw [h_messages] at h
    simp [messagesError, messageError, contentItems, roleError, isToolResult, mixedContentMessage,
      List.findSome?_cons, h_items] at h
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, isToolResult,
    mixedContentMessage, List.findSome?_cons, h_items]

/-- **O34 vector (ToolResult role)**: one assistant message holding a tool result:
`Err("ToolResult content is only allowed in user messages")` (line 3321), whatever the id. Rust
test `o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem validate_tool_result_in_assistant_message (self : model.CreateMessageRequestParams)
    (tr : model.content.ToolResultContent) (meta₁ : Option model.meta.MetaObject)
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolResult tr), «meta» := meta₁ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolResult content is only allowed in user messages" ⦄ := by
  have hfits : ValidateFits self.messages.val := by
    intro h
    rw [h_messages] at h
    simp [messagesError, messageError, contentItems, roleError, toolResultRoleMessage,
      List.findSome?_cons] at h
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, toolResultRoleMessage,
    List.findSome?_cons]

/-- **O34 vector (OR3, role error before balance error)**: messages `[assistant use a, user use
b]`: `Err("ToolUse content is only allowed in assistant messages")` (the role pass, lines
3313–3342, before the balance pass, line 3345, which would report `a` pending), whatever the ids.
Rust test `o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem validate_role_error_before_balance (self : model.CreateMessageRequestParams)
    (tu₁ tu₂ : model.content.ToolUseContent) (meta₁ meta₂ : Option model.meta.MetaObject)
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolUse tu₁), «meta» := meta₁ },
       { role := .User, content := .Single (.ToolUse tu₂), «meta» := meta₂ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolUse content is only allowed in assistant messages" ⦄ := by
  have hfits : ValidateFits self.messages.val := by
    intro h
    rw [h_messages] at h
    simp [messagesError, messageError, contentItems, roleError, isToolResult, toolUseRoleMessage,
      List.findSome?_cons] at h
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, isToolResult,
    toolUseRoleMessage, List.findSome?_cons]

/-- **O34 vector (OR4, bug H52, the balance text)**: messages `[assistant use a, assistant use b"c,
assistant use a]` (the second id is the three characters `b`, `"`, `c`): `Err("ToolUse with id(s)
[\"a\", \"b\\\"c\", \"a\"] not balanced with ToolResult")`, i.e. the Rust text `ToolUse with id(s)
["a", "b\"c", "a"] not balanced with ToolResult`: the ids in push order, duplicates repeated, each
quoted, `"` escaped (lines 3374–3377; `ExtModel.stringsDebug` on ASCII ids, which does not reach the
opaque `nonAsciiDebugEscaped`). Rust tests `o18_validate_balance`, `o18_review_unpinned`. Placement:
top-level, `Specs`. -/
theorem validate_unbalanced_tool_uses (self : model.CreateMessageRequestParams)
    (tu₁ tu₂ tu₃ : model.content.ToolUseContent) (meta₁ meta₂ meta₃ : Option model.meta.MetaObject)
    (h_tu₁ : tu₁.id = "a") (h_tu₂ : tu₂.id = "b\"c") (h_tu₃ : tu₃.id = "a")
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolUse tu₁), «meta» := meta₁ },
       { role := .Assistant, content := .Single (.ToolUse tu₂), «meta» := meta₂ },
       { role := .Assistant, content := .Single (.ToolUse tu₃), «meta» := meta₃ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result =
        .Err "ToolUse with id(s) [\"a\", \"b\\\"c\", \"a\"] not balanced with ToolResult" ⦄ := by
  have h3 := Proofs.Model.Sampling.three_le_usize_max
  have hm := Proofs.Model.Sampling.thousand_le_maxStringBytes
  have hdbg : unbalancedMessage ["a", "b\"c", "a"] =
      "ToolUse with id(s) [\"a\", \"b\\\"c\", \"a\"] not balanced with ToolResult" := by
    simp [unbalancedMessage, ExtModel.stringsDebug, ExtModel.strDebug, ExtModel.strDebugChar,
      String.intercalate_cons_cons, String.intercalate_singleton]
  have hfits : ValidateFits self.messages.val := by
    intro _
    rw [h_messages]
    simp [BalanceFits, PendingFits, MessageFits, contentItems, balanceResult, collectPending,
      toolUseIds, hdbg, h_tu₁, h_tu₂, h_tu₃]
    exact ⟨by omega, by omega, by omega, le_trans (by decide +kernel) hm⟩
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, isToolResult,
    balanceResult, collectPending, toolUseIds, hdbg, List.findSome?_cons, h_tu₁, h_tu₂, h_tu₃]

/-- **O34 vector (OR4, bug H52, the unmatched text)**: messages `[assistant use a, user result
it's]`: `Err("ToolResult with toolUseId 'it's' has no matching ToolUse")`, the id inserted verbatim,
its `'` not escaped (lines 3363–3366). Rust test `o18_validate_balance`. Placement: top-level,
`Specs`. -/
theorem validate_unmatched_id_verbatim (self : model.CreateMessageRequestParams)
    (tu : model.content.ToolUseContent) (tr : model.content.ToolResultContent)
    (meta₁ meta₂ : Option model.meta.MetaObject)
    (h_tu : tu.id = "a") (h_tr : tr.tool_use_id = "it's")
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolUse tu), «meta» := meta₁ },
       { role := .User, content := .Single (.ToolResult tr), «meta» := meta₂ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolResult with toolUseId 'it's' has no matching ToolUse" ⦄ := by
  have h3 := Proofs.Model.Sampling.three_le_usize_max
  have hm := Proofs.Model.Sampling.thousand_le_maxStringBytes
  have hfits : ValidateFits self.messages.val := by
    intro _
    rw [h_messages]
    simp [BalanceFits, PendingFits, MessageFits, contentItems, balanceResult, collectPending,
      toolUseIds, takeToolResults, unmatchedMessage, h_tu, h_tr]
    exact ⟨by omega, le_trans (by decide +kernel) hm⟩
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, isToolResult,
    balanceResult, collectPending, toolUseIds, takeToolResults, unmatchedMessage,
    List.findSome?_cons, h_tu, h_tr]

/-- **O34 vector (OR5, no messages)**: with no messages, `validate` returns `Ok(())`. Rust test
`o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem validate_empty_messages (self : model.CreateMessageRequestParams)
    (h_messages : self.messages.val = []) :
    validate self ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ := by
  have h3 := Proofs.Model.Sampling.three_le_usize_max
  have hfits : ValidateFits self.messages.val := by
    intro _
    rw [h_messages]
    simp [BalanceFits, PendingFits, balanceResult, collectPending]
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  simp [validateResult, messagesError, balanceResult, collectPending]

/-- **O34 vector (OR5, OR11, empty content)**: one message of either role with content
`Multiple(vec![])` (e.g. `SamplingContent::default()`): `Ok(())`. Rust test
`o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem validate_empty_content (self : model.CreateMessageRequestParams) (role : model.Role)
    (items : alloc.vec.Vec model.SamplingMessageContentBlock)
    (meta₁ : Option model.meta.MetaObject) (h_items : items.val = [])
    (h_messages : self.messages.val =
      [{ role, content := .Multiple items, «meta» := meta₁ }]) :
    validate self ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ := by
  have h3 := Proofs.Model.Sampling.three_le_usize_max
  have hfits : ValidateFits self.messages.val := by
    intro _
    rw [h_messages]
    cases role <;> simp [BalanceFits, PendingFits, contentItems, balanceResult, collectPending,
      toolUseIds, takeToolResults, h_items]
  rw [validate_eq_validateResult self hfits, WP.spec_ok, h_messages]
  cases role <;> simp [validateResult, messagesError, messageError, contentItems, isToolResult,
    balanceResult, collectPending, toolUseIds, takeToolResults, h_items]

/-- **O34 ∘ O25 ∘ O16/O17 (text messages validate)**: parameters built by `new` from messages
each built by a successful `SamplingMessage::user_text` or `assistant_text` call (any
conversion instance and argument) validate: `Ok(())`. Covers only successful calls (the
hypotheses `… = ok …`). Placement: top-level, `Specs`. -/
theorem validate_new_of_text_messages (messages : alloc.vec.Vec model.SamplingMessage)
    (max_tokens : Std.U32) (params : model.CreateMessageRequestParams)
    (h_messages : ∀ msg ∈ messages.val, ∃ (T0 : Type) (inst : core.convert.Into T0 String)
      (text : T0), model.SamplingMessage.user_text inst text = ok msg ∨
        model.SamplingMessage.assistant_text inst text = ok msg)
    (h_new : new messages max_tokens = ok params) :
    validate params ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ := by
  obtain ⟨p, hp, hpv⟩ := Proofs.External.WP.exists_ok_of_spec (new_spec messages max_tokens)
  rw [hp, ok.injEq] at h_new
  subst h_new hpv
  apply validate_eq_ok_of_no_tool_items
  intro msg hmsg item hitem
  obtain ⟨T0, inst, text, h | h⟩ := h_messages msg hmsg
  · obtain ⟨_, t, ht⟩ := Proofs.Model.Sampling.content_of_text_eq_ok inst text msg .User
      (by unfold model.SamplingMessage.user_text at h; exact h)
    rw [ht] at hitem
    simp only [contentItems, List.mem_singleton] at hitem
    subst hitem
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, t, ht⟩ := Proofs.Model.Sampling.content_of_text_eq_ok inst text msg .Assistant
      (by unfold model.SamplingMessage.assistant_text at h; exact h)
    rw [ht] at hitem
    simp only [contentItems, List.mem_singleton] at hitem
    subst hitem
    exact ⟨rfl, rfl⟩

/-- **O34 ∘ O25 ∘ O19, O18 (a tool round trip validates)**: `new` of `[assistant_tool_use(id,
name, input), user_tool_result(tool_use_id, content)]` where `id` and `tool_use_id` convert to
the same string `s`: `Ok(())`. Premises: the conversions of `id` and `tool_use_id` return `s`
(caller code; the name never reaches `validate`, and the success of `assistant_tool_use` covers
its conversion); the calls succeed (successful calls). Placement: top-level, `Specs`. -/
theorem validate_new_tool_round_trip {T0 T1 T2 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String)
    (coreconvertIntoT2StringInst : core.convert.Into T2 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (tool_use_id : T2)
    (content : alloc.vec.Vec model.content.ContentBlock) (s : String)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok s)
    (h_tool_use_id_into : coreconvertIntoT2StringInst.into tool_use_id = ok s)
    (tool_use_msg tool_result_msg : model.SamplingMessage)
    (h_tool_use : model.SamplingMessage.assistant_tool_use coreconvertIntoT0StringInst
      coreconvertIntoT1StringInst id «name» input = ok tool_use_msg)
    (h_tool_result : model.SamplingMessage.user_tool_result coreconvertIntoT2StringInst
      tool_use_id content = ok tool_result_msg)
    (messages : alloc.vec.Vec model.SamplingMessage)
    (h_messages : messages.val = [tool_use_msg, tool_result_msg])
    (max_tokens : Std.U32) (params : model.CreateMessageRequestParams)
    (h_new : new messages max_tokens = ok params) :
    validate params ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ := by
  obtain ⟨p, hp, hpv⟩ := Proofs.External.WP.exists_ok_of_spec (new_spec messages max_tokens)
  rw [hp, ok.injEq] at h_new
  subst h_new hpv
  obtain ⟨_, hn⟩ := Proofs.Model.Sampling.name_into_eq_ok_of_assistant_tool_use _ _ _ _ _ _
    h_tool_use
  obtain ⟨u, hu, huv⟩ := Proofs.External.WP.exists_ok_of_spec
    (model.SamplingMessage.assistant_tool_use_spec coreconvertIntoT0StringInst
      coreconvertIntoT1StringInst id «name» input s _ h_id_into hn)
  rw [hu, ok.injEq] at h_tool_use
  subst h_tool_use huv
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec
    (model.SamplingMessage.user_tool_result_spec coreconvertIntoT2StringInst tool_use_id content s
      h_tool_use_id_into)
  rw [hr, ok.injEq] at h_tool_result
  subst h_tool_result hrv
  have h3 := Proofs.Model.Sampling.three_le_usize_max
  have hfits : ValidateFits messages.val := by
    intro _
    rw [h_messages]
    simp [BalanceFits, PendingFits, contentItems, balanceResult, collectPending, toolUseIds,
      takeToolResults]
    omega
  rw [validate_eq_validateResult _ hfits, WP.spec_ok]
  simp only at *
  rw [h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, isToolResult,
    balanceResult, collectPending, toolUseIds, takeToolResults, List.findSome?_cons]

/-- **O34 ∘ O25 ∘ O19 (a tool use without result)**: `new` of `[assistant_tool_use(id, name,
input)]` with `id` converting to `s`: `Err(unbalancedMessage [s])`, i.e. `ToolUse with id(s)
[<Debug of s>] not balanced with ToolResult`. Premises: the conversion of `id` returns `s` (caller
code; the name never reaches `validate`); the calls succeed; (M) the text fits in `isize::MAX`
bytes. Placement: top-level, `Specs`. -/
theorem validate_new_assistant_tool_use {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (s : String)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok s)
    (tool_use_msg : model.SamplingMessage)
    (h_tool_use : model.SamplingMessage.assistant_tool_use coreconvertIntoT0StringInst
      coreconvertIntoT1StringInst id «name» input = ok tool_use_msg)
    (messages : alloc.vec.Vec model.SamplingMessage) (h_messages : messages.val = [tool_use_msg])
    (max_tokens : Std.U32) (params : model.CreateMessageRequestParams)
    (h_new : new messages max_tokens = ok params)
    (h_fits : MessageFits (unbalancedMessage [s])) :
    validate params ⦃ (result : core.result.Result Unit String) =>
      result = .Err (unbalancedMessage [s]) ⦄ := by
  obtain ⟨p, hp, hpv⟩ := Proofs.External.WP.exists_ok_of_spec (new_spec messages max_tokens)
  rw [hp, ok.injEq] at h_new
  subst h_new hpv
  obtain ⟨_, hn⟩ := Proofs.Model.Sampling.name_into_eq_ok_of_assistant_tool_use _ _ _ _ _ _
    h_tool_use
  obtain ⟨u, hu, huv⟩ := Proofs.External.WP.exists_ok_of_spec
    (model.SamplingMessage.assistant_tool_use_spec coreconvertIntoT0StringInst
      coreconvertIntoT1StringInst id «name» input s _ h_id_into hn)
  rw [hu, ok.injEq] at h_tool_use
  subst h_tool_use huv
  have h3 := Proofs.Model.Sampling.three_le_usize_max
  have hfits : ValidateFits messages.val := by
    intro _
    rw [h_messages]
    have hf : "ToolUse with id(s) ".utf8ByteSize + (ExtModel.stringsDebug [s]).utf8ByteSize +
        " not balanced with ToolResult".utf8ByteSize ≤ ExtModel.maxStringBytes := by
      simpa [MessageFits, unbalancedMessage, String.utf8ByteSize_append] using h_fits
    simp [BalanceFits, PendingFits, MessageFits, contentItems, balanceResult, collectPending,
      toolUseIds, unbalancedMessage]
    omega
  rw [validate_eq_validateResult _ hfits, WP.spec_ok]
  simp only at *
  rw [h_messages]
  simp [validateResult, messagesError, messageError, contentItems, roleError, isToolResult,
    balanceResult, collectPending, toolUseIds, unbalancedMessage, List.findSome?_cons]

end rmcp.model.CreateMessageRequestParams

namespace rmcp.model.CreateMessageResult

/-- **O45 ∘ O42 ∘ O17**: a result built by `new` from a message built by a successful
`SamplingMessage::assistant_text` call validates: `Ok(())`. Covers only successful calls.
Placement: top-level, `Specs`. -/
theorem validate_new_assistant_text {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (text : T0)
    (message : model.SamplingMessage)
    (h_message : model.SamplingMessage.assistant_text coreconvertIntoT0StringInst text =
      ok message)
    (model_id : String) (result_value : model.CreateMessageResult)
    (h_new : new message model_id = ok result_value) :
    validate result_value ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ := by
  obtain ⟨hrole, _⟩ := Proofs.Model.Sampling.content_of_text_eq_ok coreconvertIntoT0StringInst text
    message .Assistant
    (by unfold model.SamplingMessage.assistant_text at h_message; exact h_message)
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec (new_spec message model_id)
  rw [hr, ok.injEq] at h_new
  subst h_new hrv
  refine WP.spec_mono (validate_spec _) ?_
  intro r hr
  rw [hr]
  simp [hrole]

/-- **O45 ∘ O42 ∘ O16 (OR8)**: a result built by `new` from a message built by a successful
`SamplingMessage::user_text` call is accepted by `new` but rejected by `validate`:
`Err("CreateMessageResult role must be 'assistant'")`. Covers only successful calls. Placement:
top-level, `Specs`. -/
theorem validate_new_user_text {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (text : T0)
    (message : model.SamplingMessage)
    (h_message : model.SamplingMessage.user_text coreconvertIntoT0StringInst text = ok message)
    (model_id : String) (result_value : model.CreateMessageResult)
    (h_new : new message model_id = ok result_value) :
    validate result_value ⦃ (result : core.result.Result Unit String) =>
      result = .Err "CreateMessageResult role must be 'assistant'" ⦄ := by
  obtain ⟨hrole, _⟩ := Proofs.Model.Sampling.content_of_text_eq_ok coreconvertIntoT0StringInst text
    message .User (by unfold model.SamplingMessage.user_text at h_message; exact h_message)
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec (new_spec message model_id)
  rw [hr, ok.injEq] at h_new
  subst h_new hrv
  refine WP.spec_mono (validate_spec _) ?_
  intro r hr
  rw [hr]
  simp [hrole]

end rmcp.model.CreateMessageResult

namespace rmcp.model.ModelPreferences

/-- **O40 = O35**: `ModelPreferences::default()` is `ModelPreferences::new()` (upstream lines
3459–3463), as computations. No premise. Placement: mentions the intermediate O35, `Internal`.
Its proof is expected to depend on the axioms `[propext, Quot.sound]` only (verify step of round
1). -/
theorem default_eq_new :
    Insts.CoreDefaultDefault.default = new := by
  rfl

end rmcp.model.ModelPreferences
