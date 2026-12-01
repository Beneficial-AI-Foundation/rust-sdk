/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs
public import Proofs.External.String
public import Proofs.External.WP
public import Proofs.External.Std
public import Proofs.Model.Task.Common

@[expose] public section

/-!
# Spec theorems for the completion API of `model.rs` (F01–F21)

The types of the section "COMPLETION AND AUTOCOMPLETE" of `model.rs`: `CompletionContext` (F01
`new`, F02 `with_arguments`, F03 `get_argument`, F04 `has_arguments`), `CompleteRequestParams`
(F05 `new`, F06 `with_context`), `CompletionInfo` (F07 `new`, F08 `with_all_values`, F09
`with_pagination`, F10 `has_more_results`, F11 `total_available`, F12 `validate`),
`CompleteResult` (F13 `Default::default`, F14 `new`), `Reference` (F15 `for_prompt`, F16
`for_resource`, F17 `reference_type`), `ResourceTemplateReference` (F18 `new`), `PromptReference`
(F19 `new`, F20 `with_title`) and `ArgumentInfo` (F21 `new`), with the failure companions of the
caller conversions and of F03, the F03 corollaries, the boundary statements at 100 and 101 values
and nine compositions. Statements as signed off on 2026-12-01 (decision FS1); the 43 top-level ones
are restated in `formal/specs/Specs/Model.lean`, the 5 that mention the intermediate F07
`CompletionInfo::new` or F14 `CompleteResult::new` in `formal/proofs/Proofs/Internal/Model.lean`.
The theorem docstrings below are the signed-off text, with the bug numbers of decision FS2 added
(R1: bug H46, R2: bug H47).

Proved by unfolding the translated bodies with the external models. F07, F08, F09 and F12 through
the rewrite lemmas `new_eq`, `with_all_values_eq`, `with_pagination_eq` and `validate_eq`, which
state each body as `ok (if values.len() ≤ 100 then Ok … else Err message)` (the check
`len_gt_max_values_iff` and the message model `too_many_values_message_eq`); the stored total of
F08 by `val_cast_len_of_length_le` (the `as u32` cast keeps at most 100). F03 by the lookup lemmas
`Proofs.External.HashMap.find_borrowStr_eq_of_takeWhile` and `find_borrowStr_eq_fail_of_takeWhile`
(`Proofs/External/Std.lean`), an induction on the entries of the `HashMap::get` model with the
`Deref`/`Borrow<str>` model of `String` (`deref_spec`, `deref_fail`); its corollaries from F03, the
second through `utf8Bytes_eq_val_iff` (injectivity of `Defs.utf8Bytes`). F13, F14 with
`Proofs.Model.Task.resultTypeBytes_COMPLETE`. The compositions rewrite the successful call with the
same lemmas.

A concrete vector of the message model, `rmcp.model.prim.too_many_values_message_101_100`, and
the boundary statements at 101 values are not closed by `rfl` or `decide +kernel` (CONTRIBUTING,
"Concrete vectors"): in a `module` file the kernel cannot unfold `Nat.repr` (the `toString` of a
`Nat`), so both get stuck. They are closed by `simp only` with `toString_100` and `toString_101`,
which rewrite the decimal text with the core lemmas `Nat.repr_of_ge`, `Nat.repr_of_lt` and
`Nat.digitChar_eq_zero`/`_one`, and the string simprocs; the proofs stay kernel-checked, with no
native-code assumption.

Source: "crates/rmcp/src/model.rs", lines 3491–3813 at upstream `7caec76`. F07
`CompletionInfo::new` (patched lines 3605–3617), F08 `with_all_values` (patched 3620–3627), F09
`with_pagination` (patched 3630–3641) and F12 `validate` (patched 3654–3662) through hunk F1 of
translation patch 15, whose function `prim::too_many_values_message` is at patched lines
3668–3670 (patched copy `.llbc/work/crates/rmcp/src/model.rs`); the other 17 targets from the
unmodified source (`ORIGINAL`). The per-function lines in the theorem docstrings are upstream lines
unless marked "patched". Bugs H46, H47 (low) and the recorded behaviours R3–R11: see
`formal/specs/Specs/Model.lean`, "Completion API (F01–F21)".
-/

open Aeneas Aeneas.Std Result

namespace Proofs.Model.Completion

/-- The decimal text of `100` (the `Display` of `MAX_VALUES`). -/
theorem toString_100 : toString (100 : Nat) = "100" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_ge (by decide), Nat.repr_of_ge (by decide),
    Nat.repr_of_lt (by decide)]
  simp only [Nat.reduceDiv, Nat.reduceMod, Nat.digitChar_eq_one.2 rfl,
    Nat.digitChar_eq_zero.2 rfl, String.reduceSingleton, String.reduceAppend]

/-- The decimal text of `101`. -/
theorem toString_101 : toString (101 : Nat) = "101" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_ge (by decide), Nat.repr_of_ge (by decide),
    Nat.repr_of_lt (by decide)]
  simp only [Nat.reduceDiv, Nat.reduceMod, Nat.digitChar_eq_one.2 rfl,
    Nat.digitChar_eq_zero.2 rfl, String.reduceSingleton, String.reduceAppend]

end Proofs.Model.Completion

namespace rmcp.model.prim

/-- The message of `prim::too_many_values_message` (patch 15) at 101 values and `max = 100`: the
literal text of the Rust test `f15_completion_info_new`. -/
theorem too_many_values_message_101_100 :
    model.prim.too_many_values_message 101#usize 100#usize =
      ok "Too many completion values: 101 (max: 100)" := by
  simp only [model.prim.too_many_values_message, UScalar.ofNatCore_val_eq,
    Proofs.Model.Completion.toString_100, Proofs.Model.Completion.toString_101,
    String.reduceAppend]

end rmcp.model.prim

namespace rmcp.model.CompletionInfo

/-- The check `values.len() > MAX_VALUES` of lines 3604 and 3654, on the number of values. -/
theorem len_gt_max_values_iff (values : alloc.vec.Vec String) :
    alloc.vec.Vec.len values > MAX_VALUES ↔ 100 < values.val.length := by
  simp only [MAX_VALUES, gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val]
  rfl

/-- `prim::too_many_values_message(len, MAX_VALUES)`: the message with `max` = 100. -/
theorem too_many_values_message_eq (values : alloc.vec.Vec String) :
    model.prim.too_many_values_message (alloc.vec.Vec.len values) MAX_VALUES =
      ok ("Too many completion values: " ++ toString values.val.length ++ " (max: 100)") := by
  simp only [model.prim.too_many_values_message, MAX_VALUES, alloc.vec.Vec.len_val,
    UScalar.ofNatCore_val_eq, Proofs.Model.Completion.toString_100, String.append_assoc,
    String.reduceAppend]

/-- `CompletionInfo::new` as an equation (F07). -/
theorem new_eq (values : alloc.vec.Vec String) :
    new values =
      ok (if values.val.length ≤ 100 then .Ok { values, total := none, has_more := none }
        else .Err ("Too many completion values: " ++ toString values.val.length ++
          " (max: 100)")) := by
  unfold new
  by_cases h : values.val.length ≤ 100
  · simp only [len_gt_max_values_iff, Nat.not_lt.2 h, h, ↓reduceIte]
  · simp only [len_gt_max_values_iff, Nat.lt_of_not_le h, h, ↓reduceIte,
      too_many_values_message_eq, bind_ok]

/-- `CompletionInfo::validate` as an equation (F12). -/
theorem validate_eq (self : model.CompletionInfo) :
    validate self =
      ok (if self.values.val.length ≤ 100 then .Ok ()
        else .Err ("Too many completion values: " ++ toString self.values.val.length ++
          " (max: 100)")) := by
  unfold validate
  by_cases h : self.values.val.length ≤ 100
  · simp only [len_gt_max_values_iff, Nat.not_lt.2 h, h, ↓reduceIte]
  · simp only [len_gt_max_values_iff, Nat.lt_of_not_le h, h, ↓reduceIte,
      too_many_values_message_eq, bind_ok]

/-- `CompletionInfo::with_all_values` as an equation (F08); the total is the cast length. -/
theorem with_all_values_eq (values : alloc.vec.Vec String) :
    with_all_values values =
      ok (if values.val.length ≤ 100 then
          .Ok { values, total := some (UScalar.cast .U32 (alloc.vec.Vec.len values)),
                has_more := some false }
        else .Err ("Too many completion values: " ++ toString values.val.length ++
          " (max: 100)")) := by
  unfold with_all_values
  by_cases h : values.val.length ≤ 100
  · simp only [new_eq, h, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift]
  · simp only [new_eq, h, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

/-- `CompletionInfo::with_pagination` as an equation (F09). -/
theorem with_pagination_eq (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) :
    with_pagination values total has_more =
      ok (if values.val.length ≤ 100 then .Ok { values, total, has_more := some has_more }
        else .Err ("Too many completion values: " ++ toString values.val.length ++
          " (max: 100)")) := by
  unfold with_pagination
  by_cases h : values.val.length ≤ 100
  · simp only [new_eq, h, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  · simp only [new_eq, h, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

/-- The `u32` total of `with_all_values` has the number of values as its value, for at most 100
values (no truncation, R8). -/
theorem val_cast_len_of_length_le (values : alloc.vec.Vec String)
    (h : values.val.length ≤ 100) :
    (UScalar.cast .U32 (alloc.vec.Vec.len values)).val = values.val.length := by
  rw [UScalar.cast_val_eq, alloc.vec.Vec.len_val, alloc.vec.Vec.length,
    UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt (by omega)

end rmcp.model.CompletionInfo

namespace Proofs.Model.Completion

/-- For a `Str` with the bytes of `k`, the byte predicate of `get_argument_spec` is key equality
with `k` (`Defs.utf8Bytes` is injective). -/
theorem utf8Bytes_eq_val_iff (q : Str) (k : String) (h : q.val = Defs.utf8Bytes k)
    (s : String) :
    Defs.utf8Bytes s = q.val ↔ s = k := by
  rw [h]
  exact ⟨fun e => Proofs.External.Utf8.utf8_injective e, fun e => e ▸ rfl⟩

end Proofs.Model.Completion

namespace rmcp.model.CompletionContext

/-! ## F01–F04: `CompletionContext` (lines 3499–3541) -/

/-- **Spec theorem for `rmcp::model::CompletionContext::new`** (F01)

The context without arguments, `{arguments: None}` (`Self::default()`, line 3512; the derived
`Default`, line 3499, gives `None` for the `Option` field, lines 3505–3506). No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem new_spec :
    new ⦃ (result : model.CompletionContext) =>
      result = { arguments := none } ⦄ := by
  simp only [new, Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CompletionContext::with_arguments`** (F02)

`{arguments: Some(arguments)}`, the map unchanged, also when it is empty (lines 3516–3520; R6).
No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_arguments_spec
    (arguments : std.collections.hash.map.HashMap String String std.hash.random.RandomState
      alloc.alloc.Global) :
    with_arguments arguments ⦃ (result : model.CompletionContext) =>
      result = { arguments := some arguments } ⦄ := by
  simp only [with_arguments, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CompletionContext::get_argument`** (F03)

`None` when `arguments` is `None` (the `?` of line 3524); for `Some(m)`, the value of the first
entry of `m` whose key has the UTF-8 bytes of `name` (`m.get(name)`, line 3524: `HashMap::get` with
`K = String`, `Q = str`), `None` when no key does. With pairwise distinct keys (every Rust map) the
first such entry is the only one, so the result is the value stored under `name` (R5).

Premise: reached keys fit (`h_size`, on `Some(m)` only): every key that the lookup borrows before
the first key equal to `name` has at most `Usize.max` UTF-8 bytes; see the module docstring. It is
exactly the success condition; `get_argument_fail` is the other case. The `takeWhile` order is the
entry-list order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where `get`
hashes `name` and probes); the premise is a Lean-only size condition (no Rust `String` exceeds
`usize::MAX` bytes). Placement: top-level, `Specs`. -/
@[step]
theorem get_argument_spec (self : model.CompletionContext) («name» : Str)
    (h_size : ∀ m, self.arguments = some m →
      ∀ e ∈ m.entries.takeWhile (fun e => !decide (Defs.utf8Bytes e.1 = «name».val)),
        Defs.Skill.UsizeFits e.1) :
    get_argument self «name» ⦃ (result : Option String) =>
      match self.arguments with
      | none => result = none
      | some m =>
        result = (m.entries.find? (fun e => decide (Defs.utf8Bytes e.1 = «name».val))).map
          Prod.snd ⦄ := by
  rcases h : self.arguments with _ | m
  · simp only [get_argument, h, core.option.Option.as_ref,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
  · simp only [get_argument, h, core.option.Option.as_ref,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      std.collections.hash.map.HashMap.get,
      Proofs.External.HashMap.find_borrowStr_eq_of_takeWhile «name» m.entries (h_size m h),
      WP.spec_ok]
    -- `Defs.utf8Bytes` is `ExtModel.utf8` by definition (`utf8Bytes_eq_utf8`)
    rfl

/-- **F03, failing case**: if `arguments` is `Some(m)` and a key that the lookup borrows before the
first key equal to `name` has more than `Usize.max` UTF-8 bytes, `get_argument` gives `fail
maximumSizeExceeded` (the `Borrow<str>` model of that key; Lean only, no Rust `String` is that
long). With `get_argument_spec` this covers every input. Placement: top-level, `Specs`. -/
theorem get_argument_fail (self : model.CompletionContext) («name» : Str)
    (m : std.collections.hash.map.HashMap String String std.hash.random.RandomState
      alloc.alloc.Global)
    (h_arguments : self.arguments = some m)
    (h_big : ∃ e ∈ m.entries.takeWhile (fun e => !decide (Defs.utf8Bytes e.1 = «name».val)),
      ¬ Defs.Skill.UsizeFits e.1) :
    get_argument self «name» = fail .maximumSizeExceeded := by
  obtain ⟨e, he, hbig⟩ := h_big
  simp only [get_argument, h_arguments, core.option.Option.as_ref,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
    std.collections.hash.map.HashMap.get,
    Proofs.External.HashMap.find_borrowStr_eq_fail_of_takeWhile «name» m.entries
      ⟨e, he, Nat.lt_of_not_le hbig⟩]

/-- **F03 under "every key fits"**: the result of `get_argument_spec` (line 3524) when every key
of the map has at most `usize::MAX` UTF-8 bytes (`Defs.Skill.UsizeFits`, the premise form of
J07/J08 and `Defs.Meta.KeysFit`), which every Rust map meets. A corollary of `get_argument_spec`:
the premise implies its `h_size` (the `takeWhile` entries are entries of `m`). Placement:
top-level, `Specs`. -/
theorem get_argument_spec_of_keys_fit (self : model.CompletionContext) («name» : Str)
    (h_size : ∀ m, self.arguments = some m → ∀ e ∈ m.entries, Defs.Skill.UsizeFits e.1) :
    get_argument self «name» ⦃ (result : Option String) =>
      match self.arguments with
      | none => result = none
      | some m =>
        result = (m.entries.find? (fun e => decide (Defs.utf8Bytes e.1 = «name».val))).map
          Prod.snd ⦄ := by
  exact get_argument_spec self «name» (fun m hm e he =>
    h_size m hm e ((List.takeWhile_sublist _).subset he))

/-- **F03 for a name given as a Lean string**: if `name` has the UTF-8 bytes of `k : String`
(`name.val = Defs.utf8Bytes k`), the byte predicate of `get_argument_spec` is `decide (e.1 = k)`
on every entry (`Defs.utf8Bytes` is injective), so the result is the value of the first entry with
key `k`, in the form of `Theorems.External.HashMap.find?_key_of_mem`, `find?_key_of_not_mem` and
`find?_key_isSome_iff` (`formal/proofs/Proofs/Internal/External.lean`): with distinct keys, the
value stored under `k`, and `none` when `k` is not a key (R5). The premise is that of
`get_argument_spec`, rewritten with `k` (the weakest; "every key fits" implies it). For callers:
first reduce the `match self.arguments` (e.g. `simp only [h_arguments]`), then apply
`Theorems.External.HashMap.find?_key_of_mem` or `find?_key_of_not_mem`. A corollary of the
top-level F03 in `Defs` terms, like `get_argument_spec_of_keys_fit`. Placement: top-level,
`Specs`. -/
theorem get_argument_spec_of_val_eq_utf8Bytes (self : model.CompletionContext) («name» : Str)
    (k : String) (h_name : «name».val = Defs.utf8Bytes k)
    (h_size : ∀ m, self.arguments = some m →
      ∀ e ∈ m.entries.takeWhile (fun e => !decide (e.1 = k)), Defs.Skill.UsizeFits e.1) :
    get_argument self «name» ⦃ (result : Option String) =>
      match self.arguments with
      | none => result = none
      | some m => result = (m.entries.find? (fun e => decide (e.1 = k))).map Prod.snd ⦄ := by
  have h := get_argument_spec self «name» (by
    simp only [Proofs.Model.Completion.utf8Bytes_eq_val_iff «name» k h_name]
    exact h_size)
  simp only [Proofs.Model.Completion.utf8Bytes_eq_val_iff «name» k h_name] at h
  exact h

/-- **Spec theorem for `rmcp::model::CompletionContext::has_arguments`** (F04)

`true` exactly when `arguments` is `Some(m)` with `m` non-empty
(`self.arguments.as_ref().is_some_and(|args| !args.is_empty())`, line 3529); `Some` of the empty
map gives `false`, as `None` does (R6). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem has_arguments_spec (self : model.CompletionContext) :
    has_arguments self ⦃ (result : Bool) =>
      (result = true ↔ ∃ m, self.arguments = some m ∧ m.entries ≠ []) ⦄ := by
  rcases h : self.arguments with _ | m
  · simp only [has_arguments, h, core.option.Option.as_ref, bind_ok,
      core.option.Option.is_some_and_none, WP.spec_ok, Bool.false_eq_true, reduceCtorEq,
      false_and, exists_false]
  · -- the generated closure `!args.is_empty()` (line 3529); its name exceeds the line limit
    simp only [has_arguments, h, core.option.Option.as_ref, bind_ok,
      core.option.Option.is_some_and_some,
      has_arguments.closure.Insts.CoreOpsFunctionFnOnceTupleShared1HashMapStringStringRandomStateGlobalBool,
      has_arguments.closure.Insts.CoreOpsFunctionFnOnceTupleShared1HashMapStringStringRandomStateGlobalBool.call_once,
      std.collections.hash.map.HashMap.is_empty, WP.spec_ok, Option.some.injEq, exists_eq_left',
      decide_eq_true_eq, List.isEmpty_iff]

end rmcp.model.CompletionContext

namespace rmcp.model.CompleteRequestParams

/-! ## F05, F06: `CompleteRequestParams` (lines 3542–3573) -/

/-- **Spec theorem for `rmcp::model::CompleteRequestParams::new`** (F05)

Exactly the struct of lines 3560–3565: `meta` and `context` are `None`, `ref` and `argument`
unchanged. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (ref : model.Reference) (argument : model.ArgumentInfo) :
    new ref argument ⦃ (result : model.CompleteRequestParams) =>
      result = { «meta» := none, ref, argument, context := none } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CompleteRequestParams::with_context`** (F06)

`self` with `context := Some(context)` (line 3570), replacing a previous context (R9); `meta`,
`ref`, `argument` unchanged. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_context_spec (self : model.CompleteRequestParams)
    (context : model.CompletionContext) :
    with_context self context ⦃ (result : model.CompleteRequestParams) =>
      result = { self with context := some context } ⦄ := by
  simp only [with_context, WP.spec_ok]

end rmcp.model.CompleteRequestParams

namespace rmcp.model.CompletionInfo

/-! ## F07–F12: `CompletionInfo` (lines 3586–3663) -/

/-- **Spec theorem for `rmcp::model::CompletionInfo::new`** (F07)

`Ok {values, total: None, has_more: None}` exactly when there are at most `MAX_VALUES = 100` values
(line 3600; the check `values.len() > Self::MAX_VALUES`, line 3604; lines 3611–3615); otherwise
`Err` of `"Too many completion values: <n> (max: 100)"` with `n = values.len()` in decimal (lines
3605–3609; through `prim::too_many_values_message`, hunk F1 of patch 15, whose model is that text).
Upstream lines 3603–3616; patched lines 3605–3617 (check 3606, `prim` call 3607–3610, `Ok`
3612–3616; `prim` 3667–3671). No premise. Placement: called by F08 and F09, `Internal`. -/
@[step]
theorem new_spec (values : alloc.vec.Vec String) :
    new values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      match result with
      | .Ok info =>
        values.val.length ≤ 100 ∧ info = { values, total := none, has_more := none }
      | .Err message =>
        100 < values.val.length ∧
          message = "Too many completion values: " ++ toString values.val.length ++
            " (max: 100)" ⦄ := by
  by_cases h : values.val.length ≤ 100
  · simp only [new_eq, h, ↓reduceIte, WP.spec_ok, and_self]
  · simp only [new_eq, h, ↓reduceIte, WP.spec_ok, Nat.lt_of_not_le h, and_self]

/-- **F07 at 100 values**: accepted, `Ok {values, None, None}` (the largest accepted length).
Placement: mentions F07, `Internal`. -/
theorem new_of_length_eq_100 (values : alloc.vec.Vec String) (h_length : values.val.length = 100) :
    new values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      result = .Ok { values, total := none, has_more := none } ⦄ := by
  simp only [new_eq, h_length, Nat.le_refl, ↓reduceIte, WP.spec_ok]

/-- **F07 at 101 values**: rejected with exactly `"Too many completion values: 101 (max: 100)"`
(the Rust test `f15_completion_info_new`). Placement: mentions F07, `Internal`. -/
theorem new_of_length_eq_101 (values : alloc.vec.Vec String) (h_length : values.val.length = 101) :
    new values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      result = .Err "Too many completion values: 101 (max: 100)" ⦄ := by
  simp only [new_eq, h_length, Nat.reduceLeDiff, ↓reduceIte, WP.spec_ok]
  simp only [Proofs.Model.Completion.toString_101, String.reduceAppend]

/-- **Spec theorem for `rmcp::model::CompletionInfo::with_all_values`** (F08)

With at most 100 values: `Ok {values, total: Some(n), has_more: Some(false)}` where the `u32` `n`
is the number of values (lines 3619–3625: `Self::new(values)?`, then `total:
Some(completion.values.len() as u32)`, `has_more: Some(false)`, the values of `completion`); the
cast does not truncate (R8). With more: the `Err` of F07, unchanged by `?` (line 3620; `From<String>
for String` is the identity). Upstream lines 3619–3626; patched lines 3620–3627 (`?` 3621, cast
3623). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_all_values_spec (values : alloc.vec.Vec String) :
    with_all_values values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      match result with
      | .Ok info =>
        values.val.length ≤ 100 ∧
          ∃ total : U32, total.val = values.val.length ∧
            info = { values, total := some total, has_more := some false }
      | .Err message =>
        100 < values.val.length ∧
          message = "Too many completion values: " ++ toString values.val.length ++
            " (max: 100)" ⦄ := by
  by_cases h : values.val.length ≤ 100
  · simp only [with_all_values_eq, h, ↓reduceIte, WP.spec_ok, true_and]
    exact ⟨_, val_cast_len_of_length_le values h, rfl⟩
  · simp only [with_all_values_eq, h, ↓reduceIte, WP.spec_ok, Nat.lt_of_not_le h, and_self]

/-- **F08 at 100 values**: `Ok {values, total: Some(100), has_more: Some(false)}`. Placement:
top-level, `Specs`. -/
theorem with_all_values_of_length_eq_100 (values : alloc.vec.Vec String)
    (h_length : values.val.length = 100) :
    with_all_values values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      result = .Ok { values, total := some 100#u32, has_more := some false } ⦄ := by
  have h : values.val.length ≤ 100 := by omega
  simp only [with_all_values_eq, h, ↓reduceIte, WP.spec_ok, core.result.Result.Ok.injEq,
    model.CompletionInfo.mk.injEq, Option.some.injEq, true_and, and_true]
  apply UScalar.eq_of_val_eq
  rw [val_cast_len_of_length_le values h, h_length]
  rfl

/-- **F08 at 101 values**: `Err("Too many completion values: 101 (max: 100)")`. Placement:
top-level, `Specs`. -/
theorem with_all_values_of_length_eq_101 (values : alloc.vec.Vec String)
    (h_length : values.val.length = 101) :
    with_all_values values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      result = .Err "Too many completion values: 101 (max: 100)" ⦄ := by
  simp only [with_all_values_eq, h_length, Nat.reduceLeDiff, ↓reduceIte, WP.spec_ok]
  simp only [Proofs.Model.Completion.toString_101, String.reduceAppend]

/-- **Spec theorem for `rmcp::model::CompletionInfo::with_pagination`** (F09)

With at most 100 values: `Ok {values, total, has_more: Some(has_more)}`, with `total` and `has_more`
as given and not checked against the values or each other (lines 3629–3640; R1, bug H46). With more:
the `Err` of F07 (line 3634). Upstream lines 3629–3640; patched lines 3630–3641 (`?` 3635). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_pagination_spec (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) :
    with_pagination values total has_more ⦃
      (result : core.result.Result model.CompletionInfo String) =>
      match result with
      | .Ok info =>
        values.val.length ≤ 100 ∧ info = { values, total, has_more := some has_more }
      | .Err message =>
        100 < values.val.length ∧
          message = "Too many completion values: " ++ toString values.val.length ++
            " (max: 100)" ⦄ := by
  by_cases h : values.val.length ≤ 100
  · simp only [with_pagination_eq, h, ↓reduceIte, WP.spec_ok, and_self]
  · simp only [with_pagination_eq, h, ↓reduceIte, WP.spec_ok, Nat.lt_of_not_le h, and_self]

/-- **F09 at 100 values**: `Ok {values, total, has_more: Some(has_more)}`. Placement: top-level,
`Specs`. -/
theorem with_pagination_of_length_eq_100 (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) (h_length : values.val.length = 100) :
    with_pagination values total has_more ⦃
      (result : core.result.Result model.CompletionInfo String) =>
      result = .Ok { values, total, has_more := some has_more } ⦄ := by
  simp only [with_pagination_eq, h_length, Nat.le_refl, ↓reduceIte, WP.spec_ok]

/-- **F09 at 101 values**: `Err("Too many completion values: 101 (max: 100)")`, whatever `total`
and `has_more`. Placement: top-level, `Specs`. -/
theorem with_pagination_of_length_eq_101 (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) (h_length : values.val.length = 101) :
    with_pagination values total has_more ⦃
      (result : core.result.Result model.CompletionInfo String) =>
      result = .Err "Too many completion values: 101 (max: 100)" ⦄ := by
  simp only [with_pagination_eq, h_length, Nat.reduceLeDiff, ↓reduceIte, WP.spec_ok]
  simp only [Proofs.Model.Completion.toString_101, String.reduceAppend]

/-- **Spec theorem for `rmcp::model::CompletionInfo::has_more_results`** (F10)

`true` exactly when `has_more` is `Some(true)`: `self.has_more.unwrap_or(false)` (line 3644), so
`None` reads as `false` (R3). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem has_more_results_spec (self : model.CompletionInfo) :
    has_more_results self ⦃ (result : Bool) =>
      (result = true ↔ self.has_more = some true) ⦄ := by
  rcases h : self.has_more with _ | _ | _ <;>
    simp only [has_more_results, h, core.option.Option.unwrap_or, WP.spec_ok] <;> decide

/-- **Spec theorem for `rmcp::model::CompletionInfo::total_available`** (F11)

`total` (line 3649). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem total_available_spec (self : model.CompletionInfo) :
    total_available self ⦃ (result : Option U32) =>
      result = self.total ⦄ := by
  simp only [total_available, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::CompletionInfo::validate`** (F12)

`Ok(())` exactly when there are at most 100 values (line 3654: `self.values.len() >
Self::MAX_VALUES`; line 3661); otherwise `Err` of the message of F07 for `self.values.len()` (lines
3655–3659, `prim::too_many_values_message`, hunk F1 of patch 15). `total` and `has_more` are not
read (R2, bug H47). Upstream lines 3653–3662; patched lines 3654–3662 (check 3655, `prim` call
3656–3659, `Ok(())` 3661; `prim` 3667–3671). Nothing in the SDK calls it (R11). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem validate_spec (self : model.CompletionInfo) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      match result with
      | .Ok () => self.values.val.length ≤ 100
      | .Err message =>
        100 < self.values.val.length ∧
          message = "Too many completion values: " ++ toString self.values.val.length ++
            " (max: 100)" ⦄ := by
  by_cases h : self.values.val.length ≤ 100
  · simp only [validate_eq, h, ↓reduceIte, WP.spec_ok]
  · simp only [validate_eq, h, ↓reduceIte, WP.spec_ok, Nat.lt_of_not_le h, and_self]

/-- **F12 at 100 values**: `Ok(())`, whatever `total` and `has_more` (R2, bug H47). Placement:
top-level, `Specs`. -/
theorem validate_of_length_eq_100 (self : model.CompletionInfo)
    (h_length : self.values.val.length = 100) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Ok () ⦄ := by
  simp only [validate_eq, h_length, Nat.le_refl, ↓reduceIte, WP.spec_ok]

/-- **F12 at 101 values**: `Err("Too many completion values: 101 (max: 100)")` (the Rust test
`f15_completion_info_validate`). Placement: top-level, `Specs`. -/
theorem validate_of_length_eq_101 (self : model.CompletionInfo)
    (h_length : self.values.val.length = 101) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "Too many completion values: 101 (max: 100)" ⦄ := by
  simp only [validate_eq, h_length, Nat.reduceLeDiff, ↓reduceIte, WP.spec_ok]
  simp only [Proofs.Model.Completion.toString_101, String.reduceAppend]

end rmcp.model.CompletionInfo

namespace rmcp.model.CompleteResult

/-! ## F13, F14: `CompleteResult` (lines 3665–3702) -/

/-- **Spec theorem for `<rmcp::model::CompleteResult as Default>::default`** (F13)

`{result_type: Some(ResultType::COMPLETE), completion: {values: [], total: None, has_more: None},
meta: None}` (`Self::new(CompletionInfo::default())`, line 3689; the derived `Default` of
`CompletionInfo`, line 3586; `new`, lines 3696–3700; `ResultType::COMPLETE` is the borrowed
`"complete"`, line 1033), not the field-wise default (R7); the text of the result type is
`"complete"` (`Defs.Task.resultTypeBytes`, `Defs.Task.resultTypeComplete`, as Q12/Q14). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.CompleteResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE,
          completion := { values := alloc.vec.Vec.new String, total := none, has_more := none },
          «meta» := none } ∧
      result.result_type.map Defs.Task.resultTypeBytes =
        some (Defs.utf8Bytes Defs.Task.resultTypeComplete) ⦄ := by
  simp only [Insts.CoreDefaultDefault.default,
    model.CompletionInfo.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, new, bind_ok, WP.spec_ok, Option.map_some,
    Proofs.Model.Task.resultTypeBytes_COMPLETE, and_self]

/-- **Spec theorem for `rmcp::model::CompleteResult::new`** (F14)

`{result_type: Some(ResultType::COMPLETE), completion, meta: None}` (lines 3695–3701, struct
3696–3700), the completion unchanged (not validated, R11); the text of the result type is
`"complete"` (line 1033; `Defs.Task.resultTypeBytes`, as Q12/Q14). No premise. Placement: called
by F13, `Internal`. -/
@[step]
theorem new_spec (completion : model.CompletionInfo) :
    new completion ⦃ (result : model.CompleteResult) =>
      result = { result_type := some model.ResultType.COMPLETE, completion, «meta» := none } ∧
      result.result_type.map Defs.Task.resultTypeBytes =
        some (Defs.utf8Bytes Defs.Task.resultTypeComplete) ⦄ := by
  simp only [new, WP.spec_ok, Option.map_some, Proofs.Model.Task.resultTypeBytes_COMPLETE,
    and_self]

end rmcp.model.CompleteResult

namespace rmcp.model.Reference

/-! ## F15–F17: `Reference` (lines 3704–3739) -/

/-- **Spec theorem for `rmcp::model::Reference::for_prompt`** (F15)

`Reference::Prompt {name, title: None}` with `name` the result of the caller's conversion (lines
3721–3724); no title can be given (R4). Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem for_prompt_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (name_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string) :
    for_prompt coreconvertIntoT0StringInst «name» ⦃ (result : model.Reference) =>
      result = .Prompt { «name» := name_string, title := none } ⦄ := by
  simp only [for_prompt, h_name_into, bind_ok, WP.spec_ok]

/-- **F15 failure companion**: if the caller's conversion fails, `for_prompt` fails with the same
error (line 3722, the only fallible step). Placement: top-level, `Specs`. -/
theorem for_prompt_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    for_prompt coreconvertIntoT0StringInst «name» = fail e := by
  simp only [for_prompt, h_name_into, bind_fail]

/-- **Spec theorem for `rmcp::model::Reference::for_resource`** (F16)

`Reference::Resource {uri}` with `uri` the result of the caller's conversion (line 3729). Premise:
caller code. Placement: top-level, `Specs`. -/
@[step]
theorem for_resource_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    for_resource coreconvertIntoT0StringInst uri ⦃ (result : model.Reference) =>
      result = .Resource { uri := uri_string } ⦄ := by
  simp only [for_resource, h_uri_into, bind_ok, WP.spec_ok]

/-- **F16 failure companion**: if the caller's conversion fails, `for_resource` fails with the
same error (line 3729, the only fallible step). Placement: top-level, `Specs`. -/
theorem for_resource_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    for_resource coreconvertIntoT0StringInst uri = fail e := by
  simp only [for_resource, h_uri_into, bind_fail]

/-- **Spec theorem for `rmcp::model::Reference::reference_type`** (F17)

The UTF-8 bytes of `"ref/prompt"` for a prompt reference and of `"ref/resource"` for a resource
reference (lines 3734–3737), which are the serde tags of the two variants (lines 3709, 3711). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem reference_type_spec (self : model.Reference) :
    reference_type self ⦃ (result : Str) =>
      match self with
      | .Prompt _ => result.val = Defs.utf8Bytes "ref/prompt"
      | .Resource _ => result.val = Defs.utf8Bytes "ref/resource" ⦄ := by
  cases self <;>
    simp only [reference_type, WP.spec_ok, Proofs.External.Utf8.toStr_val,
      Proofs.External.Utf8.utf8Bytes_eq_utf8]

end rmcp.model.Reference

namespace rmcp.model.ResourceTemplateReference

/-! ## F18: `ResourceTemplateReference::new` (lines 3757–3768) -/

/-- **Spec theorem for `rmcp::model::ResourceTemplateReference::new`** (F18)

`{uri}` with `uri` the result of the caller's conversion (line 3766). Premise: caller code.
Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.ResourceTemplateReference) =>
      result = { uri := uri_string } ⦄ := by
  simp only [new, h_uri_into, bind_ok, WP.spec_ok]

/-- **F18 failure companion**: if the caller's conversion fails, `new` fails with the same error
(line 3766, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e := by
  simp only [new, h_uri_into, bind_fail]

end rmcp.model.ResourceTemplateReference

namespace rmcp.model.PromptReference

/-! ## F19, F20: `PromptReference` (lines 3770–3794) -/

/-- **Spec theorem for `rmcp::model::PromptReference::new`** (F19)

`{name, title: None}` with `name` the result of the caller's conversion (lines 3782–3785).
Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (name_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst «name» ⦃ (result : model.PromptReference) =>
      result = { «name» := name_string, title := none } ⦄ := by
  simp only [new, h_name_into, bind_ok, WP.spec_ok]

/-- **F19 failure companion**: if the caller's conversion fails, `new` fails with the same error
(line 3783, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst «name» = fail e := by
  simp only [new, h_name_into, bind_fail]

/-- **Spec theorem for `rmcp::model::PromptReference::with_title`** (F20)

`self` with `title := Some(title.into())` (line 3790), replacing a previous title (R9); `name`
unchanged. Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem with_title_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.PromptReference) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃ (result : model.PromptReference) =>
      result = { self with title := some title_string } ⦄ := by
  simp only [with_title, h_title_into, bind_ok, WP.spec_ok]

/-- **F20 failure companion**: if the caller's conversion fails, `with_title` fails with the same
error (line 3790, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_title_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.PromptReference) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e := by
  simp only [with_title, h_title_into, bind_fail]

end rmcp.model.PromptReference

namespace rmcp.model.ArgumentInfo

/-! ## F21: `ArgumentInfo::new` (lines 3796–3812) -/

/-- **Spec theorem for `rmcp::model::ArgumentInfo::new`** (F21)

`{name, value}` with `name` and `value` the results of the caller's two conversions, evaluated in
this order (lines 3807–3810). Premise: caller code. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (value : T1)
    (name_string value_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_value_into : coreconvertIntoT1StringInst.into value = ok value_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» value ⦃
      (result : model.ArgumentInfo) =>
      result = { «name» := name_string, value := value_string } ⦄ := by
  simp only [new, h_name_into, h_value_into, bind_ok, WP.spec_ok]

/-- **F21 failure companion (`name`)**: if the conversion of `name` fails, `new` fails with the
same error (line 3808 is evaluated first; `value` is not converted). Placement: top-level,
`Specs`. -/
theorem new_fail_name {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (value : T1)
    (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» value = fail e := by
  simp only [new, h_name_into, bind_fail]

/-- **F21 failure companion (`value`)**: if `name` converts and the conversion of `value` fails,
`new` fails with that error (line 3809 after line 3808). Placement: top-level, `Specs`. -/
theorem new_fail_value {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (value : T1)
    (name_string : String) (e : Error)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_value_into : coreconvertIntoT1StringInst.into value = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» value = fail e := by
  simp only [new, h_name_into, h_value_into, bind_ok, bind_fail]

end rmcp.model.ArgumentInfo

namespace rmcp.model.CompletionInfo

/-! ## Compositions of F07–F12

Composition theorems come last (CONTRIBUTING, "Statements appear in Rust source order"). Each
takes a successful call `f … = ok (.Ok info)` as a hypothesis: it covers only successful calls and
does not show that any call succeeds (the `_spec` statements above say when one does). -/

/-- **F12 after F07**: every `CompletionInfo` that `new` returns passes `validate` (lines 3604,
3654: the same bound). It covers only successful calls and does not show that any call succeeds
(`new_spec` says when one does). Placement: mentions F07, `Internal`. -/
theorem new_validate (values : alloc.vec.Vec String) (info : model.CompletionInfo)
    (h_new : new values = ok (.Ok info)) :
    validate info ⦃ (result : core.result.Result Unit String) =>
      result = .Ok () ⦄ := by
  rw [new_eq] at h_new
  by_cases h : values.val.length ≤ 100
  · simp only [h, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at h_new
    subst h_new
    simp only [validate_eq, h, ↓reduceIte, WP.spec_ok]
  · simp only [h, ↓reduceIte, ok.injEq, reduceCtorEq] at h_new

/-- **F12 after F08**: every `CompletionInfo` that `with_all_values` returns passes `validate`.
It covers only successful calls and does not show that any call succeeds (`with_all_values_spec`
says when one does). Placement: top-level, `Specs`. -/
theorem with_all_values_validate (values : alloc.vec.Vec String) (info : model.CompletionInfo)
    (h_with_all_values : with_all_values values = ok (.Ok info)) :
    validate info ⦃ (result : core.result.Result Unit String) =>
      result = .Ok () ⦄ := by
  rw [with_all_values_eq] at h_with_all_values
  by_cases h : values.val.length ≤ 100
  · simp only [h, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at h_with_all_values
    subst h_with_all_values
    simp only [validate_eq, h, ↓reduceIte, WP.spec_ok]
  · simp only [h, ↓reduceIte, ok.injEq, reduceCtorEq] at h_with_all_values

/-- **F12 after F09**: every `CompletionInfo` that `with_pagination` returns passes `validate`,
whatever `total` and `has_more` (R1, bug H46, R2, bug H47). It covers only successful calls and does
not show that any call succeeds (`with_pagination_spec` says when one does). Placement: top-level,
`Specs`. -/
theorem with_pagination_validate (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) (info : model.CompletionInfo)
    (h_with_pagination : with_pagination values total has_more = ok (.Ok info)) :
    validate info ⦃ (result : core.result.Result Unit String) =>
      result = .Ok () ⦄ := by
  rw [with_pagination_eq] at h_with_pagination
  by_cases h : values.val.length ≤ 100
  · simp only [h, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at h_with_pagination
    subst h_with_pagination
    simp only [validate_eq, h, ↓reduceIte, WP.spec_ok]
  · simp only [h, ↓reduceIte, ok.injEq, reduceCtorEq] at h_with_pagination

/-- **F10 after F08**: a `CompletionInfo` from `with_all_values` reports no more results (line
3623: `has_more: Some(false)`). It covers only successful calls and does not show that any call
succeeds (`with_all_values_spec` says when one does). Placement: top-level, `Specs`. -/
theorem with_all_values_has_more_results (values : alloc.vec.Vec String)
    (info : model.CompletionInfo)
    (h_with_all_values : with_all_values values = ok (.Ok info)) :
    has_more_results info ⦃ (result : Bool) =>
      result = false ⦄ := by
  rw [with_all_values_eq] at h_with_all_values
  by_cases h : values.val.length ≤ 100
  · simp only [h, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at h_with_all_values
    subst h_with_all_values
    simp only [has_more_results, core.option.Option.unwrap_or, WP.spec_ok]
  · simp only [h, ↓reduceIte, ok.injEq, reduceCtorEq] at h_with_all_values

/-- **F11 after F08**: a `CompletionInfo` from `with_all_values` reports the number of its values
as the total (line 3622). It covers only successful calls and does not show that any call
succeeds (`with_all_values_spec` says when one does). Placement: top-level, `Specs`. -/
theorem with_all_values_total_available (values : alloc.vec.Vec String)
    (info : model.CompletionInfo)
    (h_with_all_values : with_all_values values = ok (.Ok info)) :
    total_available info ⦃ (result : Option U32) =>
      ∃ total : U32, result = some total ∧ total.val = values.val.length ⦄ := by
  rw [with_all_values_eq] at h_with_all_values
  by_cases h : values.val.length ≤ 100
  · simp only [h, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at h_with_all_values
    subst h_with_all_values
    simp only [total_available, WP.spec_ok, Option.some.injEq, exists_eq_left']
    exact val_cast_len_of_length_le values h
  · simp only [h, ↓reduceIte, ok.injEq, reduceCtorEq] at h_with_all_values

/-- **F10 after F09**: a `CompletionInfo` from `with_pagination` reports the given `has_more`
(line 3637). It covers only successful calls and does not show that any call succeeds
(`with_pagination_spec` says when one does). Placement: top-level, `Specs`. -/
theorem with_pagination_has_more_results (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) (info : model.CompletionInfo)
    (h_with_pagination : with_pagination values total has_more = ok (.Ok info)) :
    has_more_results info ⦃ (result : Bool) =>
      result = has_more ⦄ := by
  rw [with_pagination_eq] at h_with_pagination
  by_cases h : values.val.length ≤ 100
  · simp only [h, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at h_with_pagination
    subst h_with_pagination
    simp only [has_more_results, core.option.Option.unwrap_or, WP.spec_ok]
  · simp only [h, ↓reduceIte, ok.injEq, reduceCtorEq] at h_with_pagination

/-- **F11 after F09**: a `CompletionInfo` from `with_pagination` reports the given `total`, not
checked against the values (line 3636; R1, bug H46). It covers only successful calls and does not
show that any call succeeds (`with_pagination_spec` says when one does). Placement: top-level,
`Specs`. -/
theorem with_pagination_total_available (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) (info : model.CompletionInfo)
    (h_with_pagination : with_pagination values total has_more = ok (.Ok info)) :
    total_available info ⦃ (result : Option U32) =>
      result = total ⦄ := by
  rw [with_pagination_eq] at h_with_pagination
  by_cases h : values.val.length ≤ 100
  · simp only [h, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at h_with_pagination
    subst h_with_pagination
    simp only [total_available, WP.spec_ok]
  · simp only [h, ↓reduceIte, ok.injEq, reduceCtorEq] at h_with_pagination

end rmcp.model.CompletionInfo

namespace rmcp.model.Reference

/-! ## Compositions of the reference constructors -/

/-- **F15 = `Prompt` ∘ F19**: `Reference::for_prompt(n)` and
`Reference::Prompt(PromptReference::new(n))` are the same `Result`, for every instance and
argument, failure included (lines 3721–3724, 3782–3785; R4). Placement: two top-level functions,
`Specs`. -/
theorem for_prompt_eq_promptReference_new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) («name» : T0) :
    for_prompt coreconvertIntoT0StringInst «name» =
      (do
        let p ← model.PromptReference.new coreconvertIntoT0StringInst «name»
        ok (model.Reference.Prompt p)) := by
  simp only [for_prompt, model.PromptReference.new, Aeneas.Std.bind_assoc, bind_ok]

/-- **F16 = `Resource` ∘ F18**: `Reference::for_resource(u)` and
`Reference::Resource(ResourceTemplateReference::new(u))` are the same `Result`, for every instance
and argument, failure included (lines 3729, 3766). Placement: two top-level functions, `Specs`. -/
theorem for_resource_eq_resourceTemplateReference_new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (uri : T0) :
    for_resource coreconvertIntoT0StringInst uri =
      (do
        let r ← model.ResourceTemplateReference.new coreconvertIntoT0StringInst uri
        ok (model.Reference.Resource r)) := by
  simp only [for_resource, model.ResourceTemplateReference.new, Aeneas.Std.bind_assoc, bind_ok]

end rmcp.model.Reference
