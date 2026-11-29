/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs

@[expose] public section

/-!
# Laws and specs of the externals of the `task.rs` Tasks API (Q01–Q16, translation patch 10)

Spec theorems for the models of `formal/trusted/Rmcp/FunsExternal.lean`, section "`task.rs`
Tasks API" (human decision QD2, 2026-11-29): `Option::ok_or_else` (`ok_or_else_some`,
`ok_or_else_none`, `ok_or_else_spec`), `PartialEq<&str>` of `Cow<str>` (`eq_borrowed`,
`eq_owned`, `eq_spec`: byte equality of the dereferenced `str`), and the three `task::prim`
message functions of patch 10 (`_eq`: the exact text; `_spec`; `length_utf8_*`: the UTF-8 byte
lengths 60, 48 and 44 that the QD tests check). Every model is exact; there is no `opaque`
constant among them, so no law here is about one. The abstract type `model.mrtr.InputRequest`
has no operation and no law.
-/

open Aeneas Aeneas.Std Result
open rmcp ExtModel

namespace Proofs.External.Task

/-! ## `Option::ok_or_else` -/

/-- `Option::ok_or_else` on `Some v`: `Ok v`; the closure is not called. -/
theorem core.option.Option.ok_or_else_some {T E F : Type}
    (inst : core.ops.function.FnOnce F Unit E) (v : T) (err : F) :
    core.option.Option.ok_or_else inst (some v) err = ok (core.result.Result.Ok v) := rfl

/-- `Option::ok_or_else` on `None`: `Err` of the closure's result, through its `FnOnce`
instance (its failure propagates). -/
theorem core.option.Option.ok_or_else_none {T E F : Type}
    (inst : core.ops.function.FnOnce F Unit E) (err : F) :
    core.option.Option.ok_or_else (T := T) inst none err =
      Std.bind (inst.call_once err ()) (fun e => ok (core.result.Result.Err e)) := rfl

/-- **Spec theorem for `Option::ok_or_else`**, for every closure instance: a postcondition `P`
holds of the result when it holds of `Ok v` for `self = Some v` (the closure is not called) and
the closure's `call_once` meets `P ∘ Err` for `self = None`. -/
@[step]
theorem core.option.Option.ok_or_else_spec {T E F : Type}
    (inst : core.ops.function.FnOnce F Unit E) (self : Option T) (err : F)
    (P : core.result.Result T E → Prop)
    (hsome : ∀ v, self = some v → P (core.result.Result.Ok v))
    (hnone : self = none → inst.call_once err () ⦃ fun e => P (core.result.Result.Err e) ⦄) :
    core.option.Option.ok_or_else inst self err ⦃ P ⦄ := by
  cases self with
  | some v => simp only [core.option.Option.ok_or_else, WP.spec_ok]; exact hsome v rfl
  | none =>
    exact WP.spec_bind (hnone rfl) fun e he => by simpa only [WP.spec_ok] using he

/-! ## `PartialEq<&str>` of `Cow<str>` -/

/-- `Cow::Borrowed(s) == other` compares the bytes of `s` and `other`. -/
theorem alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq_borrowed (s other : Str) :
    alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq (.Borrowed s) other =
      ok (decide (s.val = other.val)) := rfl

/-- `Cow::Owned(s) == other` compares the UTF-8 bytes of `s` and the bytes of `other`. -/
theorem alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq_owned (s : String)
    (other : Str) :
    alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq (.Owned s) other =
      ok (decide (utf8 s = other.val)) := rfl

/-- **Spec theorem for `<Cow<str> as PartialEq<&str>>::eq`**

Always succeeds: `true` exactly when the bytes of the `str` the `Cow` dereferences to (the
borrowed bytes, or the UTF-8 bytes of the owned string) are the bytes of `other`. -/
@[step]
theorem alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq_spec
    (self : alloc.borrow.Cow Str String) (other : Str) :
    alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq self other
      ⦃ (result : Bool) => (result = true ↔
        (match self with
          | .Borrowed s => s.val
          | .Owned s => utf8 s) = other.val) ⦄ := by
  cases self <;>
    simp only [alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq, WP.spec_ok,
      decide_eq_true_eq]

/-! ## `task::prim` (patch 10) -/

/-- `prim::missing_input_requests` returns the message of the original closure. -/
theorem model.task.prim.missing_input_requests_eq :
    model.task.prim.missing_input_requests =
      ok "task with status \"input_required\" is missing `inputRequests`" := rfl

/-- `prim::missing_result` returns the message of the original closure. -/
theorem model.task.prim.missing_result_eq :
    model.task.prim.missing_result =
      ok "task with status \"completed\" is missing `result`" := rfl

/-- `prim::missing_error` returns the message of the original closure. -/
theorem model.task.prim.missing_error_eq :
    model.task.prim.missing_error =
      ok "task with status \"failed\" is missing `error`" := rfl

/-- **Spec theorem for `prim::missing_input_requests`**: never fails; the exact message. -/
@[step]
theorem model.task.prim.missing_input_requests_spec :
    model.task.prim.missing_input_requests ⦃ (result : String) =>
      result = "task with status \"input_required\" is missing `inputRequests`" ⦄ := by
  simp only [model.task.prim.missing_input_requests, WP.spec_ok]

/-- **Spec theorem for `prim::missing_result`**: never fails; the exact message. -/
@[step]
theorem model.task.prim.missing_result_spec :
    model.task.prim.missing_result ⦃ (result : String) =>
      result = "task with status \"completed\" is missing `result`" ⦄ := by
  simp only [model.task.prim.missing_result, WP.spec_ok]

/-- **Spec theorem for `prim::missing_error`**: never fails; the exact message. -/
@[step]
theorem model.task.prim.missing_error_spec :
    model.task.prim.missing_error ⦃ (result : String) =>
      result = "task with status \"failed\" is missing `error`" ⦄ := by
  simp only [model.task.prim.missing_error, WP.spec_ok]

/-- The message of `prim::missing_input_requests` has 60 UTF-8 bytes, as the Rust literal. -/
theorem length_utf8_missing_input_requests :
    (utf8 "task with status \"input_required\" is missing `inputRequests`").length = 60 := by
  decide +kernel

/-- The message of `prim::missing_result` has 48 UTF-8 bytes, as the Rust literal. -/
theorem length_utf8_missing_result :
    (utf8 "task with status \"completed\" is missing `result`").length = 48 := by
  decide +kernel

/-- The message of `prim::missing_error` has 44 UTF-8 bytes, as the Rust literal. -/
theorem length_utf8_missing_error :
    (utf8 "task with status \"failed\" is missing `error`").length = 44 := by
  decide +kernel

end Proofs.External.Task
