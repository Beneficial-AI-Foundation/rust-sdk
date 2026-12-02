/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Proofs.Model.NumberOrString
public import Proofs.Model.Completion
public import Proofs.Model.Subscriptions

@[expose] public section

/-!
# Internal spec file for crates/rmcp/src/model.rs (M06, M07; F07, F14; Z03a)

These are guarantees about crate-internal (`pub(crate)`) functions (M06, M07) and about the
intermediate public functions F07 `CompletionInfo::new` and F14 `CompleteResult::new` (called by
other verified functions) with the statements that mention them, and about the private,
patch-only helper Z03a `SubscriptionFilter::accepted_uris`, kept out of `formal/specs/`, which
holds only the top-level public API (human decisions 2026-11-24, 2026-11-28); the top-level public
functions of `model.rs` are in `formal/specs/Specs/Model.lean`. Index of all guarantees: `formal/specs/README.md`.

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| M06 | `NumberOrString::numeric_string_value` | number: `None`; string: (a) | none |
| M07 | `NumberOrString::matches_response_id` | `true` iff (b) | none |
| F07 | `CompletionInfo::new` | at most 100 values: `Ok {values, None, None}`; more: `Err` (c) | none |
| F07 | `…::new` at 100, 101 values | `Ok {values, None, None}`; `Err` (c) at 101 | length |
| F14 | `CompleteResult::new` | `{Some(COMPLETE), completion, None}`, text `"complete"` (R11) | none |
| F12 ∘ F07 | `new(v)?.validate()` | `Ok(())` for every `Ok` of F07 | successful call |
| Z03a | `SubscriptionFilter::accepted_uris` (patch 16) | `requested` filtered by membership in `accepted` | none |

Each row says that the call does not panic and that its result satisfies the guarantee. (a) the
value of its bytes under `Defs.parseI64` (the grammar of `i64::from_str`: an optional `+` or `-`,
then one or more ASCII digits, in the `i64` range), `None` if rejected. (b) the two ids are equal,
or `self` is `Number(n)` and the response id is a string whose `Defs.parseI64` value is `n`.
(c) the message `"Too many completion values: <n> (max: 100)"`, `n` the number of values in
decimal (`"Too many completion values: 101 (max: 100)"` at 101).

The F rows are the statements of the completion API (signed off 2026-12-01, decision FS1; proved
in `Proofs/Model/Completion.lean`) that mention an intermediate public function: F07
`CompletionInfo::new` (upstream lines 3603–3616, patched 3605–3617, through hunk F1 of translation
patch 15), called by F08 `with_all_values` and F09 `with_pagination`, and F14
`CompleteResult::new` (upstream lines 3695–3701, `ORIGINAL`), called by F13 `Default`. Each is
restated as `Theorems.model.<Type>.<name>` (the spec theorem's name without `_spec`). Premises
"length": `values.len()` is 100, resp. 101; "successful call": the statement takes `new values =
ok (.Ok info)` as a hypothesis, covers only successful calls and does not show that any call
succeeds. The top-level statements, the premises in full, the external models (F07: the model of
`prim::too_many_values_message`, patch 15; F14: none) and the bugs and recorded behaviours (R11:
nothing in the SDK calls `validate`; `new` wraps any `CompletionInfo`) are in
`formal/specs/Specs/Model.lean`, section "Completion API (F01–F21)".

The Z03a row is the statement of the subscription filter API (signed off 2026-12-02, decision
ZS1; proved in `Proofs/Model/Subscriptions.lean`) about the private helper `accepted_uris`, which
exists only in the patched copy (hunk S1 of translation patch 16, patched lines 2302–2310 of
`.llbc/work/crates/rmcp/src/model.rs`; no upstream line) and is called by Z03
`SubscriptionFilter::intersection` through the generated closure `intersection.closure.closure`.
It is restated as `Theorems.model.SubscriptionFilter.accepted_uris`. It uses the models of
`PartialEq` and `Clone` of `String` (`formal/trusted/Rmcp/FunsExternal.lean`) and, from the
Aeneas library, `<[T]>::contains`, the slice iterator and `Vec::push`. The top-level statements,
the premises, the external models and the recorded behaviours ZR1–ZR11 (decision ZS2; ZR1 is
about Z03a) are in `formal/specs/Specs/Model.lean`, section "Subscription filter API (Z01–Z13)".

Restated from `formal/specs/Specs/Model.lean` on 2026-11-24, when `formal/specs/` was restricted
to the public API; the statements and their `#print axioms` checks are unchanged. Each is a
theorem `Theorems.model.NumberOrString.<function>` proved by the spec theorem in
`Proofs/Model/NumberOrString.lean`. Signed off by the spec owner on 2026-11-24 (S24/S25 spec
cycle, `STATUS.md` at 9047c72).

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (widened for
Phase 2, plan Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan
Section 1). Aeneas `nightly-2026.11.28-b434e6e` (until 2026-11-29 `nightly-2026.11.24-fb44cb4`,
until 2026-11-24 `nightly-2026.08.20-5d08da4`). Line numbers refer to upstream `7caec76`, unmodified
(plan Section 13).

Definitions used: `Defs.JsonRpc` (`numericValue`) and `Defs.IntParse` (`Defs.parseI64`, through
`numericValue`), both in the `Defs` library (`formal/specs/Defs/`); F14 uses
`Defs.Task.resultTypeBytes`, `Defs.Task.resultTypeComplete` and `Defs.utf8Bytes`.

External models used (`trusted/Rmcp/FunsExternal.lean`): the models of the `Arc` deref (line
718), `str::parse` (line 985), `i64::from_str` (line 971, through the S27 deferred law
`Theorems.External.I64.Insts.CoreStrTraitsFromStrParseIntError.from_str_eq_parseI64` in
`Proofs/Internal/External.lean`) and `Result::ok` (`core.result.Result.ok`, line 785); M07 also
uses `Option`'s `PartialEq` (line 768) and the `Arc<str>` `PartialEq` (line 737), which calls the
`str` equality `Str.Insts.CoreCmpPartialEqStr.eq` (line 692), and the derived `PartialEq` of
`NumberOrString` (translated from line 304; no statement is about it). No statement reaches a
native-code assumption.

Statements here, in Rust source order: M06 (line 322), M07 (330); then F07 `new_spec`,
`new_of_length_eq_100`, `new_of_length_eq_101`, F14 `new_spec` and the composition `new_validate`
(the order of the signed-off draft); then Z03a `accepted_uris_spec` (patched lines 2302–2310).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs.JsonRpc

/-- M06 `numeric_string_value`: `None` for a numeric id; for a string id, the value of its bytes
under `Defs.parseI64` (the `i64::from_str` grammar), `None` if rejected. -/
theorem Theorems.model.NumberOrString.numeric_string_value (self : model.NumberOrString) :
    rmcp.model.NumberOrString.numeric_string_value self ⦃ (result : Option I64) =>
      result.map (·.val) = numericValue self ⦄ :=
  rmcp.model.NumberOrString.numeric_string_value_spec self

/--
info: 'Theorems.model.NumberOrString.numeric_string_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.NumberOrString.numeric_string_value

/-- M07 `matches_response_id`: `true` iff the ids are equal, or `self` is a number `n` and the
response id is a string whose `Defs.parseI64` value is `n`. -/
theorem Theorems.model.NumberOrString.matches_response_id
    (self response_id : model.NumberOrString) :
    rmcp.model.NumberOrString.matches_response_id self response_id ⦃ (result : Bool) =>
      (result = true ↔
        self = response_id ∨
          ∃ n : I64, self = .Number n ∧ numericValue response_id = some n.val) ⦄ :=
  rmcp.model.NumberOrString.matches_response_id_spec self response_id

/--
info: 'Theorems.model.NumberOrString.matches_response_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.NumberOrString.matches_response_id

/-! ## Completion API: the statements about F07 and F14 -/

namespace rmcp.model.CompletionInfo

/-- **Spec theorem for `rmcp::model::CompletionInfo::new`** (F07)

`Ok {values, total: None, has_more: None}` exactly when there are at most `MAX_VALUES = 100` values
(line 3600; the check `values.len() > Self::MAX_VALUES`, line 3604; lines 3611–3615); otherwise
`Err` of `"Too many completion values: <n> (max: 100)"` with `n = values.len()` in decimal (lines
3605–3609; through `prim::too_many_values_message`, hunk F1 of patch 15, whose model is that text).
Upstream lines 3603–3616; patched lines 3605–3617 (check 3606, `prim` call 3607–3610, `Ok`
3612–3616; `prim` 3667–3671). No premise. Placement: called by F08 and F09, `Internal`. -/
theorem _root_.Theorems.model.CompletionInfo.new (values : alloc.vec.Vec String) :
    new values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      match result with
      | .Ok info =>
        values.val.length ≤ 100 ∧ info = { values, total := none, has_more := none }
      | .Err message =>
        100 < values.val.length ∧
          message = "Too many completion values: " ++ toString values.val.length ++
            " (max: 100)" ⦄ :=
  rmcp.model.CompletionInfo.new_spec values

/--
info: 'Theorems.model.CompletionInfo.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.new

/-- **F07 at 100 values**: accepted, `Ok {values, None, None}` (the largest accepted length).
Placement: mentions F07, `Internal`. -/
theorem _root_.Theorems.model.CompletionInfo.new_of_length_eq_100
    (values : alloc.vec.Vec String) (h_length : values.val.length = 100) :
    new values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      result = .Ok { values, total := none, has_more := none } ⦄ :=
  rmcp.model.CompletionInfo.new_of_length_eq_100 values h_length

/--
info: 'Theorems.model.CompletionInfo.new_of_length_eq_100' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.new_of_length_eq_100

/-- **F07 at 101 values**: rejected with exactly `"Too many completion values: 101 (max: 100)"`
(the Rust test `f15_completion_info_new`). Placement: mentions F07, `Internal`. -/
theorem _root_.Theorems.model.CompletionInfo.new_of_length_eq_101
    (values : alloc.vec.Vec String) (h_length : values.val.length = 101) :
    new values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      result = .Err "Too many completion values: 101 (max: 100)" ⦄ :=
  rmcp.model.CompletionInfo.new_of_length_eq_101 values h_length

/--
info: 'Theorems.model.CompletionInfo.new_of_length_eq_101' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.new_of_length_eq_101

end rmcp.model.CompletionInfo

namespace rmcp.model.CompleteResult

/-- **Spec theorem for `rmcp::model::CompleteResult::new`** (F14)

`{result_type: Some(ResultType::COMPLETE), completion, meta: None}` (lines 3695–3701, struct
3696–3700), the completion unchanged (not validated, R11); the text of the result type is
`"complete"` (line 1033; `Defs.Task.resultTypeBytes`, as Q12/Q14). No premise. Placement: called
by F13, `Internal`. -/
theorem _root_.Theorems.model.CompleteResult.new (completion : model.CompletionInfo) :
    new completion ⦃ (result : model.CompleteResult) =>
      result = { result_type := some model.ResultType.COMPLETE, completion, «meta» := none } ∧
      result.result_type.map Defs.Task.resultTypeBytes =
        some (Defs.utf8Bytes Defs.Task.resultTypeComplete) ⦄ :=
  rmcp.model.CompleteResult.new_spec completion

/--
info: 'Theorems.model.CompleteResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompleteResult.new

end rmcp.model.CompleteResult

namespace rmcp.model.CompletionInfo

/-- **F12 after F07**: every `CompletionInfo` that `new` returns passes `validate` (lines 3604,
3654: the same bound). It covers only successful calls and does not show that any call succeeds
(`new_spec` says when one does). Placement: mentions F07, `Internal`. -/
theorem _root_.Theorems.model.CompletionInfo.new_validate
    (values : alloc.vec.Vec String) (info : model.CompletionInfo)
    (h_new : new values = ok (.Ok info)) :
    validate info ⦃ (result : core.result.Result Unit String) =>
      result = .Ok () ⦄ :=
  rmcp.model.CompletionInfo.new_validate values info h_new

/--
info: 'Theorems.model.CompletionInfo.new_validate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.new_validate

end rmcp.model.CompletionInfo

/-! ## Subscription filter API: the statement about Z03a -/

namespace rmcp.model.SubscriptionFilter

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::accepted_uris`** (Z03a, private,
patch-only)

The URIs of `requested` that `accepted` contains, in `requested`'s order and with its duplicates
(patched lines 2302–2310: a loop pushing `uri.clone()` for each `uri` of `requested` with
`accepted.contains(uri)`; `<[String]>::contains` compares by string equality). It never fails: the
result has at most as many elements as `requested`, a slice. URI membership is `String` equality,
i.e. UTF-8 byte equality (a Lean `String` is a byte array with a validity proof; the model of
`PartialEq for String` is `ok (decide (a = b))`, trusted
`alloc.string.String.Insts.CoreCmpPartialEqString.eq`, `FunsExternal.lean` line 597;
`<[String]>::contains` is the library `List.anyM (eq x)`, `Aeneas/Std/SliceIter.lean` lines 42–44).
No premise. Placement: private, reached from Z03 only; `formal/proofs/Proofs/Internal/Model.lean`
(patch-16, hunk S1). -/
theorem _root_.Theorems.model.SubscriptionFilter.accepted_uris (requested accepted : Slice String) :
    accepted_uris requested accepted ⦃ (result : alloc.vec.Vec String) =>
      result.val = requested.val.filter (fun uri => decide (uri ∈ accepted.val)) ⦄ :=
  rmcp.model.SubscriptionFilter.accepted_uris_spec requested accepted

/--
info: 'Theorems.model.SubscriptionFilter.accepted_uris' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.accepted_uris

end rmcp.model.SubscriptionFilter
