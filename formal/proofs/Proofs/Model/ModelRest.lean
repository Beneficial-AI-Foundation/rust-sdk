/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.External.String
public import Proofs.External.Std
public import Proofs.External.Skill
public import Proofs.External.Option
public import Proofs.Model.Task.Common
public import Proofs.Model.ToolCall
public import Proofs.Model.ReqParams

@[expose] public section

/-!
# Spec theorems for the second half of `model.rs` (MH01–MH39)

The targets of `model.rs` from upstream line 3833 to 5164: `Root` (MH01–MH03), `ListRootsResult`
(MH04, MH05), `TryFrom<ElicitRequestParamsWire> for ElicitRequestParams` (MH06), `ElicitResult`
(MH07–MH09), the `paginated_result!` expansions for `ListToolsResult` (MH10–MH13) and
`ListSkillsResult` (MH23–MH26), `GetPromptResult` (MH14–MH16), `GetTaskParams::new`,
`UpdateTaskParams::new`, `CancelTaskParams::new` (MH17–MH19), `TaskStatusNotificationParams`
(MH20–MH22), `GetSkillRequestParams` (MH27, MH28), `ReadResourceDirectoryRequestParams`
(MH29–MH31), `ClientRequest::method` (MH32), `ClientResult::empty` (MH33), `ServerResult::{empty,
task_ack, strip_result_type_for_legacy_peer, fill_missing_cache_hints}` (MH34–MH37) and
`TryInto<CancelledNotification>` for `ServerNotification` and `ClientNotification` (MH38, MH39);
the failure companions, corollaries and compositions. Statements as signed off on 2026-12-05
(decision MHS1), 82 in all: the 70 top-level statements are restated in
`formal/specs/Specs/Model.lean` (section "Second half of `model.rs` (MH01–MH39)"), the 12
about the intermediate MH10, MH11, MH15, MH20, MH24 and the private MH06 or mentioning them
in `formal/proofs/Proofs/Internal/Model.lean` (72 and 10 when signed off; MH10, called by RT01
of translation patch 24, and the composition MH37 ∘ MH10 moved there by decision RTD7). The
theorem docstrings below are the signed-off text, with the bug numbers of decision MHS2 added
(MHR1: bug H63, MHR4: bug H58, MHR7: bug H62, MHR8: bug H64). Definitions: `Defs.ModelRest`.

Proved by unfolding the translated bodies with the external models; the compositions with
MH35, MH10, D02 and RP05 go through their spec theorems (`step`). The constructors, setters,
`Default`s, MH06, MH33–MH35, MH38 and MH39 by `simp` on their bodies (the `_fail` companions
through the failing conversion). MH32 by cases: a typed variant returns the `toStr` literal of its
marker type's `VALUE` (`Proofs.External.Utf8.toStr_val`), a custom request goes through the model
of `String::as_str` (`alloc.string.String.as_str_spec`, and `alloc.string.String.as_bytes_fail`
for the failure companion). MH36 and MH37 through the equations
`ServerResult.strip_result_type_for_legacy_peer_eq` and `ServerResult.fill_missing_cache_hints_eq`
(the closures reach `ResultType::is_complete` through `Proofs.Model.Task.is_complete_eq`; the
model of `Option::get_or_insert` through `core.option.Option.get_or_insert_eq`); their corollaries
and compositions are then facts about `Defs.ModelRest.legacyStripped` and
`Defs.ModelRest.hintsFilled` (idempotence, the discriminator, the hints).

Source: "crates/rmcp/src/model.rs", upstream `7caec76`, lines 3833–5164 (per-target lines in
`formal/specs/Specs/Model.lean`, "Second half of `model.rs` (MH01–MH39)", "Source lines"); MH36
through hunk T1 of translation patch 21 (patched lines 5227–5234 of
`.llbc/work/crates/rmcp/src/model.rs`); linkage `patch-21` for MH36, `patch-18` for MH33,
`ORIGINAL` for the other 37 targets (decisions MHD1, MHD5). The per-function lines in the theorem
docstrings are upstream lines unless marked "patched".
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)
open Defs.Task (resultTypeBytes resultTypeComplete)
open Defs.ModelRest (clientRequestMethod stripComplete resultTypeField legacyStripped cacheHints
  fillCacheHints hintsFilled)

/-! ## Helper lemmas -/

namespace Proofs.Model.ModelRest

/-- The test of hunk T1 of translation patch 21 (`is_some_and(is_complete)`): the discriminator
is present and its text is exactly `"complete"`. -/
def stripTest : Option model.ResultType → Bool
  | none => false
  | some t => decide (resultTypeBytes t = utf8Bytes resultTypeComplete)

/-- `Option::is_some_and` with the closure of MH36 (`ResultType::is_complete`) is `stripTest`. -/
theorem is_some_and_strip_closure (o : Option model.ResultType) :
    core.option.Option.is_some_and
      model.ServerResult.strip_result_type_for_legacy_peer.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResultTypeBool
      o () = ok (stripTest o) := by
  rcases o with _ | t
  · rfl
  · simp only [core.option.Option.is_some_and,
      model.ServerResult.strip_result_type_for_legacy_peer.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResultTypeBool.call_once,
      Proofs.Model.Task.is_complete_eq, stripTest]

/-- Removing the discriminator exactly when `stripTest` holds is `stripComplete`. -/
theorem ite_stripTest (o : Option model.ResultType) :
    (if stripTest o = true then none else o) = stripComplete o := by
  rcases o with _ | t
  · rfl
  · simp only [stripTest, stripComplete, decide_eq_true_eq]

/-- `Option::is_some_and` with the closure of MH37 (`!is_complete`) is the negation of
`isCacheable`. -/
theorem is_some_and_fill_closure (o : Option model.ResultType) :
    core.option.Option.is_some_and
      model.ServerResult.fill_missing_cache_hints.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResultTypeBool
      o () = ok (!Defs.ModelRest.isCacheable o) := by
  rcases o with _ | t
  · rfl
  · simp only [core.option.Option.is_some_and,
      model.ServerResult.fill_missing_cache_hints.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResultTypeBool.call_once,
      Proofs.Model.Task.is_complete_eq, bind_ok, Defs.ModelRest.isCacheable, decide_eq_true_eq,
      decide_not]

/-- `stripComplete` is idempotent. -/
theorem stripComplete_stripComplete (o : Option model.ResultType) :
    stripComplete (stripComplete o) = stripComplete o := by
  rcases o with _ | t
  · rfl
  · by_cases h : resultTypeBytes t = utf8Bytes resultTypeComplete
    · simp only [stripComplete, h, ↓reduceIte]
    · simp only [stripComplete, h, ↓reduceIte]

/-- `legacyStripped` is idempotent. -/
theorem legacyStripped_legacyStripped (self : model.ServerResult) :
    legacyStripped (legacyStripped self) = legacyStripped self := by
  cases self <;> simp only [legacyStripped, stripComplete_stripComplete]

/-- `hintsFilled` is idempotent. -/
theorem hintsFilled_hintsFilled (self : model.ServerResult) :
    hintsFilled (hintsFilled self) = hintsFilled self := by
  cases self <;> simp only [hintsFilled] <;>
    rename_i r <;> by_cases hc : Defs.ModelRest.isCacheable r.result_type = true <;>
      simp only [hc, ↓reduceIte, Option.getD_some, Bool.false_eq_true]

/-- The hints of `hintsFilled` are those filled by `fillCacheHints`. -/
theorem cacheHints_hintsFilled (self : model.ServerResult) :
    cacheHints (hintsFilled self) = (cacheHints self).map fillCacheHints := by
  cases self <;> simp only [hintsFilled, cacheHints, Option.map_none, Option.map_some,
      fillCacheHints] <;>
    rename_i r <;> by_cases hc : Defs.ModelRest.isCacheable r.result_type = true <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true]

/-- `hintsFilled` keeps a result whose two hints are set. -/
theorem hintsFilled_eq_self_of_hints_set (self : model.ServerResult)
    (result_type : Option model.ResultType) (ttl_ms : Std.U64) (cache_scope : model.CacheScope)
    (h : cacheHints self = some (result_type, some ttl_ms, some cache_scope)) :
    hintsFilled self = self := by
  cases self <;> simp only [cacheHints, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    rename_i r <;> rcases r <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    simp only [hintsFilled, Option.getD_some, ite_self]

end Proofs.Model.ModelRest

open Proofs.Model.ModelRest

/-! ## MH36, MH37 as equations -/

namespace rmcp.model.ServerResult

/-- MH36 as an equation: `strip_result_type_for_legacy_peer` returns `legacyStripped self` and never
fails. -/
theorem strip_result_type_for_legacy_peer_eq (self : model.ServerResult) :
    strip_result_type_for_legacy_peer self = ok (legacyStripped self) := by
  cases self <;>
    simp only [strip_result_type_for_legacy_peer, legacyStripped,
      core.option.Option.as_ref, bind_ok, is_some_and_strip_closure, core.option.Option.take,
      ← ite_stripTest] <;>
    split <;> rfl

/-- MH37 as an equation: `fill_missing_cache_hints` returns `hintsFilled self` and never fails. -/
theorem fill_missing_cache_hints_eq (self : model.ServerResult) :
    fill_missing_cache_hints self = ok (hintsFilled self) := by
  cases self <;>
    simp only [fill_missing_cache_hints, hintsFilled,
      core.option.Option.as_ref, bind_ok, is_some_and_fill_closure] <;>
    rename_i r <;> cases Defs.ModelRest.isCacheable r.result_type <;>
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, bind_ok,
      core.option.Option.get_or_insert_eq]
  all_goals rfl

end rmcp.model.ServerResult

/-! ## `Root` (MH01–MH03) -/

namespace rmcp.model.Root

/-- **Spec theorem for `rmcp::model::Root::new`** (MH01)

Exactly the struct of upstream lines 3835–3841 (patched 3972–3978): `uri` the result of the
caller's `Into<String>` conversion (line 3837), stored exactly (no trimming; any text, not checked
to be a URI, `""` included, MHR9), `name` and `meta` `None` (lines 3838–3839). Premise: the caller's
conversion returns `uri_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.Root) =>
      result = { uri := uri_string, «name» := none, «meta» := none } ⦄ := by
  simp only [new, h_uri_into, bind_ok, WP.spec_ok]

/-- **MH01 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 3837, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e := by
  simp only [new, h_uri_into, bind_fail]

/-- **Spec theorem for `rmcp::model::Root::with_name`** (MH02)

`self` with `name := Some(name.into())`, every other field (`uri`, `meta`) unchanged (upstream
lines 3844–3847; patched 3981–3984): the converted string stored exactly (no trimming, any text),
replacing a previous name (MHR10). Premise: the caller's conversion returns `name_string` (caller
code). Placement: top-level, `Specs`. -/
@[step]
theorem with_name_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Root) («name» : T0) (name_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string) :
    with_name coreconvertIntoT0StringInst self «name» ⦃ (result : model.Root) =>
      result = { self with «name» := some name_string } ⦄ := by
  simp only [with_name, h_name_into, bind_ok, WP.spec_ok]

/-- **MH02 failure companion**: if the caller's conversion fails with `e`, `with_name` fails with
`e` (line 3845, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_name_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Root) («name» : T0) (e : Error)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    with_name coreconvertIntoT0StringInst self «name» = fail e := by
  simp only [with_name, h_name_into, bind_fail]

/-- **Spec theorem for `rmcp::model::Root::with_meta`** (MH03)

`self` with `meta := Some(meta)`, every other field (`uri`, `name`) unchanged (upstream lines
3850–3853; patched 3987–3990): a previous meta is replaced as a whole, not merged; the setter
cannot clear it (MHR10). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.Root) («meta» : model.meta.MetaObject) :
    with_meta self «meta» ⦃ (result : model.Root) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

end rmcp.model.Root

/-! ## `ListRootsResult` (MH04, MH05) -/

namespace rmcp.model.ListRootsResult

/-- **Spec theorem for `rmcp::model::ListRootsResult::new`** (MH04)

Exactly the struct of upstream lines 3879–3881 (patched 4016–4018): `roots` the argument unchanged
(empty allowed, roots not checked), `meta` `None`. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (roots : alloc.vec.Vec model.Root) :
    new roots ⦃ (result : model.ListRootsResult) =>
      result = { roots, «meta» := none } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListRootsResult::with_meta`** (MH05)

`self` with `meta := Some(meta)`, `roots` unchanged (upstream lines 3884–3887; patched
4021–4024): a previous meta is replaced as a whole, not merged; the setter cannot clear it
(MHR10). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.ListRootsResult) («meta» : model.meta.MetaObject) :
    with_meta self «meta» ⦃ (result : model.ListRootsResult) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

end rmcp.model.ListRootsResult

/-! ## MH06: `TryFrom<ElicitRequestParamsWire> for ElicitRequestParams` (private source type) -/

namespace rmcp.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError

/-- **Spec theorem for `<ElicitRequestParams as TryFrom<ElicitRequestParamsWire>>::try_from`**
(MH06)

Always `Ok` (upstream lines 3954–3982; patched 4091–4119; the `Err` type `serde_json::Error` is
never built): `Form { meta, message, requested_schema }` and the mode-less `LegacyForm { meta,
message, requested_schema }` (lines 3956–3969) both give `FormElicitationParams` with the three
fields moved unchanged; `Url { meta, message, url, elicitation_id }` (lines 3970–3980) gives
`UrlElicitationParams` with the four fields moved unchanged, in the same positions (no field is
swapped; `url` and `elicitation_id` unchecked, `""` allowed, MHR6). No premise. Placement:
internal (`ElicitRequestParamsWire` is a private enum, line 3925; precedent Q08/Q09),
`Internal`. -/
@[step]
theorem try_from_spec (value : model.ElicitRequestParamsWire) :
    try_from value ⦃ (result : core.result.Result model.ElicitRequestParams
      serde_json.error.Error) =>
      result = .Ok (match value with
        | .Form «meta» message requested_schema =>
          .FormElicitationParams «meta» message requested_schema
        | .Url «meta» message url elicitation_id =>
          .UrlElicitationParams «meta» message url elicitation_id
        | .LegacyForm «meta» message requested_schema =>
          .FormElicitationParams «meta» message requested_schema) ⦄ := by
  cases value <;> simp only [try_from, WP.spec_ok]

/-- **MH06, `LegacyForm` = `Form`**: the mode-less legacy wire form converts exactly as the tagged
form with the same fields, as computations (the or-pattern of upstream lines 3956–3964, MHR6). No
premise. Placement: internal, `Internal`. -/
theorem try_from_legacyForm («meta» : Option model.meta.RequestMetaObject) (message : String)
    (requested_schema : model.elicitation_schema.ElicitationSchema) :
    try_from (.LegacyForm «meta» message requested_schema) =
      try_from (.Form «meta» message requested_schema) := by
  rfl

end rmcp.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError

/-! ## `ElicitResult` (MH07–MH09) -/

namespace rmcp.model.ElicitResult

/-- **Spec theorem for `rmcp::model::ElicitResult::new`** (MH07)

Exactly the struct of upstream lines 4094–4100 (patched 4231–4237): `action` the argument, `content`
and `meta` `None`. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (action : model.ElicitationAction) :
    new action ⦃ (result : model.ElicitResult) =>
      result = { action, content := none, «meta» := none } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ElicitResult::with_content`** (MH08)

`self` with `content := Some(content)`, every other field (`action`, `meta`) unchanged (upstream
lines 4103–4106; patched 4240–4243): the value stored as given (any `Value`, `null` included),
whatever the action, `Decline` and `Cancel` included (MHR7, bug H62: the field doc, lines 4081–4083,
says "Only present when action is Accept"), replacing a previous content (MHR10). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_content_spec (self : model.ElicitResult) (content : serde_json.value.Value) :
    with_content self content ⦃ (result : model.ElicitResult) =>
      result = { self with content := some content } ⦄ := by
  simp only [with_content, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ElicitResult::with_meta`** (MH09)

`self` with `meta := Some(meta)`, every other field (`action`, `content`) unchanged (upstream lines
4109–4112; patched 4246–4249): a previous meta is replaced as a whole, not merged; the setter
cannot clear it (MHR10). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.ElicitResult) («meta» : model.meta.MetaObject) :
    with_meta self «meta» ⦃ (result : model.ElicitResult) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

end rmcp.model.ElicitResult

/-! ## `ListToolsResult` (MH10–MH13, `paginated_result!`) -/

namespace rmcp.model.ListToolsResult

/-- **Spec theorem for `rmcp::model::ListToolsResult::with_all_items`** (MH11)

Exactly the struct of the `paginated_result!` body, upstream lines 1947–1956 (expansion at lines
4398–4402; patched 1965–1974, 4535–4539): `result_type` `Some(ResultType::COMPLETE)`, `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (MHR4, extends bug H58), `tools` the argument
unchanged (empty allowed, tools not checked). No premise. Placement: intermediate (called by MH10
`Default`), `Internal`. -/
@[step]
theorem with_all_items_spec (items : alloc.vec.Vec model.tool.Tool) :
    with_all_items items ⦃ (result : model.ListToolsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, tools := items } ⦄ := by
  simp only [with_all_items, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListToolsResult::default`** (MH10, `Default`)

The hand-written `Default` of the `paginated_result!` body, upstream lines 1940–1944
(`Self::with_all_items(Default::default())`; expansion at lines 4398–4402; patched 1958–1962):
`result_type` `Some(ResultType::COMPLETE)` (not `None`, MHR11), `meta`, `next_cursor`, `ttl_ms` and
`cache_scope` `None` (MHR4, bug H58), `tools` empty (`Vec::new()`). No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ListToolsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, tools := alloc.vec.Vec.new model.tool.Tool } ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    with_all_items, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListToolsResult::with_ttl_ms`** (MH12)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (`paginated_result!` body,
upstream lines 1959–1962; expansion at lines 4398–4402; patched 1977–1980; any `u64`, `0` and
`u64::MAX` included; replaces a previous value, MHR10). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem with_ttl_ms_spec (self : model.ListToolsResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ListToolsResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ := by
  simp only [with_ttl_ms, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListToolsResult::with_cache_scope`** (MH13)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (`paginated_result!`
body, upstream lines 1965–1968; expansion at lines 4398–4402; patched 1983–1986; either scope;
replaces a previous value, MHR10). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_cache_scope_spec (self : model.ListToolsResult) (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ListToolsResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ := by
  simp only [with_cache_scope, WP.spec_ok]

end rmcp.model.ListToolsResult

/-! ## `GetPromptResult` (MH14–MH16) -/

namespace rmcp.model.GetPromptResult

/-- **Spec theorem for `rmcp::model::GetPromptResult::new`** (MH15)

Exactly the struct of upstream lines 4567–4574 (patched 4712–4719): `result_type`
`Some(ResultType::COMPLETE)`, `description` and `meta` `None`, `messages` the argument unchanged
(empty allowed). No premise. Placement: intermediate (called by MH14 `Default`), `Internal`. -/
@[step]
theorem new_spec (messages : alloc.vec.Vec model.prompt.PromptMessage) :
    new messages ⦃ (result : model.GetPromptResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, description := none, messages,
          «meta» := none } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::GetPromptResult::default`** (MH14, `Default`)

`Self::new(Vec::new())` (upstream lines 4559–4563; patched 4704–4708): `result_type`
`Some(ResultType::COMPLETE)` (not `None`, MHR11), `description` and `meta` `None`, `messages`
empty. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.GetPromptResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, description := none,
          messages := alloc.vec.Vec.new model.prompt.PromptMessage, «meta» := none } ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::GetPromptResult::with_description`** (MH16)

`self` with `description := Some(description.into())`, every other field (`result_type`,
`messages`, `meta`) unchanged (upstream lines 4577–4580; patched 4722–4725): the converted string
stored exactly (no trimming, any text), replacing a previous description (MHR10). Premise: the
caller's conversion returns `description_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_description_spec {D : Type} (coreconvertIntoDStringInst : core.convert.Into D String)
    (self : model.GetPromptResult) (description : D) (description_string : String)
    (h_description_into : coreconvertIntoDStringInst.into description = ok description_string) :
    with_description coreconvertIntoDStringInst self description ⦃
      (result : model.GetPromptResult) =>
      result = { self with description := some description_string } ⦄ := by
  simp only [with_description, h_description_into, bind_ok, WP.spec_ok]

/-- **MH16 failure companion**: if the caller's conversion fails with `e`, `with_description`
fails with `e` (line 4578, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_description_fail {D : Type} (coreconvertIntoDStringInst : core.convert.Into D String)
    (self : model.GetPromptResult) (description : D) (e : Error)
    (h_description_into : coreconvertIntoDStringInst.into description = fail e) :
    with_description coreconvertIntoDStringInst self description = fail e := by
  simp only [with_description, h_description_into, bind_fail]

end rmcp.model.GetPromptResult

/-! ## `GetTaskParams`, `UpdateTaskParams`, `CancelTaskParams` (MH17–MH19) -/

namespace rmcp.model.GetTaskParams

/-- **Spec theorem for `rmcp::model::GetTaskParams::new`** (MH17)

Exactly the struct of upstream lines 4602–4607 (patched 4747–4752): `meta` `None`, `task_id` the
result of the caller's `Into<String>` conversion (line 4605), stored exactly (no trimming, any
text, `""` included, MHR9). Premise: the caller's conversion returns `task_id_string` (caller
code). Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0) (task_id_string : String)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string) :
    new coreconvertIntoT0StringInst task_id ⦃ (result : model.GetTaskParams) =>
      result = { «meta» := none, task_id := task_id_string } ⦄ := by
  simp only [new, h_task_id_into, bind_ok, WP.spec_ok]

/-- **MH17 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4605, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0) (e : Error)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = fail e) :
    new coreconvertIntoT0StringInst task_id = fail e := by
  simp only [new, h_task_id_into, bind_fail]

end rmcp.model.GetTaskParams

namespace rmcp.model.UpdateTaskParams

/-- **Spec theorem for `rmcp::model::UpdateTaskParams::new`** (MH18)

Exactly the struct of upstream lines 4640–4646 (patched 4785–4791): `meta` `None`, `task_id` the
result of the caller's `Into<String>` conversion (line 4643), stored exactly (no trimming, MHR9),
`input_responses` the argument unchanged (any map, `{}` included; its keys are not compared with
outstanding input requests, although the field doc, lines 4633–4635, says each key MUST correspond
to one, MHR8, bug H64). Premise: the caller's conversion returns `task_id_string` (caller code).
Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0)
    (input_responses :
      alloc.collections.btree.map.BTreeMap String serde_json.value.Value alloc.alloc.Global)
    (task_id_string : String)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string) :
    new coreconvertIntoT0StringInst task_id input_responses ⦃
      (result : model.UpdateTaskParams) =>
      result = { «meta» := none, task_id := task_id_string, input_responses } ⦄ := by
  simp only [new, h_task_id_into, bind_ok, WP.spec_ok]

/-- **MH18 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4643, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0)
    (input_responses :
      alloc.collections.btree.map.BTreeMap String serde_json.value.Value alloc.alloc.Global)
    (e : Error) (h_task_id_into : coreconvertIntoT0StringInst.into task_id = fail e) :
    new coreconvertIntoT0StringInst task_id input_responses = fail e := by
  simp only [new, h_task_id_into, bind_fail]

end rmcp.model.UpdateTaskParams

namespace rmcp.model.CancelTaskParams

/-- **Spec theorem for `rmcp::model::CancelTaskParams::new`** (MH19)

Exactly the struct of upstream lines 4673–4678 (patched 4818–4823): `meta` `None`, `task_id` the
result of the caller's `Into<String>` conversion (line 4676), stored exactly (no trimming, any
text, MHR9). Premise: the caller's conversion returns `task_id_string` (caller code). Placement:
top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0) (task_id_string : String)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string) :
    new coreconvertIntoT0StringInst task_id ⦃ (result : model.CancelTaskParams) =>
      result = { «meta» := none, task_id := task_id_string } ⦄ := by
  simp only [new, h_task_id_into, bind_ok, WP.spec_ok]

/-- **MH19 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4676, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0) (e : Error)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = fail e) :
    new coreconvertIntoT0StringInst task_id = fail e := by
  simp only [new, h_task_id_into, bind_fail]

end rmcp.model.CancelTaskParams

/-! ## `TaskStatusNotificationParams` (MH20–MH22) -/

namespace rmcp.model.TaskStatusNotificationParams

/-- **Spec theorem for `rmcp::model::TaskStatusNotificationParams::new`** (MH20)

Exactly the struct of upstream lines 4712–4714 (patched 4857–4859): `meta` `None`, `task` the
argument unchanged (its status not compared with its payload; the `InputRequest`s it may hold are
moved, decision QD1). No premise. Placement: intermediate (called by MH22), `Internal`. -/
@[step]
theorem new_spec (task : model.task.DetailedTask) :
    new task ⦃ (result : model.TaskStatusNotificationParams) =>
      result = { «meta» := none, task } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::TaskStatusNotificationParams::with_meta`** (MH21)

`self` with `meta := Some(meta)`, `task` unchanged (upstream lines 4716–4719; patched 4861–4864):
a previous meta is replaced as a whole, not merged; the setter cannot clear it (MHR10). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.TaskStatusNotificationParams)
    («meta» : model.meta.NotificationMetaObject) :
    with_meta self «meta» ⦃ (result : model.TaskStatusNotificationParams) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

end rmcp.model.TaskStatusNotificationParams

namespace rmcp.model.TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask

/-- **Spec theorem for `<TaskStatusNotificationParams as From<DetailedTask>>::from`** (MH22)

`Self::new(task)` (upstream lines 4722–4726; patched 4867–4871): `meta` `None`, `task` the
argument unchanged. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem from_spec (task : model.task.DetailedTask) :
    «from» task ⦃ (result : model.TaskStatusNotificationParams) =>
      result = { «meta» := none, task } ⦄ := by
  simp only [«from», model.TaskStatusNotificationParams.new, WP.spec_ok]

end rmcp.model.TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask

/-! ## `ListSkillsResult` (MH23–MH26, `paginated_result!`) -/

namespace rmcp.model.ListSkillsResult

/-- **Spec theorem for `rmcp::model::ListSkillsResult::with_all_items`** (MH24)

Exactly the struct of the `paginated_result!` body, upstream lines 1947–1956 (expansion at lines
4753–4755; patched 1965–1974, 4898–4900): `result_type` `Some(ResultType::COMPLETE)`, `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (MHR4, extends bug H58), `skills` the argument
unchanged (empty allowed; not validated, unlike the server handler's `validate_skills`). No
premise. Placement: intermediate (called by MH23 `Default`), `Internal`. -/
@[step]
theorem with_all_items_spec (items : alloc.vec.Vec model.skill.Skill) :
    with_all_items items ⦃ (result : model.ListSkillsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, skills := items } ⦄ := by
  simp only [with_all_items, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListSkillsResult::default`** (MH23, `Default`)

The hand-written `Default` of the `paginated_result!` body, upstream lines 1940–1944 (expansion at
lines 4753–4755; patched 1958–1962): `result_type` `Some(ResultType::COMPLETE)` (MHR11), `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (MHR4, bug H58), `skills` empty. No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ListSkillsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none,
          skills := alloc.vec.Vec.new model.skill.Skill } ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    with_all_items, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListSkillsResult::with_ttl_ms`** (MH25)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (`paginated_result!` body,
upstream lines 1959–1962; expansion at lines 4753–4755; patched 1977–1980; any `u64`; replaces a
previous value, MHR10). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_ttl_ms_spec (self : model.ListSkillsResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ListSkillsResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ := by
  simp only [with_ttl_ms, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListSkillsResult::with_cache_scope`** (MH26)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (`paginated_result!`
body, upstream lines 1965–1968; expansion at lines 4753–4755; patched 1983–1986; replaces a
previous value, MHR10). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_cache_scope_spec (self : model.ListSkillsResult) (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ListSkillsResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ := by
  simp only [with_cache_scope, WP.spec_ok]

end rmcp.model.ListSkillsResult

/-! ## `GetSkillRequestParams` (MH27, MH28) -/

namespace rmcp.model.GetSkillRequestParams

/-- **Spec theorem for `rmcp::model::GetSkillRequestParams::new`** (MH27)

Exactly the struct of upstream lines 4771–4776 (patched 4916–4921): `meta` `None`, `uri` the
result of the caller's `Into<String>` conversion (line 4774), stored exactly (no trimming; any
text, not checked to be the URI of a `SKILL.md`, MHR9). Premise: the caller's conversion returns
`uri_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.GetSkillRequestParams) =>
      result = { «meta» := none, uri := uri_string } ⦄ := by
  simp only [new, h_uri_into, bind_ok, WP.spec_ok]

/-- **MH27 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4774, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e := by
  simp only [new, h_uri_into, bind_fail]

/-- **Spec theorem for `rmcp::model::GetSkillRequestParams::with_meta`** (MH28)

`self` with `meta := Some(meta)`, `uri` unchanged (upstream lines 4778–4781; patched 4923–4926):
a previous meta is replaced as a whole, not merged; the setter cannot clear it (MHR10). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.GetSkillRequestParams)
    («meta» : model.meta.RequestMetaObject) :
    with_meta self «meta» ⦃ (result : model.GetSkillRequestParams) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

end rmcp.model.GetSkillRequestParams

/-! ## `ReadResourceDirectoryRequestParams` (MH29–MH31) -/

namespace rmcp.model.ReadResourceDirectoryRequestParams

/-- **Spec theorem for `rmcp::model::ReadResourceDirectoryRequestParams::new`** (MH29)

Exactly the struct of upstream lines 4812–4818 (patched 4957–4963): `meta` and `cursor` `None`,
`uri` the result of the caller's `Into<String>` conversion (line 4816), stored exactly (no
trimming; any text, not checked to be a URI, MHR9). Premise: the caller's conversion returns
`uri_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.ReadResourceDirectoryRequestParams) =>
      result = { «meta» := none, cursor := none, uri := uri_string } ⦄ := by
  simp only [new, h_uri_into, bind_ok, WP.spec_ok]

/-- **MH29 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4816, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e := by
  simp only [new, h_uri_into, bind_fail]

/-- **Spec theorem for `rmcp::model::ReadResourceDirectoryRequestParams::with_cursor`** (MH30)

`self` with `cursor := Some(cursor.into())`, every other field (`meta`, `uri`) unchanged (upstream
lines 4820–4823; patched 4965–4968; `Cursor` is `String`, line 1843): the converted string stored
exactly (no trimming, any text, `""` included), replacing a previous cursor; the setter takes the
bare value and cannot clear the cursor (unlike RP01, MHR10). Premise: the caller's conversion
returns `cursor_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_cursor_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ReadResourceDirectoryRequestParams) (cursor : T0) (cursor_string : String)
    (h_cursor_into : coreconvertIntoT0StringInst.into cursor = ok cursor_string) :
    with_cursor coreconvertIntoT0StringInst self cursor ⦃
      (result : model.ReadResourceDirectoryRequestParams) =>
      result = { self with cursor := some cursor_string } ⦄ := by
  simp only [with_cursor, h_cursor_into, bind_ok, WP.spec_ok]

/-- **MH30 failure companion**: if the caller's conversion fails with `e`, `with_cursor` fails with
`e` (line 4821, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_cursor_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ReadResourceDirectoryRequestParams) (cursor : T0) (e : Error)
    (h_cursor_into : coreconvertIntoT0StringInst.into cursor = fail e) :
    with_cursor coreconvertIntoT0StringInst self cursor = fail e := by
  simp only [with_cursor, h_cursor_into, bind_fail]

/-- **Spec theorem for `rmcp::model::ReadResourceDirectoryRequestParams::with_meta`** (MH31)

`self` with `meta := Some(meta)`, every other field (`cursor`, `uri`) unchanged (upstream lines
4825–4828; patched 4970–4973): a previous meta is replaced as a whole, not merged; the setter
cannot clear it (MHR10). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.ReadResourceDirectoryRequestParams)
    («meta» : model.meta.RequestMetaObject) :
    with_meta self «meta» ⦃ (result : model.ReadResourceDirectoryRequestParams) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

end rmcp.model.ReadResourceDirectoryRequestParams

/-! ## MH32: `ClientRequest::method` -/

namespace rmcp.model.ClientRequest

/-- **Spec theorem for `rmcp::model::ClientRequest::method`** (MH32)

The returned `&str` has the UTF-8 bytes of `Defs.ModelRest.clientRequestMethod self` (upstream lines
4931–4956; patched 5076–5101): for each of the 21 typed variants the literal of its method marker
type (`r.method.as_str()`, the `ConstString::as_str` default returning `VALUE`, line 81; the
`const_string!` literals, e.g. `"tools/call"` line 4404), independently of the request's params and
extensions; for `CustomRequest(c)` the bytes of the stored `c.method`, verbatim (line 4954; `""`,
whitespace and standard names included, MHR1, bug H63). Premise (M): a custom request's method has
at most `usize::MAX` UTF-8 bytes (the `String::as_str` model; every Rust `String`). Placement:
top-level, `Specs`. -/
@[step]
theorem method_spec (self : model.ClientRequest)
    (h_size : ∀ c, self = .CustomRequest c → UsizeFits c.method) :
    method self ⦃ (result : Str) =>
      result.val = utf8Bytes (clientRequestMethod self) ⦄ := by
  cases self with
  | CustomRequest c =>
    simp only [method]
    exact alloc.string.String.as_str_spec c.method (h_size c rfl)
  | _ =>
    simp only [method, model.ConstString.as_str.default, WP.spec_ok, clientRequestMethod]
    simp only [
      model.CallToolRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.CancelTaskMethod.Insts.RmcpModelConstString.VALUE,
      model.CompleteRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.DiscoverRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.GetPromptRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.GetSkillRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.GetTaskMethod.Insts.RmcpModelConstString.VALUE,
      model.InitializeResultMethod.Insts.RmcpModelConstString.VALUE,
      model.ListPromptsRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.ListResourceTemplatesRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.ListResourcesRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.ListSkillsRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.ListToolsRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.PingRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.ReadResourceDirectoryRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.ReadResourceRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.SetLevelRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.SubscribeRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.SubscriptionsListenRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.UnsubscribeRequestMethod.Insts.RmcpModelConstString.VALUE,
      model.UpdateTaskMethod.Insts.RmcpModelConstString.VALUE]
    exact Proofs.External.Utf8.toStr_val _ _

/-- **MH32 failure companion** (Lean only): a custom request whose method has more than
`usize::MAX` UTF-8 bytes fails with `maximumSizeExceeded` (the `String::as_str` model, line 4954;
no Rust `String` is that long). Placement: top-level, `Specs`. -/
theorem method_fail (c : model.CustomRequest) (h_big : Usize.max < c.method.utf8ByteSize) :
    method (.CustomRequest c) = fail .maximumSizeExceeded := by
  simp only [method, alloc.string.String.as_str]
  exact alloc.string.String.as_bytes_fail _ h_big

/-- **MH32 on a custom request**: `method()` of `CustomRequest(c)` is `c.method` verbatim, whatever
it is: `""`, a string with surrounding whitespace, or the name of a standard request such as
`"tools/call"` (line 4954; MHR1, bug H63: as `ClientRequest` deserializes untagged, a standard-named
request whose params fail to parse lands here, so `method()` cannot tell it from the typed request).
Premise (M). Placement: top-level, `Specs`. -/
theorem method_customRequest (c : model.CustomRequest) (h_size : UsizeFits c.method) :
    method (.CustomRequest c) ⦃ (result : Str) => result.val = utf8Bytes c.method ⦄ := by
  exact alloc.string.String.as_str_spec c.method h_size

end rmcp.model.ClientRequest

/-! ## MH33: `ClientResult::empty` (patch-18 linkage) -/

namespace rmcp.model.ClientResult

/-- **Spec theorem for `rmcp::model::ClientResult::empty`** (MH33)

`ClientResult::EmptyResult(EmptyResult {})` (upstream lines 4978–4980; patched 5123–5125; the unit
argument is ignored, MHR12). Linkage `patch-18` through the type `CreateMessageResult` of the enum
(decision MHD5). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem empty_spec :
    empty () ⦃ (result : model.ClientResult) => result = .EmptyResult () ⦄ := by
  simp only [empty, WP.spec_ok]

end rmcp.model.ClientResult

/-! ## `ServerResult` (MH34–MH37) -/

namespace rmcp.model.ServerResult

/-- **Spec theorem for `rmcp::model::ServerResult::empty`** (MH34)

`ServerResult::EmptyResult(EmptyResult {})` (upstream lines 5037–5039; patched 5182–5184; the unit
argument is ignored, MHR12). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem empty_spec :
    empty () ⦃ (result : model.ServerResult) => result = .EmptyResult () ⦄ := by
  simp only [empty, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ServerResult::task_ack`** (MH35)

`ServerResult::TaskAckResult(TaskAckResult::new())` (upstream lines 5043–5045; patched
5188–5190): the acknowledgement `{ result_type: ResultType::COMPLETE, meta: None }` (Q14,
`task.rs` lines 426–430; the text of `COMPLETE` is `"complete"`, `model.rs` line 1033), as the
method doc says (lines 5041–5042). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem task_ack_spec :
    task_ack () ⦃ (result : model.ServerResult) =>
      result = .TaskAckResult { result_type := model.ResultType.COMPLETE, «meta» := none } ⦄ := by
  simp only [task_ack, model.task.TaskAckResult.new,
    model.task.TaskAckResult.Insts.CoreDefaultDefault.default, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ServerResult::strip_result_type_for_legacy_peer`** (MH36,
patch 21)

The result is `Defs.ModelRest.legacyStripped self` (upstream lines 5068–5083; patched 5213–5235,
hunk T1 at 5227–5234): on the ten variants `CompleteResult`, `GetPromptResult`,
`ListPromptsResult`, `ListResourcesResult`, `ListResourceTemplatesResult`, `ReadResourceResult`,
`ListToolsResult`, `CallToolResult`, `ListSkillsResult`, `GetSkillResult` (lines 5069–5079) the
discriminator becomes `None` exactly when it is present and its bytes are those of `"complete"`
(`take_if` with `is_complete`, line 5082; Q15, lines 1048–1050), and is kept otherwise; every other
field is unchanged; the ten other variants are returned unchanged (`_ => return`, line 5080;
MHR2). The `&mut self` of Rust is the returned value. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem strip_result_type_for_legacy_peer_spec (self : model.ServerResult) :
    strip_result_type_for_legacy_peer self ⦃ (result : model.ServerResult) =>
      result = legacyStripped self ⦄ := by
  simp only [strip_result_type_for_legacy_peer_eq, WP.spec_ok]

/-- **MH36, the discriminator**: on the ten variants with an optional discriminator, the one after
the call is `stripComplete` of the one before (`None` for exactly `"complete"`, else unchanged); the
other variants have none before and after (upstream lines 5069–5082). No premise. Placement:
top-level, `Specs`. -/
theorem strip_result_type_for_legacy_peer_resultTypeField (self : model.ServerResult) :
    strip_result_type_for_legacy_peer self ⦃ (result : model.ServerResult) =>
      resultTypeField result = (resultTypeField self).map stripComplete ⦄ := by
  rw [strip_result_type_for_legacy_peer_eq, WP.spec_ok]
  cases self <;> rfl

/-- **MH36 on the other ten variants**: `DiscoverResult`, `InitializeResult`,
`SubscriptionsListenResult`, `ElicitResult`, `CreateTaskResult`, `GetTaskResult`,
`InputRequiredResult`, `TaskAckResult`, `EmptyResult` and `CustomResult` are returned unchanged
(the `_ => return` arm, line 5080), whatever discriminator they carry: a `TaskAckResult` or
`GetTaskResult` keeps `"complete"`, a `CustomResult` keeps its JSON (MHR2). No premise.
Placement: top-level, `Specs`. -/
theorem strip_result_type_for_legacy_peer_eq_self_of_resultTypeField_eq_none
    (self : model.ServerResult) (h : resultTypeField self = none) :
    strip_result_type_for_legacy_peer self ⦃ (result : model.ServerResult) => result = self ⦄ := by
  rw [strip_result_type_for_legacy_peer_eq, WP.spec_ok]
  cases self <;> first | rfl | simp only [resultTypeField, reduceCtorEq] at h

/-- **Spec theorem for `rmcp::model::ServerResult::fill_missing_cache_hints`** (MH37)

The result is `Defs.ModelRest.hintsFilled self` (upstream lines 5112–5140; patched 5264–5292): on
the seven variants `ListToolsResult`, `ListPromptsResult`, `ListResourcesResult`,
`ListResourceTemplatesResult`, `ReadResourceResult`, `ListSkillsResult`, `GetSkillResult` (lines
5113–5130), when the discriminator is absent or exactly `"complete"` (lines 5133–5137, Q15), a
missing `ttl_ms` becomes `Some(0)` and a missing `cache_scope` `Some(CacheScope::Private)`
(`get_or_insert`, lines 5138–5139), a present one is kept; every other field, the discriminator
included, is unchanged; with any other discriminator, and on the thirteen other variants (`_ =>
return`, line 5131), the result is unchanged (MHR3, MHR15). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem fill_missing_cache_hints_spec (self : model.ServerResult) :
    fill_missing_cache_hints self ⦃ (result : model.ServerResult) =>
      result = hintsFilled self ⦄ := by
  simp only [fill_missing_cache_hints_eq, WP.spec_ok]

/-- **MH37, the hints**: on the seven cacheable variants, `(result_type, ttl_ms, cache_scope)` after
the call is `fillCacheHints` of the triple before; the other variants have none before and after
(upstream lines 5113–5139). No premise. Placement: top-level, `Specs`. -/
theorem fill_missing_cache_hints_cacheHints (self : model.ServerResult) :
    fill_missing_cache_hints self ⦃ (result : model.ServerResult) =>
      cacheHints result = (cacheHints self).map fillCacheHints ⦄ := by
  rw [fill_missing_cache_hints_eq, WP.spec_ok]
  exact cacheHints_hintsFilled self

/-- **MH37 on the other thirteen variants**: they are returned unchanged (the `_ => return` arm,
line 5131), `DiscoverResult` (whose hints are not optional), `CompleteResult`, `GetPromptResult`
and `CallToolResult` included. No premise. Placement: top-level, `Specs`. -/
theorem fill_missing_cache_hints_eq_self_of_cacheHints_eq_none (self : model.ServerResult)
    (h : cacheHints self = none) :
    fill_missing_cache_hints self ⦃ (result : model.ServerResult) => result = self ⦄ := by
  rw [fill_missing_cache_hints_eq, WP.spec_ok]
  cases self <;> first | rfl | simp only [cacheHints, reduceCtorEq] at h

/-- **MH37 keeps handler-set hints**: if both hints are set, the result is unchanged, whatever their
values (`ttl_ms` `0` or `u64::MAX`, `cache_scope` `Public` included) and whatever the
discriminator (the doc, line 5096: "Hints the handler set are kept"; `get_or_insert` on `Some`,
lines 5138–5139; MHR3). No premise. Placement: top-level, `Specs`. -/
theorem fill_missing_cache_hints_eq_self_of_hints_set (self : model.ServerResult)
    (result_type : Option model.ResultType) (ttl_ms : Std.U64) (cache_scope : model.CacheScope)
    (h : cacheHints self = some (result_type, some ttl_ms, some cache_scope)) :
    fill_missing_cache_hints self ⦃ (result : model.ServerResult) => result = self ⦄ := by
  rw [fill_missing_cache_hints_eq, WP.spec_ok]
  exact hintsFilled_eq_self_of_hints_set self result_type ttl_ms cache_scope h

end rmcp.model.ServerResult

/-! ## MH38, MH39: `TryInto<CancelledNotification>` -/

namespace rmcp.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification

/-- **Spec theorem for `<ServerNotification as TryInto<CancelledNotification>>::try_into`** (MH38)

`Ok(t)` for `CancelledNotification(t)`, the envelope moved unchanged (its params, `request_id: None`
included, and its extensions), and `Err(self)` for each of the nine other variants, the
notification returned unchanged (upstream lines 5145–5154; patched 5297–5306; MHR5). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem try_into_spec (self : model.ServerNotification) :
    try_into self ⦃ (result : core.result.Result (model.Notification
      model.CancelledNotificationMethod model.CancelledNotificationParam)
      model.ServerNotification) =>
      match self with
      | .CancelledNotification t => result = .Ok t
      | _ => result = .Err self ⦄ := by
  cases self <;> simp only [try_into, WP.spec_ok]

/-- **MH38 on a custom notification**: `Err` of the same notification, whatever its method,
`"notifications/cancelled"` included (only the typed variant converts, line 5148; MHR5). No
premise. Placement: top-level, `Specs`. -/
theorem try_into_customNotification (c : model.CustomNotification) :
    try_into (.CustomNotification c) ⦃ (result : core.result.Result (model.Notification
      model.CancelledNotificationMethod model.CancelledNotificationParam)
      model.ServerNotification) =>
      result = .Err (.CustomNotification c) ⦄ := by
  simp only [try_into, WP.spec_ok]

end rmcp.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification

namespace rmcp.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification

/-- **Spec theorem for `<ClientNotification as TryInto<CancelledNotification>>::try_into`** (MH39)

`Ok(t)` for `CancelledNotification(t)`, the envelope moved unchanged (`request_id: None`
included), and `Err(self)` for each of the four other variants, the notification returned
unchanged (upstream lines 5156–5165; patched 5308–5317; MHR5). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem try_into_spec (self : model.ClientNotification) :
    try_into self ⦃ (result : core.result.Result (model.Notification
      model.CancelledNotificationMethod model.CancelledNotificationParam)
      model.ClientNotification) =>
      match self with
      | .CancelledNotification t => result = .Ok t
      | _ => result = .Err self ⦄ := by
  cases self <;> simp only [try_into, WP.spec_ok]

/-- **MH39 on a custom notification**: `Err` of the same notification, whatever its method,
`"notifications/cancelled"` included (line 5159; MHR5). No premise. Placement: top-level,
`Specs`. -/
theorem try_into_customNotification (c : model.CustomNotification) :
    try_into (.CustomNotification c) ⦃ (result : core.result.Result (model.Notification
      model.CancelledNotificationMethod model.CancelledNotificationParam)
      model.ClientNotification) =>
      result = .Err (.CustomNotification c) ⦄ := by
  simp only [try_into, WP.spec_ok]

end rmcp.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification

/-! ## Compositions: `Default` and `From` identities (internal) -/

namespace rmcp.model.ListToolsResult

/-- **MH10 = MH11 applied to the empty vector**: `ListToolsResult::default()` is
`with_all_items(Vec::new())`, as computations (`paginated_result!` body, lines 1940–1944; MHR11).
No premise. Placement: mentions the intermediate MH11, `Internal`. -/
theorem default_eq_with_all_items :
    Insts.CoreDefaultDefault.default = with_all_items (alloc.vec.Vec.new model.tool.Tool) := by
  simp only [Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    bind_ok]

end rmcp.model.ListToolsResult

namespace rmcp.model.GetPromptResult

/-- **MH14 = MH15 applied to the empty vector**: `GetPromptResult::default()` is
`GetPromptResult::new(Vec::new())`, as computations (upstream lines 4559–4563; MHR11). No premise.
Placement: mentions the intermediate MH15, `Internal`. -/
theorem default_eq_new :
    Insts.CoreDefaultDefault.default = new (alloc.vec.Vec.new model.prompt.PromptMessage) := by
  rfl

end rmcp.model.GetPromptResult

namespace rmcp.model.TaskStatusNotificationParams

/-- **MH22 = MH20**: `TaskStatusNotificationParams::from(task)` is `new(task)`, as computations
(upstream lines 4722–4726). No premise. Placement: mentions the intermediate MH20, `Internal`. -/
theorem from_eq_new (task : model.task.DetailedTask) :
    Insts.CoreConvertFromDetailedTask.from task = new task := by
  rfl

end rmcp.model.TaskStatusNotificationParams

namespace rmcp.model.ListSkillsResult

/-- **MH23 = MH24 applied to the empty vector**: `ListSkillsResult::default()` is
`with_all_items(Vec::new())`, as computations (`paginated_result!` body, lines 1940–1944; MHR11).
No premise. Placement: mentions the intermediate MH24, `Internal`. -/
theorem default_eq_with_all_items :
    Insts.CoreDefaultDefault.default = with_all_items (alloc.vec.Vec.new model.skill.Skill) := by
  simp only [Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    bind_ok]

end rmcp.model.ListSkillsResult

/-! ## Compositions: a later setter call replaces an earlier one -/

namespace rmcp.model.Root

/-- **MH02 ∘ MH02**: `with_name(a).with_name(b)` has `name: Some(b.into())`, every other field of
`self` unchanged (upstream lines 3844–3847: the second assignment replaces the first; MHR10).
Premise: both conversions return the strings named (caller code). Placement: top-level, `Specs`. -/
theorem with_name_with_name {T0 T1 : Type} (inst₁ : core.convert.Into T0 String)
    (inst₂ : core.convert.Into T1 String) (self : model.Root) (name₁ : T0) (name₂ : T1)
    (s₁ s₂ : String) (h₁ : inst₁.into name₁ = ok s₁) (h₂ : inst₂.into name₂ = ok s₂) :
    (do
      let r ← with_name inst₁ self name₁
      with_name inst₂ r name₂) ⦃ (result : model.Root) =>
      result = { self with «name» := some s₂ } ⦄ := by
  simp only [with_name, h₁, h₂, bind_ok, WP.spec_ok]

/-- **MH03 ∘ MH03**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `uri` and `name` unchanged
(upstream lines 3850–3853: the second assignment replaces the first, no merge; MHR10; decision
MHD11). No premise. Placement: top-level, `Specs`. -/
theorem with_meta_with_meta (self : model.Root) (meta₁ meta₂ : model.meta.MetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.Root) =>
      result = { self with «meta» := some meta₂ } ⦄ := by
  simp only [with_meta, bind_ok, WP.spec_ok]

end rmcp.model.Root

namespace rmcp.model.ListRootsResult

/-- **MH05 ∘ MH05**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `roots` unchanged (upstream
lines 3884–3887; MHR10). No premise. Placement: top-level, `Specs`. -/
theorem with_meta_with_meta (self : model.ListRootsResult) (meta₁ meta₂ : model.meta.MetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.ListRootsResult) =>
      result = { self with «meta» := some meta₂ } ⦄ := by
  simp only [with_meta, bind_ok, WP.spec_ok]

end rmcp.model.ListRootsResult

namespace rmcp.model.ElicitResult

/-- **MH08 ∘ MH08**: `with_content(a).with_content(b)` has `content: Some(b)`, `action` and `meta`
unchanged (upstream lines 4103–4106; MHR10). No premise. Placement: top-level, `Specs`. -/
theorem with_content_with_content (self : model.ElicitResult)
    (content₁ content₂ : serde_json.value.Value) :
    (do
      let r ← with_content self content₁
      with_content r content₂) ⦃ (result : model.ElicitResult) =>
      result = { self with content := some content₂ } ⦄ := by
  simp only [with_content, bind_ok, WP.spec_ok]

/-- **MH09 ∘ MH09**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `action` and `content`
unchanged (upstream lines 4109–4112; MHR10). No premise. Placement: top-level, `Specs`. -/
theorem with_meta_with_meta (self : model.ElicitResult) (meta₁ meta₂ : model.meta.MetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.ElicitResult) =>
      result = { self with «meta» := some meta₂ } ⦄ := by
  simp only [with_meta, bind_ok, WP.spec_ok]

end rmcp.model.ElicitResult

namespace rmcp.model.ListToolsResult

/-- **MH12 ∘ MH12**: `with_ttl_ms(a).with_ttl_ms(b)` has `ttl_ms: Some(b)`, every other field
unchanged (`paginated_result!` body, upstream lines 1959–1962; expansion at lines 4398–4402;
MHR10; decision MHD11). No premise. Placement: top-level, `Specs`. -/
theorem with_ttl_ms_with_ttl_ms (self : model.ListToolsResult) (ttl_ms₁ ttl_ms₂ : Std.U64) :
    (do
      let r ← with_ttl_ms self ttl_ms₁
      with_ttl_ms r ttl_ms₂) ⦃ (result : model.ListToolsResult) =>
      result = { self with ttl_ms := some ttl_ms₂ } ⦄ := by
  simp only [with_ttl_ms, bind_ok, WP.spec_ok]

/-- **MH13 ∘ MH13**: `with_cache_scope(a).with_cache_scope(b)` has `cache_scope: Some(b)`, every
other field unchanged (`paginated_result!` body, upstream lines 1965–1968; expansion at lines
4398–4402; MHR10; decision MHD11). No premise. Placement: top-level, `Specs`. -/
theorem with_cache_scope_with_cache_scope (self : model.ListToolsResult)
    (cache_scope₁ cache_scope₂ : model.CacheScope) :
    (do
      let r ← with_cache_scope self cache_scope₁
      with_cache_scope r cache_scope₂) ⦃ (result : model.ListToolsResult) =>
      result = { self with cache_scope := some cache_scope₂ } ⦄ := by
  simp only [with_cache_scope, bind_ok, WP.spec_ok]

end rmcp.model.ListToolsResult

namespace rmcp.model.GetPromptResult

/-- **MH16 ∘ MH16**: `with_description(a).with_description(b)` has `description: Some(b.into())`,
every other field unchanged (upstream lines 4577–4580; MHR10). Premise: both conversions return the
strings named (caller code). Placement: top-level, `Specs`. -/
theorem with_description_with_description {D₁ D₂ : Type} (inst₁ : core.convert.Into D₁ String)
    (inst₂ : core.convert.Into D₂ String) (self : model.GetPromptResult) (description₁ : D₁)
    (description₂ : D₂) (s₁ s₂ : String) (h₁ : inst₁.into description₁ = ok s₁)
    (h₂ : inst₂.into description₂ = ok s₂) :
    (do
      let r ← with_description inst₁ self description₁
      with_description inst₂ r description₂) ⦃ (result : model.GetPromptResult) =>
      result = { self with description := some s₂ } ⦄ := by
  simp only [with_description, h₁, h₂, bind_ok, WP.spec_ok]

end rmcp.model.GetPromptResult

namespace rmcp.model.TaskStatusNotificationParams

/-- **MH21 ∘ MH21**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `task` unchanged (upstream
lines 4716–4719; MHR10; decision MHD11). No premise. Placement: top-level, `Specs`. -/
theorem with_meta_with_meta (self : model.TaskStatusNotificationParams)
    (meta₁ meta₂ : model.meta.NotificationMetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.TaskStatusNotificationParams) =>
      result = { self with «meta» := some meta₂ } ⦄ := by
  simp only [with_meta, bind_ok, WP.spec_ok]

end rmcp.model.TaskStatusNotificationParams

namespace rmcp.model.ListSkillsResult

/-- **MH25 ∘ MH25**: `with_ttl_ms(a).with_ttl_ms(b)` has `ttl_ms: Some(b)`, every other field
unchanged (`paginated_result!` body, upstream lines 1959–1962; expansion at lines 4753–4755;
MHR10; decision MHD11). No premise. Placement: top-level, `Specs`. -/
theorem with_ttl_ms_with_ttl_ms (self : model.ListSkillsResult) (ttl_ms₁ ttl_ms₂ : Std.U64) :
    (do
      let r ← with_ttl_ms self ttl_ms₁
      with_ttl_ms r ttl_ms₂) ⦃ (result : model.ListSkillsResult) =>
      result = { self with ttl_ms := some ttl_ms₂ } ⦄ := by
  simp only [with_ttl_ms, bind_ok, WP.spec_ok]

/-- **MH26 ∘ MH26**: `with_cache_scope(a).with_cache_scope(b)` has `cache_scope: Some(b)`, every
other field unchanged (`paginated_result!` body, upstream lines 1965–1968; expansion at lines
4753–4755; MHR10; decision MHD11). No premise. Placement: top-level, `Specs`. -/
theorem with_cache_scope_with_cache_scope (self : model.ListSkillsResult)
    (cache_scope₁ cache_scope₂ : model.CacheScope) :
    (do
      let r ← with_cache_scope self cache_scope₁
      with_cache_scope r cache_scope₂) ⦃ (result : model.ListSkillsResult) =>
      result = { self with cache_scope := some cache_scope₂ } ⦄ := by
  simp only [with_cache_scope, bind_ok, WP.spec_ok]

end rmcp.model.ListSkillsResult

namespace rmcp.model.GetSkillRequestParams

/-- **MH28 ∘ MH28**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `uri` unchanged (upstream
lines 4778–4781; MHR10). No premise. Placement: top-level, `Specs`. -/
theorem with_meta_with_meta (self : model.GetSkillRequestParams)
    (meta₁ meta₂ : model.meta.RequestMetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.GetSkillRequestParams) =>
      result = { self with «meta» := some meta₂ } ⦄ := by
  simp only [with_meta, bind_ok, WP.spec_ok]

end rmcp.model.GetSkillRequestParams

namespace rmcp.model.ReadResourceDirectoryRequestParams

/-- **MH30 ∘ MH30**: `with_cursor(a).with_cursor(b)` has `cursor: Some(b.into())`, `meta` and `uri`
unchanged (upstream lines 4820–4823; MHR10). Premise: both conversions return the strings named
(caller code). Placement: top-level, `Specs`. -/
theorem with_cursor_with_cursor {T0 T1 : Type} (inst₁ : core.convert.Into T0 String)
    (inst₂ : core.convert.Into T1 String) (self : model.ReadResourceDirectoryRequestParams)
    (cursor₁ : T0) (cursor₂ : T1) (s₁ s₂ : String) (h₁ : inst₁.into cursor₁ = ok s₁)
    (h₂ : inst₂.into cursor₂ = ok s₂) :
    (do
      let r ← with_cursor inst₁ self cursor₁
      with_cursor inst₂ r cursor₂) ⦃ (result : model.ReadResourceDirectoryRequestParams) =>
      result = { self with cursor := some s₂ } ⦄ := by
  simp only [with_cursor, h₁, h₂, bind_ok, WP.spec_ok]

/-- **MH31 ∘ MH31**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `cursor` and `uri` unchanged
(upstream lines 4825–4828; MHR10). No premise. Placement: top-level, `Specs`. -/
theorem with_meta_with_meta (self : model.ReadResourceDirectoryRequestParams)
    (meta₁ meta₂ : model.meta.RequestMetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.ReadResourceDirectoryRequestParams) =>
      result = { self with «meta» := some meta₂ } ⦄ := by
  simp only [with_meta, bind_ok, WP.spec_ok]

end rmcp.model.ReadResourceDirectoryRequestParams

/-! ## Compositions of `strip_result_type_for_legacy_peer` and `fill_missing_cache_hints` -/

namespace rmcp.model.ServerResult

/-- **MH36 ∘ MH36**: stripping twice is stripping once (upstream lines 5068–5083: a stripped
discriminator is `None` and stays so; a kept one is not `"complete"`; MHR14). No premise.
Placement: top-level, `Specs`. -/
theorem strip_result_type_for_legacy_peer_idem (self : model.ServerResult) :
    (do
      let r ← strip_result_type_for_legacy_peer self
      strip_result_type_for_legacy_peer r) ⦃ (result : model.ServerResult) =>
      result = legacyStripped self ⦄ := by
  simp only [strip_result_type_for_legacy_peer_eq, bind_ok, legacyStripped_legacyStripped,
    WP.spec_ok]

/-- **MH37 ∘ MH37**: filling twice is filling once (upstream lines 5112–5140: after the first call
both hints of a cacheable result are set and the discriminator is unchanged; MHR15). No premise.
Placement: top-level, `Specs`. -/
theorem fill_missing_cache_hints_idem (self : model.ServerResult) :
    (do
      let r ← fill_missing_cache_hints self
      fill_missing_cache_hints r) ⦃ (result : model.ServerResult) =>
      result = hintsFilled self ⦄ := by
  simp only [fill_missing_cache_hints_eq, bind_ok, hintsFilled_hintsFilled, WP.spec_ok]

/-- **MH36 ∘ MH35**: the task acknowledgement keeps its `"complete"` discriminator when stripped
for a legacy peer (upstream lines 5043–5045, 5080: `TaskAckResult` is not among the ten variants;
MHR2). No premise. Placement: top-level, `Specs`. -/
theorem strip_result_type_for_legacy_peer_task_ack :
    (do
      let r ← task_ack ()
      strip_result_type_for_legacy_peer r) ⦃ (result : model.ServerResult) =>
      result = .TaskAckResult { result_type := model.ResultType.COMPLETE, «meta» := none } ⦄ := by
  step with task_ack_spec as ⟨r, hr⟩
  simp only [hr, strip_result_type_for_legacy_peer_eq, legacyStripped, WP.spec_ok]

/-- **MH36 ∘ D02** (the doc example, upstream lines 5059–5067): stripping
`CallToolResult(CallToolResult::success(content))` removes its `"complete"` discriminator and keeps
the rest of D02's struct (`content`, `is_error: Some(false)`, no structured content, no meta). No
premise. Placement: top-level, `Specs`. -/
theorem strip_result_type_for_legacy_peer_callToolResult_success
    (content : alloc.vec.Vec model.content.ContentBlock) :
    (do
      let c ← model.CallToolResult.success content
      strip_result_type_for_legacy_peer (.CallToolResult c)) ⦃ (result : model.ServerResult) =>
      result = .CallToolResult
        { result_type := none, content, structured_content := none, is_error := some false,
          «meta» := none } ⦄ := by
  step with model.CallToolResult.success_spec as ⟨c, hc⟩
  simp only [hc, strip_result_type_for_legacy_peer_eq, legacyStripped, stripComplete,
    Proofs.Model.Task.resultTypeBytes_COMPLETE, ↓reduceIte, WP.spec_ok]

/-- **MH37 ∘ RP05** (the doc example, upstream lines 5100–5111): filling
`ListResourcesResult(ListResourcesResult::default())` gives `ttl_ms: Some(0)` and `cache_scope:
Some(Private)`, every other field as RP05 (`Some(COMPLETE)`, no meta, no cursor, no resources). No
premise. Placement: top-level, `Specs`. -/
theorem fill_missing_cache_hints_listResourcesResult_default :
    (do
      let r ← model.ListResourcesResult.Insts.CoreDefaultDefault.default
      fill_missing_cache_hints (.ListResourcesResult r)) ⦃ (result : model.ServerResult) =>
      result = .ListResourcesResult
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := some 0#u64, cache_scope := some .Private,
          resources := alloc.vec.Vec.new model.resource.Resource } ⦄ := by
  step with model.ListResourcesResult.Insts.CoreDefaultDefault.default_spec as ⟨r, hr⟩
  simp only [hr, fill_missing_cache_hints_eq, hintsFilled, Defs.ModelRest.isCacheable,
    Proofs.Model.Task.resultTypeBytes_COMPLETE, decide_true, ↓reduceIte, Option.getD_none,
    WP.spec_ok]

/-- **MH37 ∘ MH10**: filling `ListToolsResult(ListToolsResult::default())` gives `ttl_ms: Some(0)`
and `cache_scope: Some(Private)` (the server handler's compensation of MHR4, bug H58, for a
`2026-07-28` peer, `handler/server.rs` lines 315–318; `model.rs` lines 5138–5139). No premise.
Placement: top-level, `Specs`. -/
theorem fill_missing_cache_hints_listToolsResult_default :
    (do
      let r ← model.ListToolsResult.Insts.CoreDefaultDefault.default
      fill_missing_cache_hints (.ListToolsResult r)) ⦃ (result : model.ServerResult) =>
      result = .ListToolsResult
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := some 0#u64, cache_scope := some .Private,
          tools := alloc.vec.Vec.new model.tool.Tool } ⦄ := by
  step with model.ListToolsResult.Insts.CoreDefaultDefault.default_spec as ⟨r, hr⟩
  simp only [hr, fill_missing_cache_hints_eq, hintsFilled, Defs.ModelRest.isCacheable,
    Proofs.Model.Task.resultTypeBytes_COMPLETE, decide_true, ↓reduceIte, Option.getD_none,
    WP.spec_ok]

end rmcp.model.ServerResult
