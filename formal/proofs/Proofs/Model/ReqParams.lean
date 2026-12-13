/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.External.WP
public import Proofs.External.String
public import Proofs.External.Meta
public import Proofs.External.Skill
public import Proofs.External.Std
public import Proofs.Model.Skill.Verify
public import Proofs.Model.Meta.Common
public import Proofs.Model.Initialization

@[expose] public section

/-!
# Spec theorems for the request/notification parameter builders of `model.rs` (RP01–RP43)

The builders of `model.rs` (upstream lines 1769–2830) for `PaginatedRequestParams` (RP01
`with_cursor`), `ProgressNotificationParam` (RP02 `new`, RP03 `with_total`, RP04 `with_message`),
the three expansions of `paginated_result!` for `ListResourcesResult` (RP05 `Default`, RP06
`with_all_items`, RP07 `with_ttl_ms`, RP08 `with_cache_scope`), `ListResourceTemplatesResult`
(RP09–RP12) and `ListPromptsResult` (RP32–RP35), `ReadResourceRequestParams` (RP13 `new`, RP14
`with_meta`, RP15 `with_input_responses`, RP16 `with_request_state`), `ReadResourceResult` (RP17
`new`, RP18 `with_ttl_ms`, RP19 `with_cache_scope`), RP20 `SubscribeRequestParams::new`, RP21
`UnsubscribeRequestParams::new`, RP22 `ResourceUpdatedNotificationParam::new`,
`SubscriptionsListenResultMeta` (RP23 `new`, RP24 `subscription_id`, RP25 `set_subscription_id`,
RP26 `server_info`, RP27 `set_server_info`), `SubscriptionsListenResult` (RP28 `new`, RP29
`complete`), `SubscriptionsAcknowledgedNotificationParams` (RP30 `new`, RP31 `with_meta`),
`GetPromptRequestParams` (RP36–RP40), `SetLevelRequestParams` (RP41 `new`) and
`LoggingMessageNotificationParam` (RP42 `new`, RP43 `with_logger`); the failure companions, two
corollaries under "every key fits" and eleven compositions. Statements as signed off on 2026-12-04
(decision RPS1), 71 in all: the 59 top-level statements are restated in
`formal/specs/Specs/Model.lean` (section "Request/notification parameter builders (RP01–RP43)"), the
12 about intermediate functions or mentioning them (RP06, RP10, RP33 `with_all_items`, RP23 `new`
with its failure companion, RP28 `SubscriptionsListenResult::new`, the five compositions moved by
decision MHD9a, and RP32 `Default for ListPromptsResult`, called by RT02 of translation patch 24 and
moved by decision RTD7) in `formal/proofs/Proofs/Internal/Model.lean` (65 and 6 when signed off, 60
and 11 after decision MHD9a). The theorem docstrings below are the signed-off text, with the bug
numbers of decision RPS2 added (RPR4: bug H58, RPR8: bug H59, RPR10: bug H60; RPR11, bug H61, has no
Lean statement). No new definition: the statements use `Defs.Meta` and `Defs.Skill`.

Proved by unfolding the translated bodies with the external models. The builders and setters by
`simp` on their bodies (the `_fail` companions through the failing conversion). The `_meta`
functions of `SubscriptionsListenResultMeta`: the readers RP24 and RP26 through the lookup lemmas
`Proofs.External.HashMap.find_borrowStr_eq_of_takeWhile` and
`find_borrowStr_eq_fail_of_takeWhile` (RP26 through I16a, `Proofs.Model.Initialization`), the
key's byte comparison turned into string equality by `Proofs.External.Utf8.utf8_injective`; the
decoding by `Proofs.Model.Meta.decodeNumberOrString_numberOrStringDecodes` (and `String::as_str`
failing, `alloc.string.String.as_bytes_fail`, for the value companion); the writers RP23, RP25,
RP27 through `Proofs.Model.Meta.exists_encodeNumberOrString_eq_ok` and
`Proofs.Model.Meta.inserted_mapInsert`, their companions through
`Proofs.External.Meta.encodeNumberOrString_string_eq_fail`. The compositions that read back a
written key use `Proofs.Model.Meta.mapLookup_mapInsert` with `KeysFit` of the written map
(`Proofs.Model.Meta.keysFit_mapInsert`) and the round trip
`Proofs.Model.Meta.decodeNumberOrString_eq_of_encodeNumberOrString_eq`; the two frame compositions
(`subscription_id_set_server_info`, `server_info_set_subscription_id`) need no key premise, by
`Proofs.External.HashMap.find_borrowStr_mapInsert_of_ne` (inserting a fitting key with other bytes
changes neither the result nor the failure of the lookup, for any entry list). The opaque
`ExtModel.decodeImplementationOwned`, `ExtModel.encodeImplementation` and
`ExtModel.f64IntegralToI64` are never opened.

Source: "crates/rmcp/src/model.rs", upstream `7caec76`, lines 1769–2830 (per-target lines in
`formal/specs/Specs/Model.lean`, "Request/notification parameter builders (RP01–RP43)", "Source
lines"). RP23, RP25 (hunk S1), RP24 (hunk S2) and RP29 (through RP23) of translation patch 20,
with the functions `prim::request_id_to_value` and `prim::request_id_from_value` (patched lines
3793–3799; patched copy `.llbc/work/crates/rmcp/src/model.rs`); RP26 and RP27 through hunks D1 and
D2 of translation patch 17; linkage `patch-20` for RP23, RP24, RP25, RP29, `patch-17` for RP26,
RP27, `ORIGINAL` for the other 37 targets (decisions RPD1, RPD4). The per-function lines in the
theorem docstrings are upstream lines unless marked "patched". Bugs H58–H61, the recorded
behaviours RPR1–RPR3, RPR5–RPR7, RPR9, RPR12, premises and external models: see
`formal/specs/Specs/Model.lean`, "Request/notification parameter builders (RP01–RP43)".
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs.Skill (mapLookup UsizeFits)
open Defs.Meta (KeysFit StringAtFits Inserted NumberOrStringEncodes NumberOrStringDecodes)

/-! ## `PaginatedRequestParams` (RP01) -/

/-! ## Rewrite lemmas -/

namespace Proofs.Model.ReqParams

open rmcp ExtModel
open Defs.Skill (mapLookup UsizeFits)

/-- The bytes of `SUBSCRIPTION_ID_META_KEY`. -/
theorem SUBSCRIPTION_ID_META_KEY_val :
    model.SUBSCRIPTION_ID_META_KEY.val = utf8 "io.modelcontextprotocol/subscriptionId" := by
  unfold model.SUBSCRIPTION_ID_META_KEY; exact Proofs.External.Utf8.toStr_val _ _

/-- Comparing a key's bytes with those of `SUBSCRIPTION_ID_META_KEY` is comparing the strings. -/
theorem decide_utf8_eq_subscription_id_key (k : String) :
    decide (utf8 k = model.SUBSCRIPTION_ID_META_KEY.val) =
      decide (k = "io.modelcontextprotocol/subscriptionId") := by
  rw [SUBSCRIPTION_ID_META_KEY_val]
  exact decide_eq_decide.2 ⟨Proofs.External.Utf8.utf8_injective, congrArg utf8⟩

/-- The `take_while` prefix of the model of `Map::get` at `SUBSCRIPTION_ID_META_KEY`. -/
theorem takeWhile_subscription_id_key (m : model.meta.MetaObject) :
    m.entries.takeWhile (fun e => !decide (utf8 e.1 = model.SUBSCRIPTION_ID_META_KEY.val)) =
      m.entries.takeWhile
        (fun e => !decide (e.1 = "io.modelcontextprotocol/subscriptionId")) := by
  congr 1
  funext e
  rw [decide_utf8_eq_subscription_id_key]

/-- The lookup of the model of `Map::get` at `SUBSCRIPTION_ID_META_KEY` is `mapLookup`. -/
theorem find?_subscription_id_key (m : model.meta.MetaObject) :
    (m.entries.find? (fun e => decide (utf8 e.1 = model.SUBSCRIPTION_ID_META_KEY.val))).map
        Prod.snd = mapLookup m "io.modelcontextprotocol/subscriptionId" := by
  unfold mapLookup
  congr 2
  funext e
  rw [decide_utf8_eq_subscription_id_key, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]

/-- `SubscriptionsListenResultMeta::subscription_id` decodes the value under the key, when the
keys borrowed before it fit. -/
theorem subscription_id_eq_of_takeWhile (m : model.SubscriptionsListenResultMeta)
    (h : ∀ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/subscriptionId")), UsizeFits e.1) :
    model.SubscriptionsListenResultMeta.subscription_id m =
      match mapLookup m "io.modelcontextprotocol/subscriptionId" with
      | none => ok none
      | some v => decodeNumberOrString v := by
  rw [← takeWhile_subscription_id_key] at h
  simp only [model.SubscriptionsListenResultMeta.subscription_id,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMapStringValue.deref,
    serde_json.map.MapStringValue.get,
    Proofs.External.HashMap.find_borrowStr_eq_of_takeWhile _ m.entries h, bind_ok,
    find?_subscription_id_key]
  cases mapLookup m "io.modelcontextprotocol/subscriptionId" <;> rfl

/-- `SubscriptionsListenResultMeta::subscription_id` fails when a key borrowed before the match
is too long. -/
theorem subscription_id_eq_fail (m : model.SubscriptionsListenResultMeta)
    (h : ∃ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/subscriptionId")), ¬ UsizeFits e.1) :
    model.SubscriptionsListenResultMeta.subscription_id m = fail .maximumSizeExceeded := by
  obtain ⟨e, he, hbig⟩ := h
  rw [← takeWhile_subscription_id_key] at he
  simp only [model.SubscriptionsListenResultMeta.subscription_id,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMapStringValue.deref,
    serde_json.map.MapStringValue.get,
    Proofs.External.HashMap.find_borrowStr_eq_fail_of_takeWhile _ m.entries
      ⟨e, he, Nat.lt_of_not_le hbig⟩, bind_ok, bind_fail]

/-- `KeysFit` implies the `take_while` condition at any key. -/
theorem takeWhile_fits_of_keysFit (m : model.meta.MetaObject) (k : String)
    (h : Defs.Meta.KeysFit m) :
    ∀ e ∈ m.entries.takeWhile (fun e => !decide (e.1 = k)), UsizeFits e.1 :=
  fun e he => h e ((List.takeWhile_sublist _).subset he)

/-- The bytes of the two `_meta` keys differ. -/
theorem server_info_key_ne_subscription_id_key :
    utf8 "io.modelcontextprotocol/serverInfo" ≠ model.SUBSCRIPTION_ID_META_KEY.val := by
  rw [SUBSCRIPTION_ID_META_KEY_val]
  intro h
  have := Proofs.External.Utf8.utf8_injective h
  exact absurd this (by decide)

/-- The bytes of the two `_meta` keys differ (the other direction). -/
theorem subscription_id_key_ne_server_info_key :
    utf8 "io.modelcontextprotocol/subscriptionId" ≠ model.SERVER_INFO_META_KEY.val := by
  rw [Proofs.Model.Initialization.SERVER_INFO_META_KEY_val]
  intro h
  have := Proofs.External.Utf8.utf8_injective h
  exact absurd this (by decide)

/-- `set_subscription_id` inserts the encoding under the key. -/
theorem set_subscription_id_eq (m : model.SubscriptionsListenResultMeta)
    (t : model.NumberOrString) (v : serde_json.value.Value) (hv : encodeNumberOrString t = ok v) :
    model.SubscriptionsListenResultMeta.set_subscription_id m t =
      ok ⟨(mapInsert "io.modelcontextprotocol/subscriptionId" v m.entries).2⟩ := by
  simp only [model.SubscriptionsListenResultMeta.set_subscription_id,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMutMapStringValue.deref_mut,
    Proofs.Model.Meta.to_owned_eq_of_val_eq SUBSCRIPTION_ID_META_KEY_val,
    model.prim.request_id_to_value, hv,
    serde_json.map.MapStringValue.insert, bind_ok]
  rfl

/-- `SubscriptionsListenResultMeta::new` is the one-entry map. -/
theorem new_eq (t : model.NumberOrString) (v : serde_json.value.Value)
    (hv : encodeNumberOrString t = ok v) :
    model.SubscriptionsListenResultMeta.new t =
      ok ⟨[("io.modelcontextprotocol/subscriptionId", v)]⟩ := by
  simp only [model.SubscriptionsListenResultMeta.new, Proofs.Model.Meta.metaObject_new_eq,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMutMapStringValue.deref_mut,
    Proofs.Model.Meta.to_owned_eq_of_val_eq SUBSCRIPTION_ID_META_KEY_val,
    model.prim.request_id_to_value, hv,
    serde_json.map.MapStringValue.insert, bind_ok]
  rfl

/-- Reading back an encoded id from a map whose keys fit, after inserting it. -/
theorem subscription_id_mapInsert (m : model.meta.MetaObject) (h : Defs.Meta.KeysFit m)
    (t : model.NumberOrString) (ht : ∀ s, t = .String s → IsUtf8 s.data.val)
    (v : serde_json.value.Value) (hv : encodeNumberOrString t = ok v) :
    model.SubscriptionsListenResultMeta.subscription_id
        ⟨(mapInsert "io.modelcontextprotocol/subscriptionId" v m.entries).2⟩ = ok (some t) := by
  have hfit := Proofs.Model.Meta.keysFit_mapInsert m "io.modelcontextprotocol/subscriptionId" v
    (Proofs.Model.Meta.usizeFits_of_val_eq SUBSCRIPTION_ID_META_KEY_val) h
  rw [subscription_id_eq_of_takeWhile _ (takeWhile_fits_of_keysFit _ _ hfit),
    Proofs.Model.Meta.mapLookup_mapInsert]
  simp only [↓reduceIte]
  exact Proofs.Model.Meta.decodeNumberOrString_eq_of_encodeNumberOrString_eq t ht v hv

end Proofs.Model.ReqParams

open Proofs.Model.ReqParams

namespace rmcp.model.PaginatedRequestParams

/-- **Spec theorem for `rmcp::model::PaginatedRequestParams::with_cursor`** (RP01)

`self` with `cursor := cursor`, `meta` unchanged (upstream lines 1770–1773; patched 1788–1791):
`None` clears a previous cursor, `Some(c)` replaces it, any text (RPR1). No premise (the argument
is an `Option<String>`, no conversion). Placement: top-level, `Specs`. -/
@[step]
theorem with_cursor_spec (self : model.PaginatedRequestParams) (cursor : Option String) :
    with_cursor self cursor ⦃ (result : model.PaginatedRequestParams) =>
      result = { self with cursor } ⦄ := by
  simp only [with_cursor, WP.spec_ok]

end rmcp.model.PaginatedRequestParams

/-! ## `ProgressNotificationParam` (RP02–RP04) -/

namespace rmcp.model.ProgressNotificationParam

/-- **Spec theorem for `rmcp::model::ProgressNotificationParam::new`** (RP02)

Exactly the struct of upstream lines 1818–1826 (patched 1836–1844): `progress_token` and
`progress` the arguments (the `f64` moved, not inspected: `F64` is abstract, decision XD3; no
check of sign, finiteness or monotonicity, RPR2), `total`, `message` and `meta` `None`. No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (progress_token : model.ProgressToken) (progress : F64) :
    new progress_token progress ⦃ (result : model.ProgressNotificationParam) =>
      result =
        { progress_token, progress, total := none, message := none, «meta» := none } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ProgressNotificationParam::with_total`** (RP03)

`self` with `total := Some(total)`, every other field unchanged (upstream lines 1829–1832; patched
1847–1850; the `f64` moved, not inspected, decision XD3; not compared with `progress`, RPR2;
replaces a previous total, RPR5). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_total_spec (self : model.ProgressNotificationParam) (total : F64) :
    with_total self total ⦃ (result : model.ProgressNotificationParam) =>
      result = { self with total := some total } ⦄ := by
  simp only [with_total, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ProgressNotificationParam::with_message`** (RP04)

`self` with `message := Some(message.into())`, every other field unchanged (upstream lines
1835–1838; patched 1853–1856; any text, replaces a previous message, RPR5). Premise: the caller's
conversion returns `message_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_message_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ProgressNotificationParam) (message : T0) (message_string : String)
    (h_message_into : coreconvertIntoT0StringInst.into message = ok message_string) :
    with_message coreconvertIntoT0StringInst self message ⦃
      (result : model.ProgressNotificationParam) =>
      result = { self with message := some message_string } ⦄ := by
  simp only [with_message, h_message_into, bind_ok, WP.spec_ok]

/-- **RP04 failure companion**: if the caller's conversion fails with `e`, `with_message` fails
with `e` (line 1836, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_message_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ProgressNotificationParam) (message : T0) (e : Error)
    (h_message_into : coreconvertIntoT0StringInst.into message = fail e) :
    with_message coreconvertIntoT0StringInst self message = fail e := by
  simp only [with_message, h_message_into, bind_fail]

end rmcp.model.ProgressNotificationParam

/-! ## `ListResourcesResult` (RP05–RP08, `paginated_result!`) -/

namespace rmcp.model.ListResourcesResult

/-- **Spec theorem for `rmcp::model::ListResourcesResult::with_all_items`** (RP06)

Exactly the struct of the `paginated_result!` body, upstream lines 1947–1956 (expansion at lines
1982–1984; patched 1965–1974, 2000–2002): `result_type` `Some(ResultType::COMPLETE)`, `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (RPR4, bug H58), `resources` the argument unchanged
(empty allowed). No premise. Placement: intermediate (called by RP05 `Default`), `Internal`. -/
@[step]
theorem with_all_items_spec (items : alloc.vec.Vec model.resource.Resource) :
    with_all_items items ⦃ (result : model.ListResourcesResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, resources := items } ⦄ := by
  simp only [with_all_items, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListResourcesResult::default`** (RP05, `Default`)

The hand-written `Default` of the `paginated_result!` body, upstream lines 1940–1944
(`Self::with_all_items(Default::default())`; expansion at lines 1982–1984; patched 1958–1962):
`result_type` `Some(ResultType::COMPLETE)` (not `None`, RPR3), `meta`, `next_cursor`, `ttl_ms`
and `cache_scope` `None` (RPR4, bug H58), `resources` empty (`Vec::new()`). No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ListResourcesResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none,
          resources := alloc.vec.Vec.new model.resource.Resource } ⦄ := by
  simp only [default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, rmcp.model.ListResourcesResult.with_all_items,
      bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListResourcesResult::with_ttl_ms`** (RP07)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (`paginated_result!` body,
upstream lines 1959–1962; expansion at lines 1982–1984; patched 1977–1980; any `u64`, `0` included;
replaces a previous value, RPR5). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_ttl_ms_spec (self : model.ListResourcesResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ListResourcesResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ := by
  simp only [with_ttl_ms, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListResourcesResult::with_cache_scope`** (RP08)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (`paginated_result!`
body, upstream lines 1965–1968; expansion at lines 1982–1984; patched 1983–1986; replaces a previous
value, RPR5). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_cache_scope_spec (self : model.ListResourcesResult) (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ListResourcesResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ := by
  simp only [with_cache_scope, WP.spec_ok]

end rmcp.model.ListResourcesResult

/-! ## `ListResourceTemplatesResult` (RP09–RP12, `paginated_result!`) -/

namespace rmcp.model.ListResourceTemplatesResult

/-- **Spec theorem for `rmcp::model::ListResourceTemplatesResult::with_all_items`** (RP10)

Exactly the struct of the `paginated_result!` body, upstream lines 1947–1956 (expansion at lines
1991–1993; patched 1965–1974, 2009–2011): `result_type` `Some(ResultType::COMPLETE)`, `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (RPR4, bug H58), `resource_templates` the argument
unchanged (empty allowed). No premise. Placement: intermediate (called by RP09 `Default`),
`Internal`. -/
@[step]
theorem with_all_items_spec (items : alloc.vec.Vec model.resource.ResourceTemplate) :
    with_all_items items ⦃ (result : model.ListResourceTemplatesResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, resource_templates := items } ⦄ := by
  simp only [with_all_items, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListResourceTemplatesResult::default`** (RP09, `Default`)

The hand-written `Default` of the `paginated_result!` body, upstream lines 1940–1944
(`Self::with_all_items(Default::default())`; expansion at lines 1991–1993; patched 1958–1962):
`result_type` `Some(ResultType::COMPLETE)` (not `None`, RPR3), `meta`, `next_cursor`, `ttl_ms`
and `cache_scope` `None` (RPR4, bug H58), `resource_templates` empty (`Vec::new()`). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ListResourceTemplatesResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none,
          resource_templates := alloc.vec.Vec.new model.resource.ResourceTemplate } ⦄ := by
  simp only [default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      rmcp.model.ListResourceTemplatesResult.with_all_items, bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListResourceTemplatesResult::with_ttl_ms`** (RP11)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (`paginated_result!` body,
upstream lines 1959–1962; expansion at lines 1991–1993; patched 1977–1980; RPR5). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_ttl_ms_spec (self : model.ListResourceTemplatesResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ListResourceTemplatesResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ := by
  simp only [with_ttl_ms, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListResourceTemplatesResult::with_cache_scope`** (RP12)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (`paginated_result!`
body, upstream lines 1965–1968; expansion at lines 1991–1993; patched 1983–1986; RPR5). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_cache_scope_spec (self : model.ListResourceTemplatesResult)
    (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ListResourceTemplatesResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ := by
  simp only [with_cache_scope, WP.spec_ok]

end rmcp.model.ListResourceTemplatesResult

/-! ## `ReadResourceRequestParams` (RP13–RP16) -/

namespace rmcp.model.ReadResourceRequestParams

/-- **Spec theorem for `rmcp::model::ReadResourceRequestParams::new`** (RP13)

Exactly the struct of upstream lines 2018–2025 (patched 2036–2043): `uri` the result of the
caller's `Into<String>` conversion (line 2021; any text, not checked to be a URI, RPR6), `meta`,
`input_responses` and `request_state` `None`. Premise: the caller's conversion returns
`uri_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.ReadResourceRequestParams) =>
      result =
        { «meta» := none, uri := uri_string, input_responses := none,
          request_state := none } ⦄ := by
  simp only [new, h_uri_into, bind_ok, WP.spec_ok]

/-- **RP13 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 2021, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e := by
  simp only [new, h_uri_into, bind_fail]

/-- **Spec theorem for `rmcp::model::ReadResourceRequestParams::with_meta`** (RP14)

`self` with `meta := Some(meta)`, every other field unchanged (upstream lines 2028–2031; patched
2046–2049): a previous meta is replaced as a whole, not merged; the setter cannot clear it
(RPR5). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.ReadResourceRequestParams)
    («meta» : model.meta.RequestMetaObject) :
    with_meta self «meta» ⦃ (result : model.ReadResourceRequestParams) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ReadResourceRequestParams::with_input_responses`** (RP15)

`self` with `input_responses := Some(input_responses)`, every other field unchanged (upstream
lines 2034–2037; patched 2052–2055; any map, `request_state` neither required nor touched,
RPR5). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_input_responses_spec (self : model.ReadResourceRequestParams)
    (input_responses :
      alloc.collections.btree.map.BTreeMap String serde_json.value.Value alloc.alloc.Global) :
    with_input_responses self input_responses ⦃ (result : model.ReadResourceRequestParams) =>
      result = { self with input_responses := some input_responses } ⦄ := by
  simp only [with_input_responses, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ReadResourceRequestParams::with_request_state`** (RP16)

`self` with `request_state := Some(request_state.into())`, every other field unchanged (upstream
lines 2040–2043; patched 2058–2061; any text, `input_responses` neither required nor touched,
RPR5). Premise: the caller's conversion returns `request_state_string` (caller code). Placement:
top-level, `Specs`. -/
@[step]
theorem with_request_state_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ReadResourceRequestParams) (request_state : T0) (request_state_string : String)
    (h_request_state_into :
      coreconvertIntoT0StringInst.into request_state = ok request_state_string) :
    with_request_state coreconvertIntoT0StringInst self request_state ⦃
      (result : model.ReadResourceRequestParams) =>
      result = { self with request_state := some request_state_string } ⦄ := by
  simp only [with_request_state, h_request_state_into, bind_ok, WP.spec_ok]

/-- **RP16 failure companion**: if the caller's conversion fails with `e`, `with_request_state`
fails with `e` (line 2041, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_request_state_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ReadResourceRequestParams) (request_state : T0) (e : Error)
    (h_request_state_into : coreconvertIntoT0StringInst.into request_state = fail e) :
    with_request_state coreconvertIntoT0StringInst self request_state = fail e := by
  simp only [with_request_state, h_request_state_into, bind_fail]

end rmcp.model.ReadResourceRequestParams

/-! ## `ReadResourceResult` (RP17–RP19) -/

namespace rmcp.model.ReadResourceResult

/-- **Spec theorem for `rmcp::model::ReadResourceResult::new`** (RP17)

Exactly the struct of upstream lines 2099–2107 (patched 2117–2125): `result_type`
`Some(ResultType::COMPLETE)`, `ttl_ms` and `cache_scope` `None` (RPR4, bug H58), `contents` the
argument unchanged (empty allowed), `meta` `None`. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (contents : alloc.vec.Vec model.resource.ResourceContents) :
    new contents ⦃ (result : model.ReadResourceResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, ttl_ms := none, cache_scope := none,
          contents, «meta» := none } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ReadResourceResult::with_ttl_ms`** (RP18)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (upstream lines 2110–2113;
patched 2128–2131; any `u64`; replaces a previous value, RPR5). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem with_ttl_ms_spec (self : model.ReadResourceResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ReadResourceResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ := by
  simp only [with_ttl_ms, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ReadResourceResult::with_cache_scope`** (RP19)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (upstream lines
2116–2119; patched 2134–2137; replaces a previous value, RPR5). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem with_cache_scope_spec (self : model.ReadResourceResult) (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ReadResourceResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ := by
  simp only [with_cache_scope, WP.spec_ok]

end rmcp.model.ReadResourceResult

/-! ## `SubscribeRequestParams`, `UnsubscribeRequestParams`, `ResourceUpdatedNotificationParam`
(RP20–RP22) -/

namespace rmcp.model.SubscribeRequestParams

/-- **Spec theorem for `rmcp::model::SubscribeRequestParams::new`** (RP20)

Exactly the struct of upstream lines 2146–2151 (patched 2164–2169): `meta` `None`, `uri` the
result of the caller's `Into<String>` conversion (line 2149; any text, RPR6). Premise: the
caller's conversion returns `uri_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.SubscribeRequestParams) =>
      result = { «meta» := none, uri := uri_string } ⦄ := by
  simp only [new, h_uri_into, bind_ok, WP.spec_ok]

/-- **RP20 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 2149, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e := by
  simp only [new, h_uri_into, bind_fail]

end rmcp.model.SubscribeRequestParams

namespace rmcp.model.UnsubscribeRequestParams

/-- **Spec theorem for `rmcp::model::UnsubscribeRequestParams::new`** (RP21)

Exactly the struct of upstream lines 2185–2190 (patched 2203–2208): `meta` `None`, `uri` the
result of the caller's `Into<String>` conversion (line 2188; any text, RPR6). Premise: the
caller's conversion returns `uri_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.UnsubscribeRequestParams) =>
      result = { «meta» := none, uri := uri_string } ⦄ := by
  simp only [new, h_uri_into, bind_ok, WP.spec_ok]

/-- **RP21 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 2188, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e := by
  simp only [new, h_uri_into, bind_fail]

end rmcp.model.UnsubscribeRequestParams

namespace rmcp.model.ResourceUpdatedNotificationParam

/-- **Spec theorem for `rmcp::model::ResourceUpdatedNotificationParam::new`** (RP22)

Exactly the struct of upstream lines 2223–2228 (patched 2241–2246): `uri` the result of the
caller's `Into<String>` conversion (line 2225; any text, RPR6), `meta` `None`. Premise: the
caller's conversion returns `uri_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.ResourceUpdatedNotificationParam) =>
      result = { uri := uri_string, «meta» := none } ⦄ := by
  simp only [new, h_uri_into, bind_ok, WP.spec_ok]

/-- **RP22 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 2225, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e := by
  simp only [new, h_uri_into, bind_fail]

end rmcp.model.ResourceUpdatedNotificationParam

/-! ## `SubscriptionsListenResultMeta` (RP23–RP27) -/

namespace rmcp.model.SubscriptionsListenResultMeta

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResultMeta::new`** (RP23, patch 20)

The map with exactly one entry, the key `"io.modelcontextprotocol/subscriptionId"`
(`SUBSCRIPTION_ID_META_KEY`, upstream line 2473) ↦ the JSON value `v` of `subscription_id`
(`NumberOrStringEncodes`: a number as the integer, a string as the JSON string with its bytes;
`into_json_value`, lines 314–319) (upstream lines 2483–2490: `MetaObject::new()`, then
`meta.insert(KEY.to_owned(), subscription_id.into_json_value())`; patched 2524–2533, hunk S1,
the same expression in `prim::request_id_to_value`, patched 3793–3795; RPR7). No server
information. Premise (U): a string id's `Arc<str>` has UTF-8 bytes (exact; every Rust `str` is);
`new_fail` is the other case. Placement: intermediate (called by RP29 `complete`), `Internal`
(patch-20). -/
@[step]
theorem new_spec (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    new subscription_id ⦃ (result : model.SubscriptionsListenResultMeta) =>
      ∃ v, NumberOrStringEncodes subscription_id v ∧
        result.entries = [("io.modelcontextprotocol/subscriptionId", v)] ⦄ := by
  obtain ⟨v, hv, hvenc⟩ := Proofs.Model.Meta.exists_encodeNumberOrString_eq_ok subscription_id h_id
  rw [new_eq subscription_id v hv, WP.spec_ok]
  exact ⟨v, hvenc, rfl⟩

/-- **RP23 failure companion (Lean only)**: if `subscription_id` is `String(s)` and the bytes of
`s` are not UTF-8 (not (U)), `new` fails with `undef` (the `str::to_owned` model in the encoding,
line 2487; patched `prim::request_id_to_value`, `ExtModel.encodeNumberOrString`). No Rust `str`
is like that. With `new_spec` this covers every input. Placement: `Internal` (patch-20). -/
theorem new_fail (subscription_id : model.NumberOrString) (s : alloc.rcs.arc.Arc Str)
    (h_string : subscription_id = .String s) (h_bad : ¬ ExtModel.IsUtf8 s.data.val) :
    new subscription_id = fail .undef := by
  subst h_string
  simp only [new, Proofs.Model.Meta.metaObject_new_eq,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMutMapStringValue.deref_mut,
    Proofs.Model.Meta.to_owned_eq_of_val_eq SUBSCRIPTION_ID_META_KEY_val,
    model.prim.request_id_to_value, Proofs.External.Meta.encodeNumberOrString_string_eq_fail s
      h_bad,
      bind_ok, bind_fail]
  rfl

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResultMeta::subscription_id`** (RP24,
patch 20)

`None` if the map has no key `"io.modelcontextprotocol/subscriptionId"`; otherwise the decoding of
the stored value `v` as a `RequestId` (`NumberOrStringDecodes v result`: an `i64` from a `PosInt` up
to `i64::MAX` or a `NegInt`, the opaque `ExtModel.f64IntegralToI64` of a float, a `String` from a
JSON string, `None` for any other value) (upstream lines 2493–2497:
`self.0.get(KEY).and_then(|value| RequestId::deserialize(value).ok())`; `model.rs` lines 361–397;
patched 2539–2543, hunk S2, the closure body in `prim::request_id_from_value`, patched 3797–3799).
An absent key and a value that does not decode both give `None` (RPR8, bug H59). Premises (K),
reached keys fit (every key that the lookup borrows before the first key equal to the literal has at
most `usize::MAX` UTF-8 bytes; the `takeWhile` order is the entry-list order of the Lean model
`ExtModel.HashMap.find`, with no meaning in Rust, where `Map::get` is a `BTreeMap` search), and (V),
a JSON string found under the key has at most `usize::MAX` bytes (`String::as_str` in the decoding).
Both are Lean-only size conditions met by every Rust value, and together exactly the success
condition: `subscription_id_fail_key` and `subscription_id_fail_value` are the other cases,
`subscription_id_spec_of_keys_fit` restates this under "every key fits". Placement: top-level,
`Specs` (patch-20). -/
@[step]
theorem subscription_id_spec (self : model.SubscriptionsListenResultMeta)
    (h_keys : ∀ e ∈ self.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/subscriptionId")), UsizeFits e.1)
    (h_value : StringAtFits self "io.modelcontextprotocol/subscriptionId") :
    subscription_id self ⦃ (result : Option model.NumberOrString) =>
      match mapLookup self "io.modelcontextprotocol/subscriptionId" with
      | none => result = none
      | some v => NumberOrStringDecodes v result ⦄ := by
  rw [subscription_id_eq_of_takeWhile self h_keys]
  cases hl : mapLookup self "io.modelcontextprotocol/subscriptionId" with
  | none => exact (WP.spec_ok _).2 rfl
  | some v =>
    exact Proofs.Model.Meta.decodeNumberOrString_numberOrStringDecodes v
      (fun s hs => h_value s (hl.trans (congrArg some hs)))

/-- **RP24 failure companion, key (Lean only)**: if a key that the lookup borrows before the first
key equal to `"io.modelcontextprotocol/subscriptionId"` has more than `usize::MAX` UTF-8 bytes
(not (K)), `subscription_id` fails with `maximumSizeExceeded` (the `Borrow<str>` model of `String`
on that key, in `self.0.get(KEY)`, upstream line 2495; patched line 2541). The first fallible
step in Rust order. The `takeWhile` order is the entry-list order of the Lean model, with no
meaning in Rust; no Rust `String` exceeds `usize::MAX` bytes. Placement: top-level, `Specs`
(patch-20). -/
theorem subscription_id_fail_key (self : model.SubscriptionsListenResultMeta)
    (h_big : ∃ e ∈ self.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/subscriptionId")), ¬ UsizeFits e.1) :
    subscription_id self = fail .maximumSizeExceeded := by
  exact subscription_id_eq_fail self h_big

/-- **RP24 failure companion, value (Lean only)**: if the lookup succeeds ((K)) and finds a JSON
string `s` of more than `usize::MAX` UTF-8 bytes under `"io.modelcontextprotocol/subscriptionId"`
(not (V)), `subscription_id` fails with `maximumSizeExceeded` (`String::as_str` in
`RequestId::deserialize(value)`, upstream line 2496; patched `prim::request_id_from_value`,
`ExtModel.decodeNumberOrString`). No Rust `String` is that long. With `subscription_id_spec` and
`subscription_id_fail_key` this covers every input. Placement: top-level, `Specs` (patch-20). -/
theorem subscription_id_fail_value (self : model.SubscriptionsListenResultMeta)
    (h_keys : ∀ e ∈ self.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/subscriptionId")), UsizeFits e.1)
    (s : String)
    (h_lookup : mapLookup self "io.modelcontextprotocol/subscriptionId" = some (.String s))
    (h_big : ¬ UsizeFits s) :
    subscription_id self = fail .maximumSizeExceeded := by
  rw [subscription_id_eq_of_takeWhile self h_keys, h_lookup]
  simp only [ExtModel.decodeNumberOrString, alloc.string.String.as_str,
    alloc.string.String.as_bytes_fail s (Nat.lt_of_not_le h_big)]
  exact bind_tc_fail _ _

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResultMeta::set_subscription_id`** (RP25,
patch 20)

`self` with the key `"io.modelcontextprotocol/subscriptionId"` set to the JSON value `v` of
`subscription_id` (`NumberOrStringEncodes`), an earlier value replaced, every other key
unchanged, sorted if `self` was (`Inserted`) (upstream lines 2500–2505:
`self.0.insert(KEY.to_owned(), subscription_id.into_json_value())`; patched 2546–2552, hunk S1;
RPR7). `Inserted` determines the entries for a sorted map (every Rust `BTreeMap`); the entry
order of an unsorted map, which exists only in Lean, is not stated. Premise (U), exact;
`set_subscription_id_fail` is the other case. Placement: top-level, `Specs` (patch-20). -/
@[step]
theorem set_subscription_id_spec (self : model.SubscriptionsListenResultMeta)
    (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    set_subscription_id self subscription_id ⦃ (result : model.SubscriptionsListenResultMeta) =>
      ∃ v, NumberOrStringEncodes subscription_id v ∧
        Inserted self "io.modelcontextprotocol/subscriptionId" v result ⦄ := by
  obtain ⟨v, hv, hvenc⟩ := Proofs.Model.Meta.exists_encodeNumberOrString_eq_ok subscription_id h_id
  rw [set_subscription_id_eq self subscription_id v hv, WP.spec_ok]
  exact ⟨v, hvenc, Proofs.Model.Meta.inserted_mapInsert _ _ _⟩

/-- **RP25 failure companion (Lean only)**: if `subscription_id` is `String(s)` and the bytes of
`s` are not UTF-8 (not (U)), `set_subscription_id` fails with `undef` (line 2503; patched
`prim::request_id_to_value`). No Rust `str` is like that. With `set_subscription_id_spec` this
covers every input. Placement: top-level, `Specs` (patch-20). -/
theorem set_subscription_id_fail (self : model.SubscriptionsListenResultMeta)
    (subscription_id : model.NumberOrString) (s : alloc.rcs.arc.Arc Str)
    (h_string : subscription_id = .String s) (h_bad : ¬ ExtModel.IsUtf8 s.data.val) :
    set_subscription_id self subscription_id = fail .undef := by
  subst h_string
  simp only [set_subscription_id,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMutMapStringValue.deref_mut,
    Proofs.Model.Meta.to_owned_eq_of_val_eq SUBSCRIPTION_ID_META_KEY_val,
    model.prim.request_id_to_value, Proofs.External.Meta.encodeNumberOrString_string_eq_fail s
      h_bad,
      bind_ok, bind_fail]
  rfl

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResultMeta::server_info`** (RP26,
patch 17)

`None` if the map has no key `"io.modelcontextprotocol/serverInfo"`; otherwise the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (upstream lines
2508–2510, `server_info_from_meta(&self.0)`, I16a, lines 1497–1500; patched 2555–2557, through
hunk D1 of patch 17). A value that does not decode also gives `None` (RPR9, as IR5). Premise (K),
reached keys fit, as I16a (the `takeWhile` order is the entry-list order of the Lean model, with
no meaning in Rust; met by every Rust map); exactly the success condition: `server_info_fail` is
the other case, `server_info_spec_of_keys_fit` restates this under "every key fits". Placement:
top-level, `Specs` (patch-17). -/
@[step]
theorem server_info_spec (self : model.SubscriptionsListenResultMeta)
    (h_keys : ∀ e ∈ self.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), UsizeFits e.1) :
    server_info self ⦃ (result : Option model.Implementation) =>
      result =
        (mapLookup self "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ := by
  rw [server_info, Proofs.Model.Initialization.server_info_from_meta_eq_of_takeWhile self h_keys,
    WP.spec_ok]

/-- **RP26 failure companion (Lean only)**: if a key that the lookup borrows before the first key
equal to `"io.modelcontextprotocol/serverInfo"` has more than `usize::MAX` UTF-8 bytes (not (K)),
`server_info` fails with `maximumSizeExceeded` (through `server_info_from_meta`, I16a, upstream
line 1498). The `takeWhile` order is the entry-list order of the Lean model, with no meaning in
Rust; no Rust `String` exceeds `usize::MAX` bytes. With `server_info_spec` this covers every
input. Placement: top-level, `Specs` (patch-17). -/
theorem server_info_fail (self : model.SubscriptionsListenResultMeta)
    (h_big : ∃ e ∈ self.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), ¬ UsizeFits e.1) :
    server_info self = fail .maximumSizeExceeded := by
  rw [server_info]
  exact Proofs.Model.Initialization.server_info_from_meta_eq_fail self h_big

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResultMeta::set_server_info`** (RP27,
patch 17)

`self` with the key `"io.modelcontextprotocol/serverInfo"` set to the opaque outcome
`ExtModel.encodeImplementation server_info`, unopened, an earlier value replaced, every other key
(the subscription id included) unchanged, sorted if `self` was (`Inserted`) (upstream lines
2513–2515, `set_server_info_on_meta(&mut self.0, server_info)`, I17a, lines 1502–1506; patched
2560–2562, through hunk D2 of patch 17; RPR9). `Inserted` determines the entries for a sorted map
(every Rust `BTreeMap`); the entry order of an unsorted map, which exists only in Lean, is not
stated. No premise. Placement: top-level, `Specs` (patch-17). -/
@[step]
theorem set_server_info_spec (self : model.SubscriptionsListenResultMeta)
    (server_info : model.Implementation) :
    set_server_info self server_info ⦃ (result : model.SubscriptionsListenResultMeta) =>
      Inserted self "io.modelcontextprotocol/serverInfo"
        (ExtModel.encodeImplementation server_info) result ⦄ := by
  rw [set_server_info, Proofs.Model.Initialization.set_server_info_on_meta_eq, bind_ok,
    WP.spec_ok]
  exact Proofs.Model.Meta.inserted_mapInsert _ _ _

end rmcp.model.SubscriptionsListenResultMeta

/-! ## `SubscriptionsListenResult` (RP28, RP29) -/

namespace rmcp.model.SubscriptionsListenResult

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResult::new`** (RP28)

Exactly the struct of upstream lines 2583–2588 (patched 2630–2635): `result_type`
`ResultType::COMPLETE` (not an `Option` in this type), `meta` the argument unchanged (no check that
it holds a decodable subscription id, RPR10, bug H60). No premise. Placement: intermediate (called
by RP29 `complete`), `Internal`. -/
@[step]
theorem new_spec («meta» : model.SubscriptionsListenResultMeta) :
    new «meta» ⦃ (result : model.SubscriptionsListenResult) =>
      result = { result_type := model.ResultType.COMPLETE, «meta» } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResult::complete`** (RP29, patch 20)

`result_type` `ResultType::COMPLETE` and a `meta` with exactly one entry,
`"io.modelcontextprotocol/subscriptionId"` ↦ the JSON value `v` of `subscription_id`
(`NumberOrStringEncodes`), no server information (RPR10, bug H60) (upstream lines 2591–2593:
`Self::new(SubscriptionsListenResultMeta::new(subscription_id))`, RP28 ∘ RP23; patched
2638–2640, reaching hunk S1 through RP23). The two fields determine the result. Premise (U),
exact; `complete_fail` is the other case. Placement: top-level, `Specs` (patch-20). -/
@[step]
theorem complete_spec (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    complete subscription_id ⦃ (result : model.SubscriptionsListenResult) =>
      result.result_type = model.ResultType.COMPLETE ∧
      ∃ v, NumberOrStringEncodes subscription_id v ∧
        result.«meta».entries = [("io.modelcontextprotocol/subscriptionId", v)] ⦄ := by
  obtain ⟨v, hv, hvenc⟩ := Proofs.Model.Meta.exists_encodeNumberOrString_eq_ok subscription_id h_id
  rw [complete, new_eq subscription_id v hv, bind_ok, new, WP.spec_ok]
  exact ⟨rfl, v, hvenc, rfl⟩

/-- **RP29 failure companion (Lean only)**: if `subscription_id` is `String(s)` and the bytes of
`s` are not UTF-8 (not (U)), `complete` fails with `undef` (through RP23, line 2487; patched
`prim::request_id_to_value`). No Rust `str` is like that. With `complete_spec` this covers every
input. Placement: top-level, `Specs` (patch-20). -/
theorem complete_fail (subscription_id : model.NumberOrString) (s : alloc.rcs.arc.Arc Str)
    (h_string : subscription_id = .String s) (h_bad : ¬ ExtModel.IsUtf8 s.data.val) :
    complete subscription_id = fail .undef := by
  rw [complete,
    rmcp.model.SubscriptionsListenResultMeta.new_fail subscription_id s h_string h_bad, bind_fail]

end rmcp.model.SubscriptionsListenResult

/-! ## `SubscriptionsAcknowledgedNotificationParams` (RP30, RP31) -/

namespace rmcp.model.SubscriptionsAcknowledgedNotificationParams

/-- **Spec theorem for `rmcp::model::SubscriptionsAcknowledgedNotificationParams::new`** (RP30)

Exactly the struct of upstream lines 2614–2619 (patched 2661–2666): `meta` `None`,
`notifications` the argument unchanged (any filter; not checked against a requested one). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (notifications : model.SubscriptionFilter) :
    new notifications ⦃ (result : model.SubscriptionsAcknowledgedNotificationParams) =>
      result = { «meta» := none, notifications } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::SubscriptionsAcknowledgedNotificationParams::with_meta`**
(RP31)

`self` with `meta := Some(meta)`, `notifications` unchanged (upstream lines 2622–2625; patched
2669–2672; a previous meta replaced as a whole, RPR5). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem with_meta_spec (self : model.SubscriptionsAcknowledgedNotificationParams)
    («meta» : model.meta.NotificationMetaObject) :
    with_meta self «meta» ⦃ (result : model.SubscriptionsAcknowledgedNotificationParams) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

end rmcp.model.SubscriptionsAcknowledgedNotificationParams

/-! ## `ListPromptsResult` (RP32–RP35, `paginated_result!`) -/

namespace rmcp.model.ListPromptsResult

/-- **Spec theorem for `rmcp::model::ListPromptsResult::with_all_items`** (RP33)

Exactly the struct of the `paginated_result!` body, upstream lines 1947–1956 (expansion at lines
2643–2645; patched 1965–1974, 2690–2692): `result_type` `Some(ResultType::COMPLETE)`, `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (RPR4, bug H58), `prompts` the argument unchanged
(empty allowed). No premise. Placement: intermediate (called by RP32 `Default`), `Internal`. -/
@[step]
theorem with_all_items_spec (items : alloc.vec.Vec model.prompt.Prompt) :
    with_all_items items ⦃ (result : model.ListPromptsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, prompts := items } ⦄ := by
  simp only [with_all_items, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListPromptsResult::default`** (RP32, `Default`)

The hand-written `Default` of the `paginated_result!` body, upstream lines 1940–1944
(`Self::with_all_items(Default::default())`; expansion at lines 2643–2645; patched 1958–1962):
`result_type` `Some(ResultType::COMPLETE)` (not `None`, RPR3), `meta`, `next_cursor`, `ttl_ms`
and `cache_scope` `None` (RPR4, bug H58), `prompts` empty (`Vec::new()`). No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ListPromptsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none,
          prompts := alloc.vec.Vec.new model.prompt.Prompt } ⦄ := by
  simp only [default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, rmcp.model.ListPromptsResult.with_all_items,
      bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListPromptsResult::with_ttl_ms`** (RP34)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (`paginated_result!` body,
upstream lines 1959–1962; expansion at lines 2643–2645; patched 1977–1980; RPR5). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_ttl_ms_spec (self : model.ListPromptsResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ListPromptsResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ := by
  simp only [with_ttl_ms, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ListPromptsResult::with_cache_scope`** (RP35)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (`paginated_result!`
body, upstream lines 1965–1968; expansion at lines 2643–2645; patched 1983–1986; RPR5). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem with_cache_scope_spec (self : model.ListPromptsResult) (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ListPromptsResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ := by
  simp only [with_cache_scope, WP.spec_ok]

end rmcp.model.ListPromptsResult

/-! ## `GetPromptRequestParams` (RP36–RP40) -/

namespace rmcp.model.GetPromptRequestParams

/-- **Spec theorem for `rmcp::model::GetPromptRequestParams::new`** (RP36)

Exactly the struct of upstream lines 2671–2679 (patched 2718–2726): `name` the result of the
caller's `Into<String>` conversion (line 2674; any text, the empty name included, not checked
against any prompt list, RPR6), `meta`, `arguments`, `input_responses` and `request_state` `None`.
Premise: the caller's conversion returns `name_string` (caller code). Placement: top-level,
`Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (name_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst «name» ⦃ (result : model.GetPromptRequestParams) =>
      result =
        { «meta» := none, «name» := name_string, arguments := none, input_responses := none,
          request_state := none } ⦄ := by
  simp only [new, h_name_into, bind_ok, WP.spec_ok]

/-- **RP36 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 2674, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst «name» = fail e := by
  simp only [new, h_name_into, bind_fail]

/-- **Spec theorem for `rmcp::model::GetPromptRequestParams::with_arguments`** (RP37)

`self` with `arguments := Some(arguments)`, every other field unchanged (upstream lines
2682–2685; patched 2729–2732; any map, an empty one gives `Some({})`; replaces a previous value,
RPR5). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_arguments_spec (self : model.GetPromptRequestParams)
    (arguments : serde_json.map.Map String serde_json.value.Value) :
    with_arguments self arguments ⦃ (result : model.GetPromptRequestParams) =>
      result = { self with arguments := some arguments } ⦄ := by
  simp only [with_arguments, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::GetPromptRequestParams::with_meta`** (RP38)

`self` with `meta := Some(meta)`, every other field unchanged (upstream lines 2688–2691; patched
2735–2738; a previous meta replaced as a whole; cannot clear it, RPR5). No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem with_meta_spec (self : model.GetPromptRequestParams)
    («meta» : model.meta.RequestMetaObject) :
    with_meta self «meta» ⦃ (result : model.GetPromptRequestParams) =>
      result = { self with «meta» := some «meta» } ⦄ := by
  simp only [with_meta, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::GetPromptRequestParams::with_input_responses`** (RP39)

`self` with `input_responses := Some(input_responses)`, every other field unchanged (upstream
lines 2694–2697; patched 2741–2744; any map, `request_state` neither required nor touched,
RPR5). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_input_responses_spec (self : model.GetPromptRequestParams)
    (input_responses :
      alloc.collections.btree.map.BTreeMap String serde_json.value.Value alloc.alloc.Global) :
    with_input_responses self input_responses ⦃ (result : model.GetPromptRequestParams) =>
      result = { self with input_responses := some input_responses } ⦄ := by
  simp only [with_input_responses, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::GetPromptRequestParams::with_request_state`** (RP40)

`self` with `request_state := Some(request_state.into())`, every other field unchanged (upstream
lines 2700–2703; patched 2747–2750; any text, `input_responses` neither required nor touched,
RPR5). Premise: the caller's conversion returns `request_state_string` (caller code). Placement:
top-level, `Specs`. -/
@[step]
theorem with_request_state_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.GetPromptRequestParams) (request_state : T0) (request_state_string : String)
    (h_request_state_into :
      coreconvertIntoT0StringInst.into request_state = ok request_state_string) :
    with_request_state coreconvertIntoT0StringInst self request_state ⦃
      (result : model.GetPromptRequestParams) =>
      result = { self with request_state := some request_state_string } ⦄ := by
  simp only [with_request_state, h_request_state_into, bind_ok, WP.spec_ok]

/-- **RP40 failure companion**: if the caller's conversion fails with `e`, `with_request_state`
fails with `e` (line 2701, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_request_state_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.GetPromptRequestParams) (request_state : T0) (e : Error)
    (h_request_state_into : coreconvertIntoT0StringInst.into request_state = fail e) :
    with_request_state coreconvertIntoT0StringInst self request_state = fail e := by
  simp only [with_request_state, h_request_state_into, bind_fail]

end rmcp.model.GetPromptRequestParams

/-! ## `SetLevelRequestParams`, `LoggingMessageNotificationParam` (RP41–RP43) -/

namespace rmcp.model.SetLevelRequestParams

/-- **Spec theorem for `rmcp::model::SetLevelRequestParams::new`** (RP41)

Exactly the struct of upstream lines 2770–2772 (patched 2817–2819): `meta` `None`, `level` the
argument (any of the eight levels, RPR12). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (level : model.LoggingLevel) :
    new level ⦃ (result : model.SetLevelRequestParams) =>
      result = { «meta» := none, level } ⦄ := by
  simp only [new, WP.spec_ok]

end rmcp.model.SetLevelRequestParams

namespace rmcp.model.LoggingMessageNotificationParam

/-- **Spec theorem for `rmcp::model::LoggingMessageNotificationParam::new`** (RP42)

Exactly the struct of upstream lines 2815–2822 (patched 2862–2869): `level` and `data` the
arguments unchanged (any `Value`, `null` included), `logger` and `meta` `None` (RPR12). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (level : model.LoggingLevel) (data : serde_json.value.Value) :
    new level data ⦃ (result : model.LoggingMessageNotificationParam) =>
      result = { level, logger := none, data, «meta» := none } ⦄ := by
  simp only [new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::LoggingMessageNotificationParam::with_logger`** (RP43)

`self` with `logger := Some(logger.into())`, every other field unchanged (upstream lines
2825–2828; patched 2872–2875; any text, replaces a previous logger, RPR12). Premise: the caller's
conversion returns `logger_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_logger_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.LoggingMessageNotificationParam) (logger : T0) (logger_string : String)
    (h_logger_into : coreconvertIntoT0StringInst.into logger = ok logger_string) :
    with_logger coreconvertIntoT0StringInst self logger ⦃
      (result : model.LoggingMessageNotificationParam) =>
      result = { self with logger := some logger_string } ⦄ := by
  simp only [with_logger, h_logger_into, bind_ok, WP.spec_ok]

/-- **RP43 failure companion**: if the caller's conversion fails with `e`, `with_logger` fails
with `e` (line 2826, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_logger_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.LoggingMessageNotificationParam) (logger : T0) (e : Error)
    (h_logger_into : coreconvertIntoT0StringInst.into logger = fail e) :
    with_logger coreconvertIntoT0StringInst self logger = fail e := by
  simp only [with_logger, h_logger_into, bind_fail]

end rmcp.model.LoggingMessageNotificationParam

/-! ## Corollaries and compositions -/

namespace rmcp.model.SubscriptionsListenResultMeta

/-- **RP24 under "every key fits"**: when every key of `self` has at most `usize::MAX` UTF-8 bytes
(`KeysFit`, met by every Rust map) and (V) holds, `subscription_id` returns `None` if the key
`"io.modelcontextprotocol/subscriptionId"` is absent, and otherwise the `RequestId` decoding of
the stored value (upstream lines 2493–2497; patched through hunk S2; RPR8, bug H59). A corollary of
`subscription_id_spec`: `KeysFit` implies (K) (the `takeWhile` entries are entries of the map).
Placement: top-level, `Specs` (patch-20). -/
theorem subscription_id_spec_of_keys_fit (self : model.SubscriptionsListenResultMeta)
    (h_keys : KeysFit self)
    (h_value : StringAtFits self "io.modelcontextprotocol/subscriptionId") :
    subscription_id self ⦃ (result : Option model.NumberOrString) =>
      match mapLookup self "io.modelcontextprotocol/subscriptionId" with
      | none => result = none
      | some v => NumberOrStringDecodes v result ⦄ := by
  exact subscription_id_spec self
    (takeWhile_fits_of_keysFit self _ h_keys) h_value

/-- **RP26 under "every key fits"**: when every key of `self` has at most `usize::MAX` UTF-8 bytes
(`KeysFit`), `server_info` returns `None` if the key `"io.modelcontextprotocol/serverInfo"` is
absent, and otherwise the opaque outcome `ExtModel.decodeImplementationOwned v` of the stored
value, unopened (upstream lines 2508–2510, 1497–1500; RPR9). A corollary of `server_info_spec`.
Placement: top-level, `Specs` (patch-17). -/
theorem server_info_spec_of_keys_fit (self : model.SubscriptionsListenResultMeta)
    (h_keys : KeysFit self) :
    server_info self ⦃ (result : Option model.Implementation) =>
      result =
        (mapLookup self "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ := by
  exact server_info_spec self
    (takeWhile_fits_of_keysFit self _ h_keys)

end rmcp.model.SubscriptionsListenResultMeta

namespace rmcp.model.ListResourcesResult

/-- **RP05 = RP06 applied to the empty vector**: `ListResourcesResult::default()` is
`with_all_items(Vec::new())`, as computations (`paginated_result!` body, lines 1940–1944; RPR3: not
the field-wise derived default, `result_type` is `Some(COMPLETE)`). No premise. Placement:
top-level, `Specs`. -/
theorem default_eq_with_all_items :
    Insts.CoreDefaultDefault.default =
      with_all_items (alloc.vec.Vec.new model.resource.Resource) := by
  simp only [Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]

end rmcp.model.ListResourcesResult

namespace rmcp.model.ListResourceTemplatesResult

/-- **RP09 = RP10 applied to the empty vector**: `ListResourceTemplatesResult::default()` is
`with_all_items(Vec::new())`, as computations (`paginated_result!` body, lines 1940–1944; RPR3). No
premise. Placement: top-level, `Specs`. -/
theorem default_eq_with_all_items :
    Insts.CoreDefaultDefault.default =
      with_all_items (alloc.vec.Vec.new model.resource.ResourceTemplate) := by
  simp only [Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]

end rmcp.model.ListResourceTemplatesResult

namespace rmcp.model.ListPromptsResult

/-- **RP32 = RP33 applied to the empty vector**: `ListPromptsResult::default()` is
`with_all_items(Vec::new())`, as computations (`paginated_result!` body, lines 1940–1944; RPR3). No
premise. Placement: top-level, `Specs`. -/
theorem default_eq_with_all_items :
    Insts.CoreDefaultDefault.default = with_all_items (alloc.vec.Vec.new model.prompt.Prompt) := by
  simp only [Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]

end rmcp.model.ListPromptsResult

namespace rmcp.model.SubscriptionsListenResult

/-- **RP29 = RP28 ∘ RP23**: `complete(id)` is `new(SubscriptionsListenResultMeta::new(id))`, as
computations, for every id (upstream lines 2591–2593; also when the encoding fails, both sides
then fail alike; RPR10, bug H60). No premise. Placement: top-level, `Specs` (patch-20). -/
theorem complete_eq_new (subscription_id : model.NumberOrString) :
    complete subscription_id =
      (do
        let m ← model.SubscriptionsListenResultMeta.new subscription_id
        new m) := by
  rfl

/-- **RP24 ∘ RP29**: the subscription id of `complete(id)` reads back as `Some(id)` (upstream lines
2591–2593, 2483–2490, 2493–2497; the meta of RP29 holds only the subscription-id key, so no key
premise is needed). Premise (U) on the id. Placement: top-level, `Specs` (patch-20). -/
theorem subscription_id_meta_complete (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let r ← complete subscription_id
      model.SubscriptionsListenResultMeta.subscription_id r.«meta») ⦃
      (result : Option model.NumberOrString) =>
      result = some subscription_id ⦄ := by
  obtain ⟨v, hv, -⟩ := Proofs.Model.Meta.exists_encodeNumberOrString_eq_ok subscription_id h_id
  rw [complete, new_eq subscription_id v hv, bind_ok, new, bind_ok]
  have h := subscription_id_mapInsert ⟨[]⟩ Proofs.Model.Meta.keysFit_nil subscription_id h_id v hv
  rw [show (⟨(ExtModel.mapInsert "io.modelcontextprotocol/subscriptionId" v
      ([] : List (String × serde_json.value.Value))).2⟩ : model.SubscriptionsListenResultMeta) =
      ⟨[("io.modelcontextprotocol/subscriptionId", v)]⟩ from rfl] at h
  rw [h, WP.spec_ok]

end rmcp.model.SubscriptionsListenResult

namespace rmcp.model.SubscriptionsListenResultMeta

/-- **RP24 ∘ RP23**: `SubscriptionsListenResultMeta::new(id).subscription_id()` is `Some(id)`
(upstream lines 2483–2490, 2493–2497; the `NumberOrString` encoding of `into_json_value` decodes
back to the id: a number to the same `i64`, a string to the same text). Premise (U) on the id.
Placement: top-level, `Specs` (patch-20). -/
theorem subscription_id_new (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← new subscription_id
      model.SubscriptionsListenResultMeta.subscription_id m) ⦃
      (result : Option model.NumberOrString) =>
      result = some subscription_id ⦄ := by
  obtain ⟨v, hv, -⟩ := Proofs.Model.Meta.exists_encodeNumberOrString_eq_ok subscription_id h_id
  rw [new_eq subscription_id v hv, bind_ok]
  have h := subscription_id_mapInsert ⟨[]⟩ Proofs.Model.Meta.keysFit_nil subscription_id h_id v hv
  rw [show (⟨(ExtModel.mapInsert "io.modelcontextprotocol/subscriptionId" v
      ([] : List (String × serde_json.value.Value))).2⟩ : model.SubscriptionsListenResultMeta) =
      ⟨[("io.modelcontextprotocol/subscriptionId", v)]⟩ from rfl] at h
  rw [h, WP.spec_ok]

/-- **RP24 ∘ RP25**: `set_subscription_id(id)`, then `subscription_id()`, gives `Some(id)`,
whatever `self` held under the key before (upstream lines 2500–2505, 2493–2497). Premises (KF) on
`self` (the written map's keys are those of `self` and the literal key) and (U) on the id. (KF) is
sufficient, not exact: (K) for the key read, on `self`, would suffice (`Map::insert`,
`ExtModel.mapInsert`, compares keys without borrowing them, and the written map's keys before the
key read are those of `self` there plus at most the inserted literal key, which fits). Placement:
top-level, `Specs` (patch-20). -/
theorem subscription_id_set_subscription_id (self : model.SubscriptionsListenResultMeta)
    (subscription_id : model.NumberOrString) (h_keys : KeysFit self)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← set_subscription_id self subscription_id
      model.SubscriptionsListenResultMeta.subscription_id m) ⦃
      (result : Option model.NumberOrString) =>
      result = some subscription_id ⦄ := by
  obtain ⟨v, hv, -⟩ := Proofs.Model.Meta.exists_encodeNumberOrString_eq_ok subscription_id h_id
  rw [set_subscription_id_eq self subscription_id v hv, bind_ok,
    subscription_id_mapInsert self h_keys subscription_id h_id v hv, WP.spec_ok]

/-- **RP26 ∘ RP27**: `set_server_info(info)`, then `server_info()`, gives the opaque outcome
`ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation info)`, unopened (upstream lines
2513–2515, 2508–2510; the serde round trip of RPR9, as IR8). Premise (KF) on `self`. (KF) is
sufficient, not exact: (K) for the key read, on `self`, would suffice (`Map::insert`,
`ExtModel.mapInsert`, compares keys without borrowing them, and the written map's keys before the
key read are those of `self` there plus at most the inserted literal key, which fits). Placement:
top-level, `Specs` (patch-17). -/
theorem server_info_set_server_info (self : model.SubscriptionsListenResultMeta)
    (server_info : model.Implementation) (h_keys : KeysFit self) :
    (do
      let m ← set_server_info self server_info
      model.SubscriptionsListenResultMeta.server_info m) ⦃
      (result : Option model.Implementation) =>
      result =
        ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) ⦄ := by
  rw [set_server_info, Proofs.Model.Initialization.set_server_info_on_meta_eq, bind_ok,
    bind_ok, rmcp.model.SubscriptionsListenResultMeta.server_info,
    Proofs.Model.Initialization.server_info_from_meta_eq _
      (Proofs.Model.Meta.keysFit_mapInsert self _ _
        (Proofs.Model.Meta.usizeFits_of_val_eq
          Proofs.Model.Initialization.SERVER_INFO_META_KEY_val) h_keys),
    WP.spec_ok]
  show (Defs.Skill.mapLookup (⟨(ExtModel.mapInsert "io.modelcontextprotocol/serverInfo"
    (ExtModel.encodeImplementation server_info) self.entries).2⟩ : model.meta.MetaObject)
    "io.modelcontextprotocol/serverInfo").bind ExtModel.decodeImplementationOwned = _
  rw [Proofs.Model.Meta.mapLookup_mapInsert]
  simp only [↓reduceIte, Option.bind_some]

/-- **RP26 ∘ RP27 for a value that round-trips**: under (RT),
`ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) = some server_info`
for this specific `server_info` (not assumed for every value; opaque constants, so backed only by
the Rust tests `i17_external_models`, `i17_discover_result_server_info`, `rp20_server_info`),
`set_server_info(info)` then `server_info()` gives `Some(info)` (RPR9). Premise (KF) on `self`. (KF)
is sufficient, not exact: (K) for the key read, on `self`, would suffice (`Map::insert`,
`ExtModel.mapInsert`, compares keys without borrowing them, and the written map's keys before the
key read are those of `self` there plus at most the inserted literal key, which fits). Placement:
top-level, `Specs` (patch-17). -/
theorem server_info_set_server_info_of_decode_encode (self : model.SubscriptionsListenResultMeta)
    (server_info : model.Implementation) (h_keys : KeysFit self)
    (h_roundtrip :
      ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) =
        some server_info) :
    (do
      let m ← set_server_info self server_info
      model.SubscriptionsListenResultMeta.server_info m) ⦃
      (result : Option model.Implementation) =>
      result = some server_info ⦄ := by
  have h := server_info_set_server_info self server_info h_keys
  rw [h_roundtrip] at h
  exact h

/-- **RP24 ∘ RP27, frame**: storing the server information does not change what
`subscription_id()` computes: `set_server_info(info)` then `subscription_id()` equals
`subscription_id()` on `self`, as computations (both the result and a Lean-only failure; the
inserted key `"io.modelcontextprotocol/serverInfo"` differs from the subscription-id key and fits)
(upstream lines 2513–2515, 2493–2497; Rust test `rp20_server_info` keeps the id). No premise.
Placement: top-level, `Specs` (patch-17 through `set_server_info`, patch-20 through
`subscription_id`). -/
theorem subscription_id_set_server_info (self : model.SubscriptionsListenResultMeta)
    (server_info : model.Implementation) :
    (do
      let m ← set_server_info self server_info
      model.SubscriptionsListenResultMeta.subscription_id m) =
      model.SubscriptionsListenResultMeta.subscription_id self := by
  rw [set_server_info, Proofs.Model.Initialization.set_server_info_on_meta_eq, bind_ok,
    bind_ok]
  simp only [subscription_id,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMapStringValue.deref,
    serde_json.map.MapStringValue.get, bind_ok]
  rw [Proofs.External.HashMap.find_borrowStr_mapInsert_of_ne _ _ _
    (Proofs.Model.Meta.usizeFits_of_val_eq Proofs.Model.Initialization.SERVER_INFO_META_KEY_val)
    server_info_key_ne_subscription_id_key]

/-- **RP26 ∘ RP25, frame**: setting the subscription id does not change what `server_info()`
computes: `set_subscription_id(id)` then `server_info()` equals `server_info()` on `self`, as
computations (upstream lines 2500–2505, 2508–2510). Premise (U) on the id (otherwise
`set_subscription_id` fails, `set_subscription_id_fail`). Placement: top-level, `Specs`
(patch-20). -/
theorem server_info_set_subscription_id (self : model.SubscriptionsListenResultMeta)
    (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← set_subscription_id self subscription_id
      model.SubscriptionsListenResultMeta.server_info m) =
      model.SubscriptionsListenResultMeta.server_info self := by
  obtain ⟨v, hv, -⟩ := Proofs.Model.Meta.exists_encodeNumberOrString_eq_ok subscription_id h_id
  rw [set_subscription_id_eq self subscription_id v hv, bind_ok]
  simp only [server_info, model.server_info_from_meta,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMapStringValue.deref,
    serde_json.map.MapStringValue.get, bind_ok]
  rw [Proofs.External.HashMap.find_borrowStr_mapInsert_of_ne _ _ _
    (Proofs.Model.Meta.usizeFits_of_val_eq SUBSCRIPTION_ID_META_KEY_val)
    subscription_id_key_ne_server_info_key]

end rmcp.model.SubscriptionsListenResultMeta
