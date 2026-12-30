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
public import Proofs.Model.Initialization
public import Proofs.Model.Sampling
public import Proofs.Model.ReqParams
public import Proofs.Model.ModelRest
public import Proofs.Model.ErrorData

@[expose] public section

/-!
# Internal spec file for crates/rmcp/src/model.rs (M06, M07; F07, F14; Z03a; I01, I02, I03,
I04a, I04b, I16a, I17a, I16, I17, I31; O05, O11–O14, O23, O34a–O34f, O35; D03; RP06, RP10, RP23,
RP28, RP32, RP33; MH06, MH10, MH11, MH15, MH20, MH24; HS05)

These are guarantees about crate-internal (`pub(crate)`) functions (M06, M07) and about the
intermediate public functions F07 `CompletionInfo::new` and F14 `CompleteResult::new` (called by
other verified functions) with the statements that mention them, and about the private, patch-only
helper Z03a `SubscriptionFilter::accepted_uris`, and about the intermediate, private or patch-only
functions of the initialization and discovery API (I01, I02, I03, I04a, I04b, I16a, I17a, I16, I17,
I31), of the sampling API (O05, O11–O14, O23, O34a–O34f, O35), of the tool-call API (D03), of the
request/notification parameter builders (RP06, RP10, RP23, RP28, RP32, RP33), of the second half of
`model.rs` (MH06, MH10, MH11, MH15, MH20, MH24) and of the `handler/server` cycle (HS05), with the
compositions that mention them, kept out of `formal/specs/`, which holds only
the top-level public API (human decisions 2026-11-24, 2026-11-28); the top-level public functions of
`model.rs` are in `formal/specs/Specs/Model.lean`. Index of all guarantees:
`formal/specs/README.md`.

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| M06 | `NumberOrString::numeric_string_value` | number: `None`; string: (a) | none |
| M07 | `NumberOrString::matches_response_id` | `true` iff (b) | none |
| F07 | `CompletionInfo::new` | at most 100 values: `Ok {values, None, None}`; more: `Err` (c) | none |
| F07 | `…::new` at 100, 101 values | `Ok {values, None, None}`; `Err` (c) at 101 | length |
| F14 | `CompleteResult::new` | `{Some(COMPLETE), completion, None}`, text `"complete"` (R11) | none |
| F12 ∘ F07 | `new(v)?.validate()` | `Ok(())` for every `Ok` of F07 | successful call |
| Z03a | `SubscriptionFilter::accepted_uris` (patch 16) | `requested` filtered by membership in `accepted` | none |
| I01 | `Default for ProtocolVersion` | `V_2026_07_28` (`LATEST`), text `"2026-07-28"` (IR4, bug H49) | none |
| I02 | `ProtocolVersion::as_str` | the version's bytes; owned text over `usize::MAX` bytes: fails (Lean only, `_fail`) | (d) |
| I03 | `ProtocolVersion::has_initialize` | `true` iff the bytes are `< "2026-07-28"` (IR1); owned text over `usize::MAX` bytes: fails (Lean only, `_fail`) (moved here, human decision 2026-12-08) | (d) |
| I04a | `ProtocolVersion::count_known_up_to` (patch 17) | the number of known texts `≤ max` | none |
| I04b | `ProtocolVersion::known_at_most` (patch 17) | `true` iff `index < 5` and the `index`-th known text `≤ max` | none |
| I16a | `server_info_from_meta` (private) | `decodeImplementationOwned` of the value under the key, `None` if absent (IR5); `_fail`, `_of_keys_fit` | (e) |
| I17a | `set_server_info_on_meta` (private) | the key set to `encodeImplementation info` (`Inserted`) | none |
| I16 | `DiscoverResult::server_info` | `None` without meta, else as I16a (IR5); `_fail`, `_of_keys_fit` | (e) |
| I17 | `DiscoverResult::set_server_info` | meta created if absent, the key set to `encodeImplementation info` | none |
| I31 | `Implementation::from_build_env` | `rmcp 3.10.0`, the optional fields `None` (IR3, bug H48) | none |
| I16 ∘ I17 | `set_server_info`, then `server_info` | `decodeImplementationOwned (encodeImplementation info)` (IR8) | every key fits |
| I16 ∘ I18 | `with_server_info`, then `server_info`, for an `info` that round-trips | `Some(info)` (IR8; moved here, decision MHD9a) | every key fits, (h) |
| I03 | `has_initialize` downward closed (`has_initialize_of_le`) | `true` for every `a` with bytes `≤` those of a `b` with `has_initialize b = ok true` (moved here, human decision 2026-12-08) | (d) for `a`, successful call |
| I03 | `has_initialize` on `KNOWN_VERSIONS` (`mapM_has_initialize_known_versions`) | `[true, true, true, true, false]` (moved here, human decision 2026-12-08) | none |
| O05 | `SamplingContent::iter` (patch 18) | the items: `[x]` for `Single(x)`, `v` for `Multiple(v)` | none |
| O11 | `SamplingMessageContentBlock::text` | `Text {text, None, None}`; `_fail` | caller code |
| O12 | `SamplingMessageContentBlock::tool_use` | `ToolUse {id, name, input, None}`; `_fail_id`, `_fail_name` | caller code |
| O13 | `SamplingMessageContentBlock::tool_result` | `ToolResult {None, id, content, None, None}`; `_fail` | caller code |
| O14 | `SamplingMessage::new` | `{role, Single(block), None}`; `_fail` | caller code |
| O23 | `TryFrom<ContentBlock> for SamplingMessageContentBlock` | text, image, audio moved; resource, resource link: `Err` of the exact text (OR9) | none |
| O34c | `validate_message` (patch-only) | `messageError`: the first role error of an item, else the mixing error | none |
| O34a | `validate_tool_use_result_balance` (private) | `balanceResult` (OR4, bug H52); four `_fail` | (f) |
| O34b | `validate_messages` (patch-only) | `messagesError`: the first message's error | none |
| O34d | `collect_pending` (patch-only) | `collectPending`; three `_fail` | (f) |
| O34e | `push_tool_use_ids` (patch-only) | the message's ToolUse ids appended; `_fail` | (f) |
| O34f | `take_tool_result_ids` (patch-only) | `takeToolResults` (OR1, bug H51); two `_fail` | (f) |
| O35 | `ModelPreferences::new` | every field `None` | none |
| O40 = O35 | `ModelPreferences::default()` | `= ModelPreferences::new()` | none |
| D03 | `CallToolResult::error` | `{Some(COMPLETE), content, None, Some(true), None}` (DR6; moved here, human decision 2026-12-08) | none |
| D07 ∘ D03 | `CallToolResult::error(content).into_typed()` | as for `success(content)`, the error flag not read (DR3, bug H55; moved here, human decision 2026-12-08) | a first `Text` block fits (premise (S) of the tool-call API) |
| RP06 | `ListResourcesResult::with_all_items` | `{Some(COMPLETE), None, None, None, None, items}` (RPR4, bug H58) | none |
| RP10 | `ListResourceTemplatesResult::with_all_items` | as RP06 (RPR4, bug H58) | none |
| RP23 | `SubscriptionsListenResultMeta::new` (patch 20) | the one entry subscription-id key ↦ the id's JSON value (RPR7); `_fail` | (g) |
| RP28 | `SubscriptionsListenResult::new` | `{COMPLETE, meta}`, the meta unchanged (RPR10, bug H60) | none |
| RP32 | `Default for ListPromptsResult` | `{Some(COMPLETE), None, None, None, None, []}` (RPR3; RPR4, bug H58; moved here, decision RTD7) | none |
| RP33 | `ListPromptsResult::with_all_items` | as RP06 (RPR4, bug H58) | none |
| RP05 = RP06 | `ListResourcesResult::default()` | `= with_all_items(Vec::new())` (RPR3; moved here, decision MHD9a) | none |
| RP09 = RP10 | `ListResourceTemplatesResult::default()` | as RP05 = RP06 (moved here, decision MHD9a) | none |
| RP32 = RP33 | `ListPromptsResult::default()` | as RP05 = RP06 (moved here, decision MHD9a) | none |
| RP29 = RP28 ∘ RP23 | `SubscriptionsListenResult::complete(id)` | `= new(SubscriptionsListenResultMeta::new(id))` (moved here, decision MHD9a) | none |
| RP24 ∘ RP23 | `SubscriptionsListenResultMeta::new(id).subscription_id()` | `Some(id)` (moved here, decision MHD9a) | (g) |
| MH06 | `TryFrom<ElicitRequestParamsWire> for ElicitRequestParams` (private type) | always `Ok`; `Form`, `LegacyForm` to `FormElicitationParams`, `Url` to `UrlElicitationParams`, fields moved (MHR6) | none |
| MH06 | `LegacyForm` = `Form` | the same computation (MHR6) | none |
| MH10 | `Default for ListToolsResult` | `{Some(COMPLETE), None, None, None, None, []}` (MHR4, bug H58, MHR11; moved here, decision RTD7) | none |
| MH11 | `ListToolsResult::with_all_items` | `{Some(COMPLETE), None, None, None, None, items}` (MHR4, bug H58) | none |
| MH15 | `GetPromptResult::new` | `{Some(COMPLETE), None, messages, None}` | none |
| MH20 | `TaskStatusNotificationParams::new` | `{None, task}` | none |
| MH24 | `ListSkillsResult::with_all_items` | as MH11 (MHR4, bug H58) | none |
| MH10 = MH11 | `ListToolsResult::default()` | `= with_all_items(Vec::new())` (MHR11) | none |
| MH14 = MH15 | `GetPromptResult::default()` | `= new(Vec::new())` (MHR11) | none |
| MH22 = MH20 | `TaskStatusNotificationParams::from(task)` | `= new(task)` | none |
| MH23 = MH24 | `ListSkillsResult::default()` | `= with_all_items(Vec::new())` (MHR11) | none |
| MH37 ∘ MH10 | `ListToolsResult(default())`, then fill | `ttl_ms: Some(0)`, `cache_scope: Some(Private)` (MHR4, bug H58; moved here, decision RTD7) | none |
| HS05 | `ErrorData::unsupported_protocol_version` (patch 22, hunk J1) | `{UNSUPPORTED_PROTOCOL_VERSION, "Unsupported protocol version", Some(opaque data)}` (H71) | none |

Each row says that the call does not panic and that its result satisfies the guarantee. (a) the
value of its bytes under `Defs.parseI64` (the grammar of `i64::from_str`: an optional `+` or `-`,
then one or more ASCII digits, in the `i64` range), `None` if rejected. (b) the two ids are equal,
or `self` is `Number(n)` and the response id is a string whose `Defs.parseI64` value is `n`. (c) the
message `"Too many completion values: <n> (max: 100)"`, `n` the number of values in decimal (`"Too
many completion values: 101 (max: 100)"` at 101). (d) `Defs.Meta.VersionFits self` (an owned text
has at most `usize::MAX` bytes), its negation for `as_str_fail`. (e) the keys that the lookup
borrows before the key `"io.modelcontextprotocol/serverInfo"` fit (`Defs.Skill.UsizeFits`; the exact
success condition), its negation for the `_fail` companions, `Defs.Meta.KeysFit` for the
`_of_keys_fit` corollaries. (f) the size premises (B), (C), (E), (T) of the sampling API
(`Defs.Sampling.BalanceFits`, `PendingFits`, `MessageFits`; Lean-only bounds and the `isize::MAX`
bound of the error texts), their complements for the `_fail` companions. (g) (U): a string id's
`Arc<str>` has UTF-8 bytes (`ExtModel.IsUtf8`, as every Rust `str`), its negation for `new_fail`
(`fail undef`, Lean only). (h) the round trip `decodeImplementationOwned (encodeImplementation info)
= some info` of the specific `info` (review rule "Serde outcomes").

The I rows are the statements of the initialization and discovery API (signed off 2026-12-02,
decision IS1; proved in `Proofs/Model/Initialization.lean`) about functions that another target
calls or that are private or patch-only: I01 `Default for ProtocolVersion` (called by I05, I07, I23,
I24), I02 `as_str` (I03, I04, I04b; also by `meta.rs` Y15, Y22), I16 `server_info` (I22), I17
`set_server_info` (I18, I19), I31 `from_build_env` (I07, I23, I24, I29); the patch-only I04a, I04b
(hunk K1 of translation patch 17, patched lines 274–284, reached from I04 only) and the private I16a
`server_info_from_meta` (hunk D1, patched 1516–1519) and I17a `set_server_info_on_meta` (hunk D2,
patched 1521–1524), with their failure companions, the corollaries under "every key fits", the
composition I16 ∘ I17 and, since decision MHD9a (2026-12-05), the composition I16 ∘ I18
(`server_info_with_server_info_of_decode_encode`, which mentions I16; signed off as top-level and
moved here unchanged, so its docstring still reads "Placement: top-level"). Each is restated as
`Theorems.model.<Type>.<name>` (the spec theorem's name without `_spec`;
`Theorems.model.server_info_from_meta` for the functions at module level). The top-level statements,
the premises in full, the external models (`prim::implementation_from_value`,
`prim::implementation_to_value` of patch 17, the `Cow`/`String` deref, the `str` order, `Map::get`,
`Map::insert`, `Option::get_or_insert_default`) and the bugs (IR3 = H48, IR4 = H49, IR10 = H50,
decision IS2) and recorded behaviours are in `formal/specs/Specs/Model.lean`, section
"Initialization and discovery API (I01–I35)".

The O rows are the statements of the sampling API (signed off 2026-12-03, decision OS1; proved in
`Proofs/Model/Sampling.lean`) about functions that another target calls or that are private or
patch-only: O05 `SamplingContent::iter` (called by the helpers O34c, O34e, O34f; hunk E1 of
translation patch 18), O11 `SamplingMessageContentBlock::text` (O16, O17, O21, O22), O12
`tool_use` (O19), O13 `tool_result` (O18), O14 `SamplingMessage::new` (O16–O19), O23
`TryFrom<ContentBlock> for SamplingMessageContentBlock` (O24), O35 `ModelPreferences::new` (O40);
the private O34a `validate_tool_use_result_balance` and the patch-only O34b `validate_messages`,
O34c `validate_message`, O34d `collect_pending`, O34e `push_tool_use_ids` and O34f
`take_tool_result_ids` (hunks V1, V2 of patch 18, reached from O34 only), with their failure
companions, and the composition `ModelPreferences.default_eq_new` (it mentions O35). Each is
restated as `Theorems.model.<Type>.<name>` (the spec theorem's name without `_spec`);
`default_eq_new` uses no `Classical.choice` (its `#print axioms` list is `[propext, Quot.sound]`),
the other 28 the usual three. The top-level
statements, the premises in full, the definitions (`formal/specs/Defs/Sampling.lean`), the external
models (`Vec::retain`, the two `prim` texts of patch 18 with `ExtModel.stringsDebug`) and the bugs
(OR1 = H51, OR4 = H52, OR12 = H53, decision OS2) and recorded behaviours are in
`formal/specs/Specs/Model.lean`, section "Sampling API (O01–O45)".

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

The RP rows are the statements of the request/notification parameter builders (signed off
2026-12-04, decision RPS1; proved in `Proofs/Model/ReqParams.lean`) about intermediate functions:
RP06 `ListResourcesResult::with_all_items` (called by RP05 `Default`), RP10
`ListResourceTemplatesResult::with_all_items` (RP09), RP33 `ListPromptsResult::with_all_items`
(RP32), RP23 `SubscriptionsListenResultMeta::new` (RP29 `complete`; hunk S1 of translation patch 20,
`patch-20`) with its failure companion, and RP28 `SubscriptionsListenResult::new` (RP29), and, since
decision MHD9a (2026-12-05), the five compositions that mention them: the three
`default_eq_with_all_items` (RP05 = RP06, RP09 = RP10, RP32 = RP33), `complete_eq_new` (RP29 = RP28
∘ RP23) and `subscription_id_new` (RP24 ∘ RP23), signed off as top-level and moved here unchanged
(their docstrings still read "Placement: top-level, `Specs`"), and, since decision RTD7, RP32
`Default for ListPromptsResult` (see below). Each is restated as `Theorems.model.<Type>.<name>` (the
spec theorem's name without `_spec`). The top-level statements, the premises in full, the external
models (`prim::request_id_to_value` of patch 20, `MetaObject::new`, Y01, `Map::insert`) and the
bugs (RPR4 = H58, RPR8 = H59, RPR10 = H60, RPR11 = H61, decision RPS2) and recorded behaviours are
in `formal/specs/Specs/Model.lean`, section "Request/notification parameter builders (RP01–RP43)".

Since the human decision of 2026-12-08 (placement of the `handler/server` cycle: move all;
precedents MHD8, MHD9, MHD9a), the functions I03 `ProtocolVersion::has_initialize` (called by HS04,
HS04a and HS04d of `service/server.rs`) and D03 `CallToolResult::error` (called by HS15 of
`handler/server/router/tool.rs`) are intermediate, so their restatements and the compositions that
mention them moved here from `formal/specs/Specs/Model.lean` unchanged: `has_initialize`,
`has_initialize_fail`, `has_initialize_of_le`, `mapM_has_initialize_known_versions` (proved in
`Proofs/Model/Initialization.lean`), `CallToolResult.error` and `CallToolResult.into_typed_error`
(D07 ∘ D03; proved in `Proofs/Model/ToolCall.lean`). Their docstrings still read "Placement:
top-level, `Specs`" (or "top-level composition") as signed off; their premises, external models,
bugs and recorded behaviours are in `formal/specs/Specs/Model.lean`, sections "Initialization and
discovery API (I01–I35)" and "Tool-call API (D01–D11)". The HS05 row is the statement of
`ErrorData::unsupported_protocol_version` (signed off 2026-12-08; proved in
`Proofs/Model/ErrorData.lean`), called by HS04 `negotiate_protocol_version` (patched
`service/server.rs` line 489); it is restated as
`Theorems.model.ErrorData.unsupported_protocol_version`; its premise keys, the no-content rule for
`ExtModel.unsupportedProtocolVersionData` (HSD3) and the recorded behaviour HSR6 (bug H71, decision
HSS5) are in the section "`handler/server`" of `formal/specs/README.md`.

Since human decision RTD7 (2026-12-13; the `Router` cycle), MH10 `Default for ListToolsResult`
(called by RT01 `list_tools_result`) and RP32 `Default for ListPromptsResult` (called by RT02
`list_prompts_result`; both patch-only helpers of hunks L1, L2 of translation patch 24, in
`handler/server/router.rs`, stated in `formal/proofs/Proofs/Internal/Handler/Server/Router.lean`)
are intermediate, so their restatements and the composition that names MH10 moved here from
`formal/specs/Specs/Model.lean` unchanged: `ListToolsResult.Insts.CoreDefaultDefault.default`,
`ServerResult.fill_missing_cache_hints_listToolsResult_default` (MH37 ∘ MH10; both proved in
`Proofs/Model/ModelRest.lean`) and `ListPromptsResult.Insts.CoreDefaultDefault.default` (proved in
`Proofs/Model/ReqParams.lean`). Their docstrings still read "Placement: top-level, `Specs`" as
signed off, line citations included (decision RTD9); their premises, external models, bugs and
recorded behaviours are in `formal/specs/Specs/Model.lean`, sections "Request/notification parameter
builders (RP01–RP43)" and "Second half of `model.rs` (MH01–MH39)".

The MH rows are the statements of the second half of `model.rs` (signed off 2026-12-05, decision
MHS1; proved in `Proofs/Model/ModelRest.lean`) about intermediate and private functions: MH11
`ListToolsResult::with_all_items` (called by MH10 `Default`), MH15 `GetPromptResult::new` (MH14
`Default`), MH20 `TaskStatusNotificationParams::new` (MH22 `From<DetailedTask>`) and MH24
`ListSkillsResult::with_all_items` (MH23 `Default`), all `ORIGINAL`; the trait impl MH06
`TryFrom<ElicitRequestParamsWire> for ElicitRequestParams` on the private enum
`ElicitRequestParamsWire` (upstream line 3925; reached only through the derived `Deserialize` of
`ElicitRequestParams`, line 4016; private-function rule, decision MHD10) with its corollary
`try_from_legacyForm`; and the four identities that mention MH11, MH15, MH20, MH24
(`default_eq_with_all_items` twice, `default_eq_new`, `from_eq_new`; decision MHD9): ten rows when
signed off; since decision RTD7 also MH10 `Default for ListToolsResult` (called by RT01) and the
composition MH37 ∘ MH10 that names it (see above), 12 rows. Each is restated as
`Theorems.model.<Type>.<name>` (the spec theorem's name without `_spec`); the `#print axioms` lists
of `try_from_legacyForm` and `from_eq_new` are `[propext, Quot.sound]`, the other ten the usual
three. The top-level statements, the premises, the definitions (`formal/specs/Defs/ModelRest.lean`),
the external models (`Option::get_or_insert`, the abstract `Extensions`) and the bugs (MHR7 = H62,
MHR1 = H63, MHR8 = H64, MHR4 part of H58, decision MHS2) and recorded behaviours are in
`formal/specs/Specs/Model.lean`, section "Second half of `model.rs` (MH01–MH39)".

Restated from `formal/specs/Specs/Model.lean` on 2026-11-24, when `formal/specs/` was restricted
to the public API; the statements and their `#print axioms` checks are unchanged. Each is a
theorem `Theorems.model.NumberOrString.<function>` proved by the spec theorem in
`Proofs/Model/NumberOrString.lean`. Signed off by the spec owner on 2026-11-24 (S24/S25 spec
cycle, `STATUS.md` at 9047c72).

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (widened for
Phase 2, plan Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan
Section 1). Aeneas `nightly-2026.12.24-e70d34e` (until 2026-12-29 `nightly-2026.12.08-0a8562f`,
until 2026-12-11 `nightly-2026.11.28-b434e6e`, until 2026-11-29 `nightly-2026.11.24-fb44cb4`, until
2026-11-24 `nightly-2026.08.20-5d08da4`). Line numbers refer to upstream `7caec76`, unmodified (plan
Section 13).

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

Statements here, in Rust source order: I01 (line 156), I02 (213, with `as_str_fail`), I03 (230, with
`has_initialize_fail`), I04a, I04b (patched 274–284), the I03 compositions `has_initialize_of_le`
and `mapM_has_initialize_known_versions`, M06 (line 322), M07 (330), I16a (1497, with its `_fail`
and `_of_keys_fit`), I17a (1502), I16 (1523, idem), I17 (1528), I31 (1721) and the composition I16 ∘
I17 (the order of the signed-off draft); then F07 `new_spec`, `new_of_length_eq_100`,
`new_of_length_eq_101`, F14 `new_spec` and the composition `new_validate` (the order of the
signed-off draft); then Z03a `accepted_uris_spec` (patched lines 2302–2310); then the 29 statements
of the sampling API in the order of the signed-off draft (patched source order): O05 (upstream
2966), O11–O13 (3055–3065, with their companions), O14 (3069, with `new_fail`), O23 (3134), O34c,
O34a, O34b, O34d, O34e, O34f (patched 3376–3465, each with its companions), O35 (3425) and the
composition `default_eq_new`; then D03 (line 4299) and the composition D07 ∘ D03 `into_typed_error`;
then the 12 statements of the request/notification parameter builders: RP06 with RP05 = RP06, RP10
with RP09 = RP10, RP23 with its `_fail` and RP24 ∘ RP23, RP28 with RP29 = RP28 ∘ RP23, RP32
(expansion at lines 2643–2645; RTD7), RP33 with RP32 = RP33; then the 12 statements of the second
half of `model.rs`: MH06 (line 3954) with `try_from_legacyForm`, MH10 (expansion at lines
4398–4402; RTD7), MH11 (idem), MH15 (4567), MH20 (4712), MH24 (expansion at lines 4753–4755), the
four identities `ListToolsResult.default_eq_with_all_items`, `GetPromptResult.default_eq_new`,
`TaskStatusNotificationParams.from_eq_new`, `ListSkillsResult.default_eq_with_all_items`, and the
composition MH37 ∘ MH10 `ServerResult.fill_missing_cache_hints_listToolsResult_default` (RTD7);
then HS05 (line 692; patched 707–718). The composition I16 ∘ I18 follows I16 ∘ I17.
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs.JsonRpc
open Defs (utf8Bytes)
open Defs.Skill (mapLookup UsizeFits)
open Defs.Meta (versionBytes VersionFits KeysFit Inserted NumberOrStringEncodes)
open Defs.Sampling

/-! ## Initialization and discovery API (I01–I35): `ProtocolVersion` (I01, I02, I03, I04a, I04b, and
the compositions of I03) -/

namespace rmcp.model.ProtocolVersion

/-- **Spec theorem for `rmcp::model::ProtocolVersion::default`** (I01, intermediate)

`ProtocolVersion::default()` is `Self::LATEST` (upstream lines 156–160), which is
`V_2026_07_28` (line 176), the borrowed text `"2026-07-28"` (line 169). Never fails. No premise.
This version has no handshake (it is `NO_INITIALIZE`, line 183; see `has_initialize`).
Placement: intermediate (called by `InitializeRequestParams::new`,
`InitializeResult::new` and the `Default` impls of both), `Internal`. -/
theorem _root_.Theorems.model.ProtocolVersion.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ProtocolVersion) =>
      result = V_2026_07_28 ∧ result = LATEST ∧ versionBytes result = utf8Bytes "2026-07-28" ⦄ :=
  rmcp.model.ProtocolVersion.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.ProtocolVersion.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::ProtocolVersion::as_str`** (I02, intermediate)

The UTF-8 bytes of the version's text (`&self.0`, upstream lines 213–215, the `Deref` of
`Cow<'static, str>`: the borrowed `&str`, or the owned `String` borrowed as `&str`). Premise:
`VersionFits self` (an owned text has at most `usize::MAX` bytes; every Rust `String` does; the
exact success condition of the model of `String::borrow`). Placement: intermediate (called by
`has_initialize`, `known_up_to`, the patch-only `known_at_most`, and `meta.rs`), `Internal`. -/
theorem _root_.Theorems.model.ProtocolVersion.as_str
    (self : model.ProtocolVersion) (h_fits : VersionFits self) :
    as_str self ⦃ (result : Str) =>
      result.val = versionBytes self ⦄ :=
  rmcp.model.ProtocolVersion.as_str_spec self h_fits

/--
info: 'Theorems.model.ProtocolVersion.as_str' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.as_str

/-- **I02 failure companion (Lean only)**: an owned text of more than `usize::MAX` UTF-8 bytes
makes `as_str` fail with `maximumSizeExceeded` (the model of `String::borrow`, which no Rust
`String` reaches). Placement: `Internal`. -/
theorem _root_.Theorems.model.ProtocolVersion.as_str_fail
    (self : model.ProtocolVersion) (h_fits : ¬ VersionFits self) :
    as_str self = fail .maximumSizeExceeded :=
  rmcp.model.ProtocolVersion.as_str_fail self h_fits

/--
info: 'Theorems.model.ProtocolVersion.as_str_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.as_str_fail

/-- **Spec theorem for `rmcp::model::ProtocolVersion::has_initialize`** (I03)

`true` exactly when the UTF-8 bytes of the version's text are lexicographically less than those of
`"2026-07-28"` (`self.as_str() < Self::NO_INITIALIZE.as_str()`, upstream lines 230–232; the
`PartialOrd` of `str` is the byte order; `NO_INITIALIZE` is `V_2026_07_28`, lines 169, 183). The
comparison is of bytes for every string, not of dates: `""`, `"10000-01-01"` and `"1.0"` give
`true`; `"2026-07-28-draft"`, `"draft"` and `"DRAFT-2026"` give `false` (recorded behaviour IR1).
Premise: `VersionFits self` (as `as_str`). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ProtocolVersion.has_initialize
    (self : model.ProtocolVersion) (h_fits : VersionFits self) :
    has_initialize self ⦃ (result : Bool) =>
      result = decide (versionBytes self < utf8Bytes "2026-07-28") ⦄ :=
  rmcp.model.ProtocolVersion.has_initialize_spec self h_fits

/--
info: 'Theorems.model.ProtocolVersion.has_initialize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.has_initialize

/-- **I03 failure companion (Lean only)**: an owned text of more than `usize::MAX` UTF-8 bytes
makes `has_initialize` fail with `maximumSizeExceeded` (`self.as_str()`, line 231, evaluated
first; no Rust `String` reaches the bound). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ProtocolVersion.has_initialize_fail
    (self : model.ProtocolVersion) (h_fits : ¬ VersionFits self) :
    has_initialize self = fail .maximumSizeExceeded :=
  rmcp.model.ProtocolVersion.has_initialize_fail self h_fits

/--
info: 'Theorems.model.ProtocolVersion.has_initialize_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.has_initialize_fail

/-- **Spec theorem for `rmcp::model::ProtocolVersion::count_known_up_to`** (I04a, private,
patch-only)

The number of known version texts (`"2024-11-05"`, `"2025-03-26"`, `"2025-06-18"`,
`"2025-11-25"`, `"2026-07-28"`, `KNOWN_VERSIONS`, upstream lines 204–210) whose UTF-8 bytes are
lexicographically `≤` the bytes `max` (patched lines 274–280: `count` from 0, incremented while
`known_at_most(count, max)`; hunk K1 of translation patch 17). The loop stops at the first text
above `max` or after five; as the list is strictly ascending, that is the number of texts `≤ max`.
Any bytes `max` (no UTF-8 premise). No premise. Placement: patch-only, reached from
`known_up_to` only; `Internal`. -/
theorem _root_.Theorems.model.ProtocolVersion.count_known_up_to (max : Str) :
    count_known_up_to max ⦃ (result : Std.Usize) =>
      result.val =
        (["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25", "2026-07-28"].filter
          (fun t => decide (utf8Bytes t ≤ max.val))).length ⦄ :=
  rmcp.model.ProtocolVersion.count_known_up_to_spec max

/--
info: 'Theorems.model.ProtocolVersion.count_known_up_to' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.count_known_up_to

/-- **Spec theorem for `rmcp::model::ProtocolVersion::known_at_most`** (I04b, private,
patch-only)

`true` exactly when `index` is a position of `KNOWN_VERSIONS` (five entries, upstream lines
204–210) and that entry's text is lexicographically `≤` the bytes `max` (patched lines 282–284:
`index < Self::KNOWN_VERSIONS.len() && Self::KNOWN_VERSIONS[index].as_str() <= max`, the index
checked first, so no out-of-bounds access). No premise. Placement: patch-only, reached from
`count_known_up_to` only; `Internal`. -/
theorem _root_.Theorems.model.ProtocolVersion.known_at_most (index : Std.Usize) (max : Str) :
    known_at_most index max ⦃ (result : Bool) =>
      result =
        match KNOWN_VERSIONS.val[index.val]? with
        | some v => decide (versionBytes v ≤ max.val)
        | none => false ⦄ :=
  rmcp.model.ProtocolVersion.known_at_most_spec index max

/--
info: 'Theorems.model.ProtocolVersion.known_at_most' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.known_at_most

/-- **`has_initialize` is downward closed** (I03): if `b` has the handshake and the
UTF-8 bytes of `a` are lexicographically `≤` those of `b`, then `a` has it too (both are the
byte comparison `< "2026-07-28"`, upstream lines 230–232). About the translated
`has_initialize`; takes the successful call `has_initialize b = ok true` as a hypothesis (it covers
only that case; `has_initialize_spec` shows when calls succeed). Premise: `VersionFits a` (`a` is
read through `as_str`). Placement: top-level composition, `Specs`. -/
theorem _root_.Theorems.model.ProtocolVersion.has_initialize_of_le
    (a b : model.ProtocolVersion) (h_fits : VersionFits a)
    (h_le : versionBytes a ≤ versionBytes b) (h_b : has_initialize b = ok true) :
    has_initialize a ⦃ (result : Bool) =>
      result = true ⦄ :=
  rmcp.model.ProtocolVersion.has_initialize_of_le a b h_fits h_le h_b

/--
info: 'Theorems.model.ProtocolVersion.has_initialize_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.has_initialize_of_le

/-- **`has_initialize` on the five known versions** (I03; upstream test
`has_initialize_splits_known_versions_at_no_initialize`, lines 5204–5213, and the doc test, lines
225–228): over `KNOWN_VERSIONS` (`2024-11-05`, `2025-03-26`, `2025-06-18`, `2025-11-25`,
`2026-07-28`, lines 204–210) the results are `true, true, true, true, false`, so
`NO_INITIALIZE` = `V_2026_07_28` is the first known version without the handshake and
`V_2025_11_25` (`LATEST_WITH_INITIALIZE`, line 201) the newest with it. No premise. Placement:
top-level composition, `Specs`. -/
theorem _root_.Theorems.model.ProtocolVersion.mapM_has_initialize_known_versions :
    KNOWN_VERSIONS.val.mapM has_initialize = ok [true, true, true, true, false] :=
  rmcp.model.ProtocolVersion.mapM_has_initialize_known_versions

/--
info: 'Theorems.model.ProtocolVersion.mapM_has_initialize_known_versions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.mapM_has_initialize_known_versions

end rmcp.model.ProtocolVersion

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

/-! ## Initialization and discovery API (I01–I35): I16a, I17a, I16, I17, I31, I16 ∘ I17 -/

namespace rmcp.model

/-- **Spec theorem for `rmcp::model::server_info_from_meta`** (I16a, private)

`None` if `meta` has no key `"io.modelcontextprotocol/serverInfo"` (`SERVER_INFO_META_KEY`, upstream
line 1495); otherwise the opaque outcome `ExtModel.decodeImplementationOwned v` of the stored value
`v`, unopened (upstream lines 1497–1500:
`meta.get(KEY).and_then(|value| serde_json::from_value(value.clone()).ok())`; patched lines
1516–1519, hunk D1, the same expression in `prim::implementation_from_value`, patched lines
3713–3715). A value that does not decode also gives `None` (recorded behaviour IR5). Premise (K),
reached keys fit: every key that the lookup borrows before the first key equal to
`"io.modelcontextprotocol/serverInfo"` has at most `usize::MAX` UTF-8 bytes (the model of
`Map::get`, `ExtModel.HashMap.find`, borrows each key as `&str` in entry order until one has the
bytes of the literal; the `Borrow<str>` model of `String` fails above `Usize.max` bytes). It is
exactly the success condition; `server_info_from_meta_fail` is the other case, and
`server_info_from_meta_spec_of_keys_fit` restates this under "every key fits". The `takeWhile` order
is the entry-list order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where
`Map::get` is a `BTreeMap` search); the premise is a Lean-only size condition, met by every Rust map
(no Rust `String` exceeds `usize::MAX` bytes). Placement: private (called by
`DiscoverResult::server_info`), `Internal` (patch-17, hunk D1). -/
theorem _root_.Theorems.model.server_info_from_meta («meta» : model.meta.MetaObject)
    (h_keys : ∀ e ∈ «meta».entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), UsizeFits e.1) :
    server_info_from_meta «meta» ⦃ (result : Option model.Implementation) =>
      result =
        (mapLookup «meta» "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ :=
  rmcp.model.server_info_from_meta_spec «meta» h_keys

/--
info: 'Theorems.model.server_info_from_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.server_info_from_meta

/-- **I16a failure companion (Lean only)**: if a key that the lookup borrows before the first key
equal to `"io.modelcontextprotocol/serverInfo"` has more than `usize::MAX` UTF-8 bytes,
`server_info_from_meta` fails with `maximumSizeExceeded` (the `Borrow<str>` model of `String` on
that key, in `meta.get(KEY)`, upstream line 1498; patched line 1517). With
`server_info_from_meta_spec` this covers every input. The `takeWhile` order is the entry-list order
of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where `Map::get` is a `BTreeMap`
search); the premise is a Lean-only size condition, met by every Rust map (no Rust `String` exceeds
`usize::MAX` bytes). Placement: `Internal` (patch-17, hunk D1). -/
theorem _root_.Theorems.model.server_info_from_meta_fail («meta» : model.meta.MetaObject)
    (h_big : ∃ e ∈ «meta».entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), ¬ UsizeFits e.1) :
    server_info_from_meta «meta» = fail .maximumSizeExceeded :=
  rmcp.model.server_info_from_meta_fail «meta» h_big

/--
info: 'Theorems.model.server_info_from_meta_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.server_info_from_meta_fail

/-- **I16a under "every key fits"**: when every key of `meta` has at most `usize::MAX` UTF-8
bytes (`KeysFit`, met by every Rust map), `server_info_from_meta` returns `None` if `meta` has no
key `"io.modelcontextprotocol/serverInfo"`, and otherwise the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (a value that does not
decode also gives `None`, recorded behaviour IR5; upstream lines 1497–1500, patched lines
1516–1519, hunk D1). A corollary of `server_info_from_meta_spec`: the premise implies its premise
(the `takeWhile` entries are entries of `meta`). Placement: `Internal` (patch-17, hunk D1). -/
theorem _root_.Theorems.model.server_info_from_meta_of_keys_fit («meta» : model.meta.MetaObject)
    (h_keys : KeysFit «meta») :
    server_info_from_meta «meta» ⦃ (result : Option model.Implementation) =>
      result =
        (mapLookup «meta» "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ :=
  rmcp.model.server_info_from_meta_spec_of_keys_fit «meta» h_keys

/--
info: 'Theorems.model.server_info_from_meta_of_keys_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.server_info_from_meta_of_keys_fit

/-- **Spec theorem for `rmcp::model::set_server_info_on_meta`** (I17a, private)

`meta` with the key `"io.modelcontextprotocol/serverInfo"` (`SERVER_INFO_META_KEY`, upstream line
1495) set to the opaque outcome `ExtModel.encodeImplementation server_info`, unopened, every other
key unchanged, sorted if `meta` was (`Inserted`; upstream lines 1502–1506:
`serde_json::to_value(server_info).expect(..)`, then `meta.insert(KEY.to_owned(), value)`, an
earlier value replaced; patched lines 1521–1524, hunk D2, the same expression in
`prim::implementation_to_value`, patched lines 3717–3719). The `expect` never panics (`to_value` of
an `Implementation` is `Ok`). `Inserted` determines the entries for a sorted map (every Rust
`BTreeMap`); the entry order of an unsorted map, which exists only in Lean, is not stated. No
premise. Placement: private (called by `DiscoverResult::set_server_info`), `Internal` (patch-17,
hunk D2). -/
theorem _root_.Theorems.model.set_server_info_on_meta («meta» : model.meta.MetaObject)
    (server_info : model.Implementation) :
    set_server_info_on_meta «meta» server_info ⦃ (result : model.meta.MetaObject) =>
      Inserted «meta» "io.modelcontextprotocol/serverInfo"
        (ExtModel.encodeImplementation server_info) result ⦄ :=
  rmcp.model.set_server_info_on_meta_spec «meta» server_info

/--
info: 'Theorems.model.set_server_info_on_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.set_server_info_on_meta

end rmcp.model

namespace rmcp.model.DiscoverResult

/-- **Spec theorem for `rmcp::model::DiscoverResult::server_info`** (I16, intermediate)

`None` if `self.meta` is `None` (the `?` of upstream line 1524); otherwise `None` if the map has no
key `"io.modelcontextprotocol/serverInfo"`, and else the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (`server_info_from_meta`,
upstream lines 1497–1500, `serde_json::from_value(value.clone()).ok()`; patched through hunk D1). An
absent meta, an absent key and a value that does not decode all give `None` (recorded behaviour
IR5). Premise (K), reached keys fit, on `self.meta = Some(m)` only: every key of `m` that the lookup
borrows before the first key equal to `"io.modelcontextprotocol/serverInfo"` has at most
`usize::MAX` UTF-8 bytes (as `server_info_from_meta_spec`). It is exactly the success condition;
`server_info_fail` is the other case, and `server_info_spec_of_keys_fit` restates this under "every
key fits". The `takeWhile` order is the entry-list order of the Lean model `ExtModel.HashMap.find`,
with no meaning in Rust (where `Map::get` is a `BTreeMap` search); the premise is a Lean-only size
condition, met by every Rust map (no Rust `String` exceeds `usize::MAX` bytes). Placement:
intermediate (called by `ServerPeerInfo::from_discover_result`), `Internal` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.server_info (self : model.DiscoverResult)
    (h_keys : ∀ m, self.meta = some m →
      ∀ e ∈ m.entries.takeWhile
        (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), UsizeFits e.1) :
    server_info self ⦃ (result : Option model.Implementation) =>
      result =
        (self.meta.bind fun m => mapLookup m "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ :=
  rmcp.model.DiscoverResult.server_info_spec self h_keys

/--
info: 'Theorems.model.DiscoverResult.server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.server_info

/-- **I16 failure companion (Lean only)**: if `self.meta` is `Some(m)` and a key of `m` that the
lookup borrows before the first key equal to `"io.modelcontextprotocol/serverInfo"` has more than
`usize::MAX` UTF-8 bytes, `server_info` fails with `maximumSizeExceeded` (through
`server_info_from_meta`, upstream lines 1523–1525, 1497–1500; the `Borrow<str>` model of `String` on
that key). With `server_info_spec` this covers every input. The `takeWhile` order is the entry-list
order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where `Map::get` is a
`BTreeMap` search); the premise is a Lean-only size condition, met by every Rust map (no Rust
`String` exceeds `usize::MAX` bytes). Placement: `Internal` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.server_info_fail
    (self : model.DiscoverResult) (m : model.meta.MetaObject)
    (h_meta : self.meta = some m)
    (h_big : ∃ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), ¬ UsizeFits e.1) :
    server_info self = fail .maximumSizeExceeded :=
  rmcp.model.DiscoverResult.server_info_fail self m h_meta h_big

/--
info: 'Theorems.model.DiscoverResult.server_info_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.server_info_fail

/-- **I16 under "every key fits"**: when `self.meta`, if present, has every key of at most
`usize::MAX` UTF-8 bytes (`KeysFit`, met by every Rust map), `server_info` returns `None` if
`self.meta` is `None` or has no key `"io.modelcontextprotocol/serverInfo"`, and otherwise the
opaque outcome `ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (a value
that does not decode also gives `None`, recorded behaviour IR5; upstream lines 1523–1525,
1497–1500; patched through hunk D1). A corollary of `server_info_spec`: the premise implies its
premise (the `takeWhile` entries are entries of the map). Placement: `Internal` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.server_info_of_keys_fit (self : model.DiscoverResult)
    (h_keys : ∀ m, self.meta = some m → KeysFit m) :
    server_info self ⦃ (result : Option model.Implementation) =>
      result =
        (self.meta.bind fun m => mapLookup m "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ :=
  rmcp.model.DiscoverResult.server_info_spec_of_keys_fit self h_keys

/--
info: 'Theorems.model.DiscoverResult.server_info_of_keys_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.server_info_of_keys_fit

/-- **Spec theorem for `rmcp::model::DiscoverResult::set_server_info`** (I17, intermediate)

`self` with `meta := Some(m)`, every other field unchanged, where `m` is: if `self.meta` is `None`,
the map with the one entry `"io.modelcontextprotocol/serverInfo"` ↦
`ExtModel.encodeImplementation server_info`; if it is `Some(old)`, `old` with that key set to that
value (an earlier value replaced), every other key unchanged, sorted if `old` was (`Inserted`)
(upstream lines 1528–1530:
`set_server_info_on_meta(self.meta.get_or_insert_default(), server_info)`; lines 1502–1506; patched
through hunk D2). The encoding is the opaque outcome of `serde_json::to_value`, unopened; the
`expect` never panics. `Inserted` determines the entries for a sorted map (every Rust `BTreeMap`);
the entry order of an unsorted map, which exists only in Lean, is not stated. No premise. Placement:
intermediate (called by `with_server_info` and `from_server_info`), `Internal` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.set_server_info
    (self : model.DiscoverResult) (server_info : model.Implementation) :
    set_server_info self server_info ⦃ (result : model.DiscoverResult) =>
      ∃ m : model.meta.MetaObject, result = { self with «meta» := some m } ∧
        match self.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo", ExtModel.encodeImplementation server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_info) m ⦄ :=
  rmcp.model.DiscoverResult.set_server_info_spec self server_info

/--
info: 'Theorems.model.DiscoverResult.set_server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.set_server_info

end rmcp.model.DiscoverResult

namespace rmcp.model.Implementation

/-- **Spec theorem for `rmcp::model::Implementation::from_build_env`** (I31, intermediate)

Exactly the struct of upstream lines 1721–1730: name `"rmcp"` (`env!("CARGO_CRATE_NAME")`) and
version `"3.10.0"` (`env!("CARGO_PKG_VERSION")`, the workspace version at `7caec76`), both expanded
when rmcp itself is compiled and recorded by the translation as literals (IR3, bug H48);
`title`, `description`, `icons` and `website_url` are `None`. Never fails (`to_owned` of two
UTF-8 literals). No premise. Placement: intermediate (called by `InitializeResult::new`, the
`Default` impls of `InitializeResult`, `InitializeRequestParams` and `Implementation`),
`Internal`. -/
theorem _root_.Theorems.model.Implementation.from_build_env :
    from_build_env ⦃ (result : model.Implementation) =>
      result =
        { «name» := "rmcp", title := none, version := "3.10.0", description := none,
          icons := none, website_url := none } ⦄ :=
  rmcp.model.Implementation.from_build_env_spec

/--
info: 'Theorems.model.Implementation.from_build_env' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.from_build_env

end rmcp.model.Implementation

namespace rmcp.model.DiscoverResult

/-- **`set_server_info`, then `server_info`** (I17, I16; patch-02 test
`i17_discover_result_server_info`): reading back the server information just stored gives the
opaque round trip
`ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info)`, unopened
(upstream lines 1528–1530, 1523–1525, 1497–1506; patched through hunks D1, D2). That it is
`Some(server_info)` is tested in Rust, not stated here (recorded behaviour IR8;
`server_info_with_server_info_of_decode_encode` states it for a value that round-trips). Premise
(KF): the meta of `self`, if present, satisfies `KeysFit` (every key at most `usize::MAX` UTF-8
bytes, met by every Rust map; the inserted key fits; the order of the written map is not stated
by `Inserted`, so the composition takes (KF) instead of the reached-keys premise of
`server_info_spec`). Placement: composition of intermediate functions, `Internal` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.server_info_set_server_info
    (self : model.DiscoverResult)
    (server_info : model.Implementation) (h_keys : ∀ m, self.meta = some m → KeysFit m) :
    (do
      let r ← set_server_info self server_info
      DiscoverResult.server_info r) ⦃ (result : Option model.Implementation) =>
      result =
        ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) ⦄ :=
  rmcp.model.DiscoverResult.server_info_set_server_info self server_info h_keys

/--
info: 'Theorems.model.DiscoverResult.server_info_set_server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.server_info_set_server_info

-- Moved here unchanged from `formal/specs/Specs/Model.lean` (decision MHD9a); the signed-off
-- docstring's "top-level" predates the move.
/-- **`with_server_info`, then `server_info`, for a value that round-trips** (I18, I16; patch-02
test `i17_discover_result_server_info`): if the server information `server_info` itself survives
the opaque serde round trip (premise (RT) `h_rt` on this value only; no round trip is assumed for
other values, `formal/docs/TRUSTED_BASE.md`, "Serde outcomes", decision YD1), reading it back
after `with_server_info` gives `Some(server_info)` (upstream lines 1533–1536, 1528–1530,
1523–1525, 1497–1506; patched through hunks D1, D2; recorded behaviour IR8). (RT) concerns opaque
constants, so no Lean proof can discharge it; it is backed only by the Rust tests
`i17_external_models` and `i17_discover_result_server_info`. Premise (KF): the meta of `self`, if
present, satisfies `KeysFit` (met by every Rust map). Placement: top-level composition
(`with_server_info` is top-level), `Specs` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.server_info_with_server_info_of_decode_encode
    (self : model.DiscoverResult)
    (server_info : model.Implementation) (h_keys : ∀ m, self.meta = some m → KeysFit m)
    (h_rt : ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) =
      some server_info) :
    (do
      let r ← with_server_info self server_info
      DiscoverResult.server_info r) ⦃ (result : Option model.Implementation) =>
      result = some server_info ⦄ :=
  rmcp.model.DiscoverResult.server_info_with_server_info_of_decode_encode self server_info h_keys
    h_rt

/--
info: 'Theorems.model.DiscoverResult.server_info_with_server_info_of_decode_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.server_info_with_server_info_of_decode_encode

end rmcp.model.DiscoverResult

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

/-! ## Sampling API (O01–O45): O05, O11–O14, O23, the helpers O34a–O34f, O35, `default_eq_new` -/

namespace rmcp.model.SamplingContent

/-- **Spec theorem for `rmcp::model::SamplingContent::iter`** (O05, intermediate, patch 18)

The iterator yields the items of the content in order (`contentItems`): `[item]` for
`Single(item)`, the vector's elements for `Multiple(items)` (upstream lines 2966–2972; patched
lines 3010–3020, hunk E1: `Vec::new()` and `push(item)` instead of `vec![item]`, the same
one-element vector). The returned `vec::IntoIter` is stated by its list (the Aeneas library's
`IntoIter` is the vector). No premise (a vector built from a `Single` has one element, one built
from a `Multiple` as many as the source vector). Placement: intermediate (called by
`validate_message`, `push_tool_use_ids`, `take_tool_result_ids` of O34), `Internal`. -/
theorem _root_.Theorems.model.SamplingContent.iter {T : Type} (self : model.SamplingContent T) :
    iter self ⦃ (result : alloc.vec.into_iter.IntoIter T) =>
      (result : alloc.vec.Vec T).val = contentItems self ⦄ :=
  rmcp.model.SamplingContent.iter_spec self

/--
info: 'Theorems.model.SamplingContent.iter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.iter

end rmcp.model.SamplingContent

namespace rmcp.model.SamplingMessageContentBlock

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::text`** (O11, intermediate)

`Text(TextContent::new(text))` (upstream lines 3055–3057): `Text { text: text_string, meta: None,
annotations: None }` (`TextContent::new`, `model/content.rs` lines 38–44). Premise: the caller's
conversion returns `text_string` (caller code). Placement: intermediate (called by `user_text`,
`assistant_text` and the `From<String>`, `From<&str>` impls), `Internal`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.text
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    model.SamplingMessageContentBlock.text coreconvertIntoT0StringInst text ⦃
      (result : model.SamplingMessageContentBlock) =>
      result = .Text { text := text_string, «meta» := none, annotations := none } ⦄ :=
  rmcp.model.SamplingMessageContentBlock.text_spec coreconvertIntoT0StringInst text text_string
    h_text_into

/--
info: 'Theorems.model.SamplingMessageContentBlock.text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.text

/-- **O11 failure companion**: if the caller's conversion fails with `e`, `text` fails with `e`
(the only fallible step, inside `TextContent::new`). Placement: `Internal`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.text_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (e : Error) (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    model.SamplingMessageContentBlock.text coreconvertIntoT0StringInst text = fail e :=
  rmcp.model.SamplingMessageContentBlock.text_fail coreconvertIntoT0StringInst text e h_text_into

/--
info: 'Theorems.model.SamplingMessageContentBlock.text_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.text_fail

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::tool_use`** (O12, intermediate)

`ToolUse(ToolUseContent::new(id, name, input))` (upstream lines 3059–3061): `ToolUse { id:
id_string, name: name_string, input, meta: None }` (`ToolUseContent::new`, `model/content.rs` lines
216–223: `id.into()` before `name.into()`). Premises: the two conversions return `id_string`,
`name_string` (caller code). Placement: intermediate (called by `assistant_tool_use`), `Internal`.
-/
theorem _root_.Theorems.model.SamplingMessageContentBlock.tool_use
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string name_string : String)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = ok name_string) :
    tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input ⦃
      (result : model.SamplingMessageContentBlock) =>
      result = .ToolUse { id := id_string, «name» := name_string, input, «meta» := none } ⦄ :=
  rmcp.model.SamplingMessageContentBlock.tool_use_spec coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst id «name» input id_string name_string h_id_into h_name_into

/--
info: 'Theorems.model.SamplingMessageContentBlock.tool_use' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.tool_use

/-- **O12 failure companion (`id`)**: if the conversion of `id` fails with `e`, `tool_use` fails
with `e` (`id` is converted first; `name` is not converted). Placement: `Internal`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.tool_use_fail_id {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = fail e) :
    tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input =
      fail e :=
  rmcp.model.SamplingMessageContentBlock.tool_use_fail_id coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst id «name» input e h_id_into

/--
info: 'Theorems.model.SamplingMessageContentBlock.tool_use_fail_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.tool_use_fail_id

/-- **O12 failure companion (`name`)**: if `id` converts and the conversion of `name` fails with
`e`, `tool_use` fails with `e`. Placement: `Internal`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.tool_use_fail_name {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string : String) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = fail e) :
    tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input =
      fail e :=
  rmcp.model.SamplingMessageContentBlock.tool_use_fail_name coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst id «name» input id_string e h_id_into h_name_into

/--
info: 'Theorems.model.SamplingMessageContentBlock.tool_use_fail_name' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.tool_use_fail_name

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::tool_result`** (O13,
intermediate)

`ToolResult(ToolResultContent::new(tool_use_id, content))` (upstream lines 3063–3065):
`ToolResult { meta: None, tool_use_id: tool_use_id_string, content, structured_content: None,
is_error: None }` (`ToolResultContent::new`, `model/content.rs` lines 227–235). Premise: the
conversion returns `tool_use_id_string` (caller code). Placement: intermediate (called by
`user_tool_result`), `Internal`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.tool_result
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock)
    (tool_use_id_string : String)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = ok tool_use_id_string) :
    tool_result coreconvertIntoT0StringInst tool_use_id content ⦃
      (result : model.SamplingMessageContentBlock) =>
      result =
        .ToolResult
          { «meta» := none, tool_use_id := tool_use_id_string, content,
            structured_content := none, is_error := none } ⦄ :=
  rmcp.model.SamplingMessageContentBlock.tool_result_spec coreconvertIntoT0StringInst tool_use_id
    content tool_use_id_string h_tool_use_id_into

/--
info: 'Theorems.model.SamplingMessageContentBlock.tool_result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.tool_result

/-- **O13 failure companion**: if the conversion of `tool_use_id` fails with `e`, `tool_result`
fails with `e`. Placement: `Internal`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.tool_result_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (tool_use_id : T0) (content : alloc.vec.Vec model.content.ContentBlock) (e : Error)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = fail e) :
    tool_result coreconvertIntoT0StringInst tool_use_id content = fail e :=
  rmcp.model.SamplingMessageContentBlock.tool_result_fail coreconvertIntoT0StringInst tool_use_id
    content e h_tool_use_id_into

/--
info: 'Theorems.model.SamplingMessageContentBlock.tool_result_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.tool_result_fail

end rmcp.model.SamplingMessageContentBlock

namespace rmcp.model.SamplingMessage

/-- **Spec theorem for `rmcp::model::SamplingMessage::new`** (O14, intermediate)

`SamplingMessage { role, content: SamplingContent::Single(content.into()), meta: None }` (upstream
lines 3069–3075). Premise: the caller's `Into<SamplingMessageContentBlock>` returns `block`
(caller code; any instance, the SDK's callers O16–O19 pass the identity). Placement: intermediate
(called by `user_text`, `assistant_text`, `user_tool_result`, `assistant_tool_use`), `Internal`. -/
theorem _root_.Theorems.model.SamplingMessage.new {T0 : Type}
    (coreconvertIntoT0SamplingMessageContentBlockInst :
      core.convert.Into T0 model.SamplingMessageContentBlock)
    (role : model.Role) (content : T0) (block : model.SamplingMessageContentBlock)
    (h_content_into : coreconvertIntoT0SamplingMessageContentBlockInst.into content = ok block) :
    new coreconvertIntoT0SamplingMessageContentBlockInst role content ⦃
      (result : model.SamplingMessage) =>
      result = { role, content := .Single block, «meta» := none } ⦄ :=
  rmcp.model.SamplingMessage.new_spec coreconvertIntoT0SamplingMessageContentBlockInst role content
    block h_content_into

/--
info: 'Theorems.model.SamplingMessage.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.new

/-- **O14 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`.
Placement: `Internal`. -/
theorem _root_.Theorems.model.SamplingMessage.new_fail {T0 : Type}
    (coreconvertIntoT0SamplingMessageContentBlockInst :
      core.convert.Into T0 model.SamplingMessageContentBlock)
    (role : model.Role) (content : T0) (e : Error)
    (h_content_into : coreconvertIntoT0SamplingMessageContentBlockInst.into content = fail e) :
    new coreconvertIntoT0SamplingMessageContentBlockInst role content = fail e :=
  rmcp.model.SamplingMessage.new_fail coreconvertIntoT0SamplingMessageContentBlockInst role content
    e h_content_into

/--
info: 'Theorems.model.SamplingMessage.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.new_fail

end rmcp.model.SamplingMessage

namespace rmcp.model.SamplingMessageContentBlock

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::try_from`**
(`TryFrom<ContentBlock>`, O23, intermediate)

By the variant (upstream lines 3131–3147): `Text`, `Image`, `Audio` are moved unchanged into the
same variant (`Ok`, with their `meta` and `annotations`); `Resource` gives `Err("Resource content
is not supported in sampling messages")` and `ResourceLink` `Err("ResourceLink content is not
supported in sampling messages")`, `&'static str` texts; no content block becomes a `ToolUse` or
`ToolResult` (recorded behaviour OR9). No premise. Placement: intermediate (called by O24),
`Internal`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from
    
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
          .Err (toStr "ResourceLink content is not supported in sampling messages") ⦄ :=
  rmcp.model.SamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from_spec
    content

/--
info: 'Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from

end rmcp.model.SamplingMessageContentBlock

namespace rmcp.model.CreateMessageRequestParams

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::validate_message`** (O34c,
private, patch-only)

`Err(e)` for the error `e` of the message (`messageError`: the first item, in order, that breaks
the role rule (a `ToolUse` outside an `Assistant` message, a `ToolResult` outside a `User`
message) gives its text; else, if the message holds a `ToolResult` and an item that is not one,
the mixing text), `Ok(())` if it has none (upstream lines 3314–3341, the body of the loop of
`validate`; patched lines 3376–3407, hunk V1: the same checks in the same order, `!(a == b)` for
`a != b`, `any` on `msg.content.iter()` instead of the collected vector). No premise. Placement:
patch-only, reached from O34 only; `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_message
    (msg : model.SamplingMessage) :
    validate_message msg ⦃ (result : core.result.Result Unit String) =>
      result =
        match messageError msg with
        | some e => .Err e
        | none => .Ok () ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_message_spec msg

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_message' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_message

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::validate_tool_use_result_balance`**
(O34a, private)

`balanceResult self.messages`: the balance pass from no pending id; an unmatched tool result gives
`Err("ToolResult with toolUseId '<id>' has no matching ToolUse")` with the id verbatim; otherwise
remaining ids give `Err("ToolUse with id(s) <ids> not balanced with ToolResult")` with the ids in
pending order in `Debug` form (`ExtModel.stringsDebug`; OR4, bug H52), and none gives `Ok(())`
(upstream lines 3350–3380; patched lines 3413–3420, hunk V2). Premise (B): `BalanceFits` (the
pending ids fit, Lean only; the error text fits in `isize::MAX` bytes). Placement: private, reached
from O34 only; `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance
    (self : model.CreateMessageRequestParams)
    (h_fits : BalanceFits self.messages.val) :
    validate_tool_use_result_balance self ⦃ (result : core.result.Result Unit String) =>
      result = balanceResult self.messages.val ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_tool_use_result_balance_spec self h_fits

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance

/-- **O34a failure companion (pending ids, Lean only)**: if the pending ids do not fit
(`¬ PendingFits` from no pending id), `validate_tool_use_result_balance` fails with
`maximumSizeExceeded` (the `Vec::push` of the Aeneas library; no Rust value gets there).
Complement of (B), first case. Placement: `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_pending
    (self : model.CreateMessageRequestParams)
    (h_pending : ¬ PendingFits [] self.messages.val) :
    validate_tool_use_result_balance self = fail .maximumSizeExceeded :=
  rmcp.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_pending self h_pending

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_pending

/-- **O34a failure companion (unmatched id over `usize::MAX` bytes, Lean only)**: if the pending
ids fit and the pass stops at an unmatched id of more than `usize::MAX` UTF-8 bytes,
`validate_tool_use_result_balance` fails with `maximumSizeExceeded` (the `String` deref of
`&tr.tool_use_id`). Complement of (B), second case. Placement: `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unmatched_id
    
    (self : model.CreateMessageRequestParams) (id : String)
    (h_pending : PendingFits [] self.messages.val)
    (h_unmatched : (collectPending [] self.messages.val).2 = some id)
    (h_id : ¬ UsizeFits id) :
    validate_tool_use_result_balance self = fail .maximumSizeExceeded :=
  rmcp.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unmatched_id self id
    h_pending h_unmatched h_id

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unmatched_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unmatched_id

/-- **O34a failure companion (unmatched text over `isize::MAX` bytes)**: if the pending ids fit and
the pass stops at an unmatched id of at most `usize::MAX` bytes whose unmatched text has more than
`isize::MAX` bytes, `validate_tool_use_result_balance` fails with `panic` (the models'
`ExtModel.growString`, which panics when the text would exceed `isize::MAX` bytes; Rust's amortized
growth may panic earlier, which is not modelled; such an id has at least `2^61` bytes, outside the
size convention of the models). Complement of (B), third case. Placement: `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unmatched_message
    
    (self : model.CreateMessageRequestParams) (id : String)
    (h_pending : PendingFits [] self.messages.val)
    (h_unmatched : (collectPending [] self.messages.val).2 = some id)
    (h_id : UsizeFits id) (h_message : ¬ MessageFits (unmatchedMessage id)) :
    validate_tool_use_result_balance self = fail .panic :=
  rmcp.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unmatched_message self
    id h_pending h_unmatched h_id h_message

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unmatched_message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unmatched_message

/-- **O34a failure companion (balance text over `isize::MAX` bytes)**: if the pending ids fit and
the pass ends without an unmatched id with the ids `ids` pending, whose balance text has more than
`isize::MAX` bytes (so `ids ≠ []`), `validate_tool_use_result_balance` fails with `panic` (the
models' `ExtModel.growString`, which panics when the text would exceed `isize::MAX` bytes, reachable
only with ids totalling at least about `isize::MAX / 6` bytes (≈ `2^60.4`) or about `isize::MAX / 4`
ids, far beyond the `2^57`-byte address space of `x86_64-unknown-linux-gnu`, since `Debug` escapes a
byte into up to 6; Rust's amortized growth may panic earlier, which is not modelled). Complement of
(B), fourth case. Placement: `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unbalanced_message
    
    (self : model.CreateMessageRequestParams) (ids : List String)
    (h_pending : PendingFits [] self.messages.val)
    (h_unbalanced : collectPending [] self.messages.val = (ids, none))
    (h_message : ¬ MessageFits (unbalancedMessage ids)) :
    validate_tool_use_result_balance self = fail .panic :=
  rmcp.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unbalanced_message
    self ids h_pending h_unbalanced h_message

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unbalanced_message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_tool_use_result_balance_fail_unbalanced_message

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::validate_messages`** (O34b,
private, patch-only)

`Err(e)` for the error of the first message, in order, that has one (`messagesError`), `Ok(())`
if none has (upstream line 3313, the loop of `validate` over the messages, with its early
`return`; patched lines 3422–3427, hunk V1). No premise. Placement: patch-only, reached from O34
only; `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_messages
    (messages : Slice model.SamplingMessage) :
    validate_messages messages ⦃ (result : core.result.Result Unit String) =>
      result =
        match messagesError messages.val with
        | some e => .Err e
        | none => .Ok () ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_messages_spec messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_messages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_messages

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::collect_pending`** (O34d,
private, patch-only)

The balance pass over `messages` from the pending ids given (`collectPending`): an `Assistant`
message appends its tool-use ids, a `User` message takes its tool results; the first unmatched id
stops the pass with `Err` of the unmatched text (`unmatchedMessage`) and the pending ids at that
point; otherwise `Ok(())` and the pending ids at the end (upstream lines 3352–3372, the loop over
the messages; patched lines 3429–3441, hunk V2). Premise (C): the pending ids fit
(`PendingFits`, Lean only) and an unmatched text fits (`MessageFits`). Placement: patch-only,
reached from O34 only; `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.collect_pending
    (messages : Slice model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String)
    (h_pending : PendingFits pending_tool_use_ids.val messages.val)
    (h_fits : ∀ id, (collectPending pending_tool_use_ids.val messages.val).2 = some id →
      MessageFits (unmatchedMessage id)) :
    collect_pending messages pending_tool_use_ids ⦃
      (result : core.result.Result Unit String × alloc.vec.Vec String) =>
      match collectPending pending_tool_use_ids.val messages.val with
      | (pending, none) => result.1 = .Ok () ∧ result.2.val = pending
      | (pending, some id) => result.1 = .Err (unmatchedMessage id) ∧ result.2.val = pending ⦄ :=
  rmcp.model.CreateMessageRequestParams.collect_pending_spec messages pending_tool_use_ids h_pending
    h_fits

/--
info: 'Theorems.model.CreateMessageRequestParams.collect_pending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.collect_pending

/-- **O34d failure companion (pending ids, Lean only)**: if the pending ids do not fit
(`¬ PendingFits`: some `Assistant` message's pushes, before the pass stops, take the pending vector
past `usize::MAX` entries), `collect_pending` fails with `maximumSizeExceeded` (the `Vec::push` of
the Aeneas library; no Rust value gets there). Complement of (C), first case. Placement:
`Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.collect_pending_fail_pending
    (messages : Slice model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String)
    (h_pending : ¬ PendingFits pending_tool_use_ids.val messages.val) :
    collect_pending messages pending_tool_use_ids = fail .maximumSizeExceeded :=
  rmcp.model.CreateMessageRequestParams.collect_pending_fail_pending messages pending_tool_use_ids
    h_pending

/--
info: 'Theorems.model.CreateMessageRequestParams.collect_pending_fail_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.collect_pending_fail_pending

/-- **O34d failure companion (unmatched id over `usize::MAX` bytes, Lean only)**: if the pending
ids fit and the pass stops at an unmatched id of more than `usize::MAX` UTF-8 bytes,
`collect_pending` fails with `maximumSizeExceeded` (the `String` deref of `&tr.tool_use_id`).
Complement of (C), second case. Placement: `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.collect_pending_fail_unmatched_id
    (messages : Slice model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String) (id : String)
    (h_pending : PendingFits pending_tool_use_ids.val messages.val)
    (h_unmatched : (collectPending pending_tool_use_ids.val messages.val).2 = some id)
    (h_id : ¬ UsizeFits id) :
    collect_pending messages pending_tool_use_ids = fail .maximumSizeExceeded :=
  rmcp.model.CreateMessageRequestParams.collect_pending_fail_unmatched_id messages
    pending_tool_use_ids id h_pending h_unmatched h_id

/--
info: 'Theorems.model.CreateMessageRequestParams.collect_pending_fail_unmatched_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.collect_pending_fail_unmatched_id

/-- **O34d failure companion (unmatched text over `isize::MAX` bytes)**: if the pending ids fit and
the pass stops at an unmatched id of at most `usize::MAX` bytes whose unmatched text has more than
`isize::MAX` bytes, `collect_pending` fails with `panic` (the models' `ExtModel.growString`, which
panics when the text would exceed `isize::MAX` bytes; Rust's amortized growth may panic earlier,
which is not modelled; such an id has at least `2^61` bytes, outside the size convention of the
models). Complement of (C), third case. Placement: `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.collect_pending_fail_unmatched_message
    (messages : Slice model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String) (id : String)
    (h_pending : PendingFits pending_tool_use_ids.val messages.val)
    (h_unmatched : (collectPending pending_tool_use_ids.val messages.val).2 = some id)
    (h_id : UsizeFits id) (h_message : ¬ MessageFits (unmatchedMessage id)) :
    collect_pending messages pending_tool_use_ids = fail .panic :=
  rmcp.model.CreateMessageRequestParams.collect_pending_fail_unmatched_message messages
    pending_tool_use_ids id h_pending h_unmatched h_id h_message

/--
info: 'Theorems.model.CreateMessageRequestParams.collect_pending_fail_unmatched_message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.collect_pending_fail_unmatched_message

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::push_tool_use_ids`** (O34e,
private, patch-only)

The pending ids with the `id` of each `ToolUse` item of `msg` appended, in order, duplicates
kept (`toolUseIds`; upstream lines 3354–3358, `pending_tool_use_ids.push(tu.id.clone())`; patched
lines 3443–3449, hunk V2). Premise (E): the result has at most `usize::MAX` entries (Lean only,
the bound of `Vec::push`). Placement: patch-only, reached from O34 only; `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.push_tool_use_ids
    (msg : model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String)
    (h_fits : pending_tool_use_ids.val.length + (toolUseIds (contentItems msg.content)).length ≤
      Usize.max) :
    push_tool_use_ids msg pending_tool_use_ids ⦃ (result : alloc.vec.Vec String) =>
      result.val = pending_tool_use_ids.val ++ toolUseIds (contentItems msg.content) ⦄ :=
  rmcp.model.CreateMessageRequestParams.push_tool_use_ids_spec msg pending_tool_use_ids h_fits

/--
info: 'Theorems.model.CreateMessageRequestParams.push_tool_use_ids' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.push_tool_use_ids

/-- **O34e failure companion (Lean only)**: if the pending ids and the message's tool-use ids
together exceed `usize::MAX` entries, `push_tool_use_ids` fails with `maximumSizeExceeded` (the
`Vec::push` of the Aeneas library; no Rust vector of `String`s gets there). Premise (Ē).
Placement: `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.push_tool_use_ids_fail
    (msg : model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String)
    (h_fits : Usize.max <
      pending_tool_use_ids.val.length + (toolUseIds (contentItems msg.content)).length) :
    push_tool_use_ids msg pending_tool_use_ids = fail .maximumSizeExceeded :=
  rmcp.model.CreateMessageRequestParams.push_tool_use_ids_fail msg pending_tool_use_ids h_fits

/--
info: 'Theorems.model.CreateMessageRequestParams.push_tool_use_ids_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.push_tool_use_ids_fail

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
theorem _root_.Theorems.model.CreateMessageRequestParams.take_tool_result_ids
    (msg : model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String)
    (h_fits : ∀ id, (takeToolResults pending_tool_use_ids.val (contentItems msg.content)).2 =
      some id → MessageFits (unmatchedMessage id)) :
    take_tool_result_ids msg pending_tool_use_ids ⦃
      (result : core.result.Result Unit String × alloc.vec.Vec String) =>
      match takeToolResults pending_tool_use_ids.val (contentItems msg.content) with
      | (pending, none) => result.1 = .Ok () ∧ result.2.val = pending
      | (pending, some id) => result.1 = .Err (unmatchedMessage id) ∧ result.2.val = pending ⦄ :=
  rmcp.model.CreateMessageRequestParams.take_tool_result_ids_spec msg pending_tool_use_ids h_fits

/--
info: 'Theorems.model.CreateMessageRequestParams.take_tool_result_ids' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.take_tool_result_ids

/-- **O34f failure companion (unmatched id over `usize::MAX` bytes, Lean only)**: if the tool
results of `msg` stop at an unmatched id of more than `usize::MAX` UTF-8 bytes,
`take_tool_result_ids` fails with `maximumSizeExceeded` (the `String` deref of `&tr.tool_use_id`;
no Rust `String` gets there). Complement of (T), first case. Placement: `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.take_tool_result_ids_fail_unmatched_id
    (msg : model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String) (id : String)
    (h_unmatched : (takeToolResults pending_tool_use_ids.val (contentItems msg.content)).2 =
      some id)
    (h_id : ¬ UsizeFits id) :
    take_tool_result_ids msg pending_tool_use_ids = fail .maximumSizeExceeded :=
  rmcp.model.CreateMessageRequestParams.take_tool_result_ids_fail_unmatched_id msg
    pending_tool_use_ids id h_unmatched h_id

/--
info: 'Theorems.model.CreateMessageRequestParams.take_tool_result_ids_fail_unmatched_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.take_tool_result_ids_fail_unmatched_id

/-- **O34f failure companion (unmatched text over `isize::MAX` bytes)**: if the tool results of
`msg` stop at an unmatched id of at most `usize::MAX` bytes whose unmatched text has more than
`isize::MAX` bytes, `take_tool_result_ids` fails with `panic` (the models' `ExtModel.growString`,
which panics when the text would exceed `isize::MAX` bytes; Rust's amortized growth may panic
earlier, which is not modelled; such an id has at least `2^61` bytes, outside the size convention of
the models). Complement of (T), second case. Placement: `Internal`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.take_tool_result_ids_fail_unmatched_message
    (msg : model.SamplingMessage)
    (pending_tool_use_ids : alloc.vec.Vec String) (id : String)
    (h_unmatched : (takeToolResults pending_tool_use_ids.val (contentItems msg.content)).2 =
      some id)
    (h_id : UsizeFits id) (h_message : ¬ MessageFits (unmatchedMessage id)) :
    take_tool_result_ids msg pending_tool_use_ids = fail .panic :=
  rmcp.model.CreateMessageRequestParams.take_tool_result_ids_fail_unmatched_message msg
    pending_tool_use_ids id h_unmatched h_id h_message

/--
info: 'Theorems.model.CreateMessageRequestParams.take_tool_result_ids_fail_unmatched_message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.take_tool_result_ids_fail_unmatched_message

end rmcp.model.CreateMessageRequestParams

namespace rmcp.model.ModelPreferences

/-- **Spec theorem for `rmcp::model::ModelPreferences::new`** (O35, intermediate)

Exactly the struct of upstream lines 3425–3432: `hints`, `cost_priority`, `speed_priority`,
`intelligence_priority` all `None`. No premise. Placement: intermediate (called by O40),
`Internal`. -/
theorem _root_.Theorems.model.ModelPreferences.new :
    new ⦃ (result : model.ModelPreferences) =>
      result =
        { hints := none, cost_priority := none, speed_priority := none,
          intelligence_priority := none } ⦄ :=
  rmcp.model.ModelPreferences.new_spec

/--
info: 'Theorems.model.ModelPreferences.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ModelPreferences.new

/-- **O40 = O35**: `ModelPreferences::default()` is `ModelPreferences::new()` (upstream lines
3459–3463), as computations. No premise. Placement: mentions the intermediate O35, `Internal`.
Its proof is expected to depend on the axioms `[propext, Quot.sound]` only (verify step of round
1). -/
theorem _root_.Theorems.model.ModelPreferences.default_eq_new :
    Insts.CoreDefaultDefault.default = new :=
  rmcp.model.ModelPreferences.default_eq_new

/--
info: 'Theorems.model.ModelPreferences.default_eq_new' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ModelPreferences.default_eq_new

end rmcp.model.ModelPreferences

/-! ## Tool-call API (D01–D11): D03 and the composition D07 ∘ D03 -/

namespace rmcp.model.CallToolResult

/-- **Spec theorem for `rmcp::model::CallToolResult::error`** (D03)

Exactly the struct of upstream lines 4299–4307: `result_type` `Some(ResultType::COMPLETE)`,
`content` the argument unchanged (any blocks, also none), `structured_content` `None`, `is_error`
`Some(true)`, `meta` `None` (DR6). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CallToolResult.error
    (content : alloc.vec.Vec model.content.ContentBlock) :
    CallToolResult.error content ⦃ (result : model.CallToolResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, content, structured_content := none,
          is_error := some true, «meta» := none } ⦄ :=
  rmcp.model.CallToolResult.error_spec content

/--
info: 'Theorems.model.CallToolResult.error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.error

/-- **D03 then D07 (DR3, bug H55)**: `CallToolResult::error(content).into_typed()` is the same
outcome as for `success(content)`: `serde_json::from_str` of the first block's text if it is
`Text(t)`, else `serde_json::from_value(Value::Null)`; the error flag `is_error: Some(true)` is not
read (upstream lines 4299–4307, 4375–4390; patched 4508–4513). Premise (S) for `content`. Placement:
top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.into_typed_error {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (content : alloc.vec.Vec model.content.ContentBlock)
    (h_text : ∀ t, content.val.head? = some (.Text t) → UsizeFits t.text) :
    (do
      let r ← CallToolResult.error content
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result =
        match content.val.head? with
        | some (.Text t) =>
          ExtModel.serdeJsonFromStr serde_coredeDeserializeOwnedInst.DeserializeInst
            (utf8Bytes t.text)
        | _ => ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst .Null ⦄ :=
  rmcp.model.CallToolResult.into_typed_error serde_coredeDeserializeOwnedInst content h_text

/--
info: 'Theorems.model.CallToolResult.into_typed_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.into_typed_error

end rmcp.model.CallToolResult

/-! ## Request/notification parameter builders (RP01–RP43): RP06, RP10, RP23, RP28, RP32, RP33 -/

namespace rmcp.model.ListResourcesResult

/-- **Spec theorem for `rmcp::model::ListResourcesResult::with_all_items`** (RP06)

Exactly the struct of the `paginated_result!` body, upstream lines 1947–1956 (expansion at lines
1982–1984; patched 1965–1974, 2000–2002): `result_type` `Some(ResultType::COMPLETE)`, `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (RPR4, bug H58), `resources` the argument unchanged
(empty allowed). No premise. Placement: intermediate (called by RP05 `Default`), `Internal`. -/
theorem _root_.Theorems.model.ListResourcesResult.with_all_items
    (items : alloc.vec.Vec model.resource.Resource) :
    with_all_items items ⦃ (result : model.ListResourcesResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, resources := items } ⦄ :=
  rmcp.model.ListResourcesResult.with_all_items_spec items

/--
info: 'Theorems.model.ListResourcesResult.with_all_items' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListResourcesResult.with_all_items

-- Moved here unchanged from `formal/specs/Specs/Model.lean` (decision MHD9a); the signed-off
-- docstring's "top-level" predates the move.
/-- **RP05 = RP06 applied to the empty vector**: `ListResourcesResult::default()` is
`with_all_items(Vec::new())`, as computations (`paginated_result!` body, lines 1940–1944; RPR3: not
the field-wise derived default, `result_type` is `Some(COMPLETE)`). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.ListResourcesResult.default_eq_with_all_items :
    Insts.CoreDefaultDefault.default =
      with_all_items (alloc.vec.Vec.new model.resource.Resource) :=
  rmcp.model.ListResourcesResult.default_eq_with_all_items

/--
info: 'Theorems.model.ListResourcesResult.default_eq_with_all_items' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListResourcesResult.default_eq_with_all_items

end rmcp.model.ListResourcesResult

namespace rmcp.model.ListResourceTemplatesResult

/-- **Spec theorem for `rmcp::model::ListResourceTemplatesResult::with_all_items`** (RP10)

Exactly the struct of the `paginated_result!` body, upstream lines 1947–1956 (expansion at lines
1991–1993; patched 1965–1974, 2009–2011): `result_type` `Some(ResultType::COMPLETE)`, `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (RPR4, bug H58), `resource_templates` the argument
unchanged (empty allowed). No premise. Placement: intermediate (called by RP09 `Default`),
`Internal`. -/
theorem _root_.Theorems.model.ListResourceTemplatesResult.with_all_items
    (items : alloc.vec.Vec model.resource.ResourceTemplate) :
    with_all_items items ⦃ (result : model.ListResourceTemplatesResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, resource_templates := items } ⦄ :=
  rmcp.model.ListResourceTemplatesResult.with_all_items_spec items

/--
info: 'Theorems.model.ListResourceTemplatesResult.with_all_items' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListResourceTemplatesResult.with_all_items

-- Moved here unchanged from `formal/specs/Specs/Model.lean` (decision MHD9a); the signed-off
-- docstring's "top-level" predates the move.
/-- **RP09 = RP10 applied to the empty vector**: `ListResourceTemplatesResult::default()` is
`with_all_items(Vec::new())`, as computations (`paginated_result!` body, lines 1940–1944; RPR3). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListResourceTemplatesResult.default_eq_with_all_items :
    Insts.CoreDefaultDefault.default =
      with_all_items (alloc.vec.Vec.new model.resource.ResourceTemplate) :=
  rmcp.model.ListResourceTemplatesResult.default_eq_with_all_items

/--
info: 'Theorems.model.ListResourceTemplatesResult.default_eq_with_all_items' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListResourceTemplatesResult.default_eq_with_all_items

end rmcp.model.ListResourceTemplatesResult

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
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.new
    (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    new subscription_id ⦃ (result : model.SubscriptionsListenResultMeta) =>
      ∃ v, NumberOrStringEncodes subscription_id v ∧
        result.entries = [("io.modelcontextprotocol/subscriptionId", v)] ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.new_spec subscription_id h_id

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.new

/-- **RP23 failure companion (Lean only)**: if `subscription_id` is `String(s)` and the bytes of
`s` are not UTF-8 (not (U)), `new` fails with `undef` (the `str::to_owned` model in the encoding,
line 2487; patched `prim::request_id_to_value`, `ExtModel.encodeNumberOrString`). No Rust `str`
is like that. With `new_spec` this covers every input. Placement: `Internal` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.new_fail
    (subscription_id : model.NumberOrString) (s : alloc.rcs.arc.Arc Str)
    (h_string : subscription_id = .String s) (h_bad : ¬ ExtModel.IsUtf8 s.data.val) :
    new subscription_id = fail .undef :=
  rmcp.model.SubscriptionsListenResultMeta.new_fail subscription_id s h_string h_bad

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.new_fail

-- Moved here unchanged from `formal/specs/Specs/Model.lean` (decision MHD9a); the signed-off
-- docstring's "top-level" predates the move.
/-- **RP24 ∘ RP23**: `SubscriptionsListenResultMeta::new(id).subscription_id()` is `Some(id)`
(upstream lines 2483–2490, 2493–2497; the `NumberOrString` encoding of `into_json_value` decodes
back to the id: a number to the same `i64`, a string to the same text). Premise (U) on the id.
Placement: top-level, `Specs` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.subscription_id_new
    (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← new subscription_id
      model.SubscriptionsListenResultMeta.subscription_id m) ⦃
      (result : Option model.NumberOrString) =>
      result = some subscription_id ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.subscription_id_new subscription_id h_id

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.subscription_id_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.subscription_id_new

end rmcp.model.SubscriptionsListenResultMeta

namespace rmcp.model.SubscriptionsListenResult

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResult::new`** (RP28)

Exactly the struct of upstream lines 2583–2588 (patched 2630–2635): `result_type`
`ResultType::COMPLETE` (not an `Option` in this type), `meta` the argument unchanged (no check that
it holds a decodable subscription id, RPR10, bug H60). No premise. Placement: intermediate (called
by RP29 `complete`), `Internal`. -/
theorem _root_.Theorems.model.SubscriptionsListenResult.new
    («meta» : model.SubscriptionsListenResultMeta) :
    new «meta» ⦃ (result : model.SubscriptionsListenResult) =>
      result = { result_type := model.ResultType.COMPLETE, «meta» } ⦄ :=
  rmcp.model.SubscriptionsListenResult.new_spec «meta»

/--
info: 'Theorems.model.SubscriptionsListenResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResult.new

-- Moved here unchanged from `formal/specs/Specs/Model.lean` (decision MHD9a); the signed-off
-- docstring's "top-level" predates the move.
/-- **RP29 = RP28 ∘ RP23**: `complete(id)` is `new(SubscriptionsListenResultMeta::new(id))`, as
computations, for every id (upstream lines 2591–2593; also when the encoding fails, both sides
then fail alike; RPR10, bug H60). No premise. Placement: top-level, `Specs` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResult.complete_eq_new
    (subscription_id : model.NumberOrString) :
    complete subscription_id =
      (do
        let m ← model.SubscriptionsListenResultMeta.new subscription_id
        new m) :=
  rmcp.model.SubscriptionsListenResult.complete_eq_new subscription_id

/--
info: 'Theorems.model.SubscriptionsListenResult.complete_eq_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResult.complete_eq_new

end rmcp.model.SubscriptionsListenResult

namespace rmcp.model.ListPromptsResult

-- Moved here unchanged from `formal/specs/Specs/Model.lean` (decision RTD7); the signed-off
-- docstring's "top-level" predates the move.
/-- **Spec theorem for `rmcp::model::ListPromptsResult::default`** (RP32, `Default`)

The hand-written `Default` of the `paginated_result!` body, upstream lines 1940–1944
(`Self::with_all_items(Default::default())`; expansion at lines 2643–2645; patched 1958–1962):
`result_type` `Some(ResultType::COMPLETE)` (not `None`, RPR3), `meta`, `next_cursor`, `ttl_ms`
and `cache_scope` `None` (RPR4, bug H58), `prompts` empty (`Vec::new()`). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.ListPromptsResult.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ListPromptsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none,
          prompts := alloc.vec.Vec.new model.prompt.Prompt } ⦄ :=
  rmcp.model.ListPromptsResult.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.ListPromptsResult.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListPromptsResult.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::ListPromptsResult::with_all_items`** (RP33)

Exactly the struct of the `paginated_result!` body, upstream lines 1947–1956 (expansion at lines
2643–2645; patched 1965–1974, 2690–2692): `result_type` `Some(ResultType::COMPLETE)`, `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (RPR4, bug H58), `prompts` the argument unchanged
(empty allowed). No premise. Placement: intermediate (called by RP32 `Default`), `Internal`. -/
theorem _root_.Theorems.model.ListPromptsResult.with_all_items
    (items : alloc.vec.Vec model.prompt.Prompt) :
    with_all_items items ⦃ (result : model.ListPromptsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, prompts := items } ⦄ :=
  rmcp.model.ListPromptsResult.with_all_items_spec items

/--
info: 'Theorems.model.ListPromptsResult.with_all_items' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListPromptsResult.with_all_items

-- Moved here unchanged from `formal/specs/Specs/Model.lean` (decision MHD9a); the signed-off
-- docstring's "top-level" predates the move.
/-- **RP32 = RP33 applied to the empty vector**: `ListPromptsResult::default()` is
`with_all_items(Vec::new())`, as computations (`paginated_result!` body, lines 1940–1944; RPR3). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListPromptsResult.default_eq_with_all_items :
    Insts.CoreDefaultDefault.default = with_all_items (alloc.vec.Vec.new model.prompt.Prompt) :=
  rmcp.model.ListPromptsResult.default_eq_with_all_items

/--
info: 'Theorems.model.ListPromptsResult.default_eq_with_all_items' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListPromptsResult.default_eq_with_all_items

end rmcp.model.ListPromptsResult

/-! ## Second half of `model.rs` (MH01–MH39): MH06, MH10, MH11, MH15, MH20, MH24 and the
statements that mention them -/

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
theorem _root_.Theorems.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from
    (value : model.ElicitRequestParamsWire) :
    try_from value ⦃ (result : core.result.Result model.ElicitRequestParams
      serde_json.error.Error) =>
      result = .Ok (match value with
        | .Form «meta» message requested_schema =>
          .FormElicitationParams «meta» message requested_schema
        | .Url «meta» message url elicitation_id =>
          .UrlElicitationParams «meta» message url elicitation_id
        | .LegacyForm «meta» message requested_schema =>
          .FormElicitationParams «meta» message requested_schema) ⦄ :=
  rmcp.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from_spec
    value

/--
info: 'Theorems.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from

/-- **MH06, `LegacyForm` = `Form`**: the mode-less legacy wire form converts exactly as the tagged
form with the same fields, as computations (the or-pattern of upstream lines 3956–3964, MHR6). No
premise. Placement: internal, `Internal`. -/
theorem _root_.Theorems.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from_legacyForm
    («meta» : Option model.meta.RequestMetaObject) (message : String)
    (requested_schema : model.elicitation_schema.ElicitationSchema) :
    try_from (.LegacyForm «meta» message requested_schema) =
      try_from (.Form «meta» message requested_schema) :=
  rmcp.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from_legacyForm
    «meta» message requested_schema

/--
info: 'Theorems.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from_legacyForm' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from_legacyForm

end rmcp.model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError

namespace rmcp.model.ListToolsResult

-- Moved here unchanged from `formal/specs/Specs/Model.lean` (decision RTD7); the signed-off
-- docstring's "top-level" predates the move.
/-- **Spec theorem for `rmcp::model::ListToolsResult::default`** (MH10, `Default`)

The hand-written `Default` of the `paginated_result!` body, upstream lines 1940–1944
(`Self::with_all_items(Default::default())`; expansion at lines 4398–4402; patched 1958–1962):
`result_type` `Some(ResultType::COMPLETE)` (not `None`, MHR11), `meta`, `next_cursor`, `ttl_ms` and
`cache_scope` `None` (MHR4, bug H58), `tools` empty (`Vec::new()`). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.ListToolsResult.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ListToolsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, tools := alloc.vec.Vec.new model.tool.Tool } ⦄ :=
  rmcp.model.ListToolsResult.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.ListToolsResult.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListToolsResult.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::ListToolsResult::with_all_items`** (MH11)

Exactly the struct of the `paginated_result!` body, upstream lines 1947–1956 (expansion at lines
4398–4402; patched 1965–1974, 4535–4539): `result_type` `Some(ResultType::COMPLETE)`, `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (MHR4, extends bug H58), `tools` the argument
unchanged (empty allowed, tools not checked). No premise. Placement: intermediate (called by MH10
`Default`), `Internal`. -/
theorem _root_.Theorems.model.ListToolsResult.with_all_items
    (items : alloc.vec.Vec model.tool.Tool) :
    with_all_items items ⦃ (result : model.ListToolsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, tools := items } ⦄ :=
  rmcp.model.ListToolsResult.with_all_items_spec items

/--
info: 'Theorems.model.ListToolsResult.with_all_items' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListToolsResult.with_all_items

end rmcp.model.ListToolsResult

namespace rmcp.model.GetPromptResult

/-- **Spec theorem for `rmcp::model::GetPromptResult::new`** (MH15)

Exactly the struct of upstream lines 4567–4574 (patched 4712–4719): `result_type`
`Some(ResultType::COMPLETE)`, `description` and `meta` `None`, `messages` the argument unchanged
(empty allowed). No premise. Placement: intermediate (called by MH14 `Default`), `Internal`. -/
theorem _root_.Theorems.model.GetPromptResult.new
    (messages : alloc.vec.Vec model.prompt.PromptMessage) :
    new messages ⦃ (result : model.GetPromptResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, description := none, messages,
          «meta» := none } ⦄ :=
  rmcp.model.GetPromptResult.new_spec messages

/--
info: 'Theorems.model.GetPromptResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptResult.new

end rmcp.model.GetPromptResult

namespace rmcp.model.TaskStatusNotificationParams

/-- **Spec theorem for `rmcp::model::TaskStatusNotificationParams::new`** (MH20)

Exactly the struct of upstream lines 4712–4714 (patched 4857–4859): `meta` `None`, `task` the
argument unchanged (its status not compared with its payload; the `InputRequest`s it may hold are
moved, decision QD1). No premise. Placement: intermediate (called by MH22), `Internal`. -/
theorem _root_.Theorems.model.TaskStatusNotificationParams.new (task : model.task.DetailedTask) :
    new task ⦃ (result : model.TaskStatusNotificationParams) =>
      result = { «meta» := none, task } ⦄ :=
  rmcp.model.TaskStatusNotificationParams.new_spec task

/--
info: 'Theorems.model.TaskStatusNotificationParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.TaskStatusNotificationParams.new

end rmcp.model.TaskStatusNotificationParams

namespace rmcp.model.ListSkillsResult

/-- **Spec theorem for `rmcp::model::ListSkillsResult::with_all_items`** (MH24)

Exactly the struct of the `paginated_result!` body, upstream lines 1947–1956 (expansion at lines
4753–4755; patched 1965–1974, 4898–4900): `result_type` `Some(ResultType::COMPLETE)`, `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (MHR4, extends bug H58), `skills` the argument
unchanged (empty allowed; not validated, unlike the server handler's `validate_skills`). No
premise. Placement: intermediate (called by MH23 `Default`), `Internal`. -/
theorem _root_.Theorems.model.ListSkillsResult.with_all_items
    (items : alloc.vec.Vec model.skill.Skill) :
    with_all_items items ⦃ (result : model.ListSkillsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none, skills := items } ⦄ :=
  rmcp.model.ListSkillsResult.with_all_items_spec items

/--
info: 'Theorems.model.ListSkillsResult.with_all_items' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListSkillsResult.with_all_items

end rmcp.model.ListSkillsResult

namespace rmcp.model.ListToolsResult

/-- **MH10 = MH11 applied to the empty vector**: `ListToolsResult::default()` is
`with_all_items(Vec::new())`, as computations (`paginated_result!` body, lines 1940–1944; MHR11).
No premise. Placement: mentions the intermediate MH11, `Internal`. -/
theorem _root_.Theorems.model.ListToolsResult.default_eq_with_all_items :
    Insts.CoreDefaultDefault.default = with_all_items (alloc.vec.Vec.new model.tool.Tool) :=
  rmcp.model.ListToolsResult.default_eq_with_all_items

/--
info: 'Theorems.model.ListToolsResult.default_eq_with_all_items' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListToolsResult.default_eq_with_all_items

end rmcp.model.ListToolsResult

namespace rmcp.model.GetPromptResult

/-- **MH14 = MH15 applied to the empty vector**: `GetPromptResult::default()` is
`GetPromptResult::new(Vec::new())`, as computations (upstream lines 4559–4563; MHR11). No premise.
Placement: mentions the intermediate MH15, `Internal`. -/
theorem _root_.Theorems.model.GetPromptResult.default_eq_new :
    Insts.CoreDefaultDefault.default = new (alloc.vec.Vec.new model.prompt.PromptMessage) :=
  rmcp.model.GetPromptResult.default_eq_new

/--
info: 'Theorems.model.GetPromptResult.default_eq_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptResult.default_eq_new

end rmcp.model.GetPromptResult

namespace rmcp.model.TaskStatusNotificationParams

/-- **MH22 = MH20**: `TaskStatusNotificationParams::from(task)` is `new(task)`, as computations
(upstream lines 4722–4726). No premise. Placement: mentions the intermediate MH20, `Internal`. -/
theorem _root_.Theorems.model.TaskStatusNotificationParams.from_eq_new
    (task : model.task.DetailedTask) :
    Insts.CoreConvertFromDetailedTask.from task = new task :=
  rmcp.model.TaskStatusNotificationParams.from_eq_new task

/--
info: 'Theorems.model.TaskStatusNotificationParams.from_eq_new' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.TaskStatusNotificationParams.from_eq_new

end rmcp.model.TaskStatusNotificationParams

namespace rmcp.model.ListSkillsResult

/-- **MH23 = MH24 applied to the empty vector**: `ListSkillsResult::default()` is
`with_all_items(Vec::new())`, as computations (`paginated_result!` body, lines 1940–1944; MHR11).
No premise. Placement: mentions the intermediate MH24, `Internal`. -/
theorem _root_.Theorems.model.ListSkillsResult.default_eq_with_all_items :
    Insts.CoreDefaultDefault.default = with_all_items (alloc.vec.Vec.new model.skill.Skill) :=
  rmcp.model.ListSkillsResult.default_eq_with_all_items

/--
info: 'Theorems.model.ListSkillsResult.default_eq_with_all_items' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListSkillsResult.default_eq_with_all_items

end rmcp.model.ListSkillsResult

namespace rmcp.model.ServerResult

-- Moved here unchanged from `formal/specs/Specs/Model.lean` (decision RTD7); the signed-off
-- docstring's "top-level" predates the move.
/-- **MH37 ∘ MH10**: filling `ListToolsResult(ListToolsResult::default())` gives `ttl_ms: Some(0)`
and `cache_scope: Some(Private)` (the server handler's compensation of MHR4, bug H58, for a
`2026-07-28` peer, `handler/server.rs` lines 315–318; `model.rs` lines 5138–5139). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.fill_missing_cache_hints_listToolsResult_default :
    (do
      let r ← model.ListToolsResult.Insts.CoreDefaultDefault.default
      fill_missing_cache_hints (.ListToolsResult r)) ⦃ (result : model.ServerResult) =>
      result = .ListToolsResult
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := some 0#u64, cache_scope := some .Private,
          tools := alloc.vec.Vec.new model.tool.Tool } ⦄ :=
  rmcp.model.ServerResult.fill_missing_cache_hints_listToolsResult_default

/--
info: 'Theorems.model.ServerResult.fill_missing_cache_hints_listToolsResult_default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.fill_missing_cache_hints_listToolsResult_default

end rmcp.model.ServerResult

/-! ## `handler/server` and version negotiation (HS01–HS15): HS05 -/

namespace rmcp.model.ErrorData

/-- **Spec theorem for `rmcp::model::ErrorData::unsupported_protocol_version`** (HS05)

Exactly the error with code `UNSUPPORTED_PROTOCOL_VERSION` (`-32022`, `model.rs` line 636), the
borrowed message `"Unsupported protocol version"` and the data
`Some(ExtModel.unsupportedProtocolVersionData requested supported)` (lines 692–704; patched lines
707–718 and the `prim` function of hunk J1, patched lines 3802–3810), the opaque value of the
`json!` object `{"requested": requested, "supported": supported}` (no-content rule, HSD3: nothing
is stated about its fields). No premise; no failure (the `json!` of version strings does not fail).

Recorded behaviour HSR6 (Rust evidence only, the data is opaque): the data echoes the requested
version string verbatim (patch-02 test `hs_unsupported_protocol_version`: `"x \"y\""` is
serialized as `"requested":"x \"y\""`). Through HS04 the requested version is the client's
`protocolVersion`, an arbitrary string. Agent-safety note: a gateway or host that shows JSON-RPC
error data to an LLM shows a client-chosen string, labelled as server data; it is not a server
statement. Placement: internal (intermediate: called by HS04, patched line 489). Restated as
`Theorems.model.ErrorData.unsupported_protocol_version`. -/
theorem _root_.Theorems.model.ErrorData.unsupported_protocol_version
    (requested : model.ProtocolVersion) (supported : Slice model.ProtocolVersion) :
    unsupported_protocol_version requested supported ⦃ (result : model.ErrorData) =>
      result =
        { code := model.ErrorCode.UNSUPPORTED_PROTOCOL_VERSION,
          message := .Borrowed (toStr "Unsupported protocol version"),
          data := some (ExtModel.unsupportedProtocolVersionData requested supported.val) } ⦄ :=
  rmcp.model.ErrorData.unsupported_protocol_version_spec requested supported

/--
info: 'Theorems.model.ErrorData.unsupported_protocol_version' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ErrorData.unsupported_protocol_version

end rmcp.model.ErrorData
