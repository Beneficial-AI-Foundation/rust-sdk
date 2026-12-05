/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Model.JsonRpcMessage
import Proofs.Model.SamplingContent
import Proofs.Model.Reference
import Proofs.Model.Completion
import Proofs.Model.Subscriptions
import Proofs.Model.Initialization
import Proofs.Model.Sampling
import Proofs.Model.ToolCall
import Proofs.Model.ReqParams
import Proofs.Model.ModelRest

@[expose] public section

/-!
# Spec file for crates/rmcp/src/model.rs (M01–M05, M09–M14, C03; completion, subscription,
initialization, sampling and tool-call API; request/notification parameter builders; second
half of `model.rs`)

Summary (one row per theorem below; index of all guarantees: `formal/specs/README.md`). A row
about a call `f x ⦃ r => P r ⦄` says that the call does not panic and that its result satisfies
the guarantee; rows written "a = b" are equations between computations of the translated code.

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| M01 | `JsonRpcMessage::into_request` | `Some((p, id))` iff it is request `p`, `id` | none |
| M02 | `JsonRpcMessage::into_response` | `Some((r, id))` iff it is response `r`, `id` | none |
| M03 | `JsonRpcMessage::into_notification` | `Some(n)` iff it is notification `n` | none |
| M04 | `JsonRpcMessage::into_error` | `Some((e, id))` iff it is error `e`, optional `id` | none |
| M05 | `JsonRpcMessage::into_result` | response: `(Ok, Some id)`; error: `(Err, id)`; (c) | none |
| M09 | `SamplingContent::into_vec` | `Single(x)` gives `[x]`, `Multiple(v)` gives `v` | none |
| M10 | `SamplingContent::is_empty` | `false` for `Single`; else `true` iff `v` empty | none |
| M11 | `SamplingContent::len` | 1 for `Single`; `v.len()` for `Multiple(v)` | none |
| M12 | `SamplingContent::first` | `Some(x)` for `Single(x)`; `Multiple(v)`: first of `v` | none |
| M13 | `Reference::as_prompt_name` | prompt: `Some` of its name's bytes; else `None` | (a) |
| M13 | `…::as_prompt_name` (`_fail`) | name over `usize::MAX` bytes: fails (Lean only) | (b) |
| M14 | `Reference::as_resource_uri` | resource: `Some` of its URI's bytes; else `None` | (a) |
| M14 | `…::as_resource_uri` (`_fail`) | URI over `usize::MAX` bytes: fails (Lean only) | (b) |
| joint | `is_empty`, `len` | `is_empty()` = `len() == 0` | none |
| joint | `first`, `into_vec` | `first()` = head of `into_vec()` | none |
| joint | `len`, `into_vec` | `len()` = `into_vec().len()` | none |
| joint | `into_request` … `into_error` | the four succeed; exactly one returns `Some` | none |
| C03 | `into_result` | = `into_response` as `(Ok, Some id)`, else `into_error` | none |

(a) the name or URI has at most `usize::MAX` UTF-8 bytes (always true of a Rust `String`; the
Lean `String` model needs it). (b) the name or URI has more than `usize::MAX` bytes; the `_fail`
rows describe the Lean model, not a Rust behaviour. "joint": a joint lemma of plan Section 16.1.
C03 in full: `into_result` is `into_response` mapped to `(Ok(r), Some(id))`, or else `into_error`
mapped to `(Err(e), id)`. (c) `None` exactly for a request or a notification.

This file holds only the public API of `model.rs` (functions `pub` in upstream rmcp; human
decision 2026-11-24). The `pub(crate)` functions M06 `NumberOrString::numeric_string_value` and
M07 `NumberOrString::matches_response_id` are in `formal/proofs/Proofs/Internal/Model.lean`.

Statements of the public Phase 2 targets of `model.rs` (plan Section 16.1), each restated as a
theorem `Theorems.model.<Type>.<function>` proved by the spec theorem in `Proofs/Model/<Type>.lean`
and followed by the assumptions its proof depends on, checked by `#print axioms` under
`#guard_msgs`. M08 (`model/task.rs`) is in `Specs/Model/Task.lean`. Signed off by the spec owner
on 2026-11-24 (S24/S25 spec cycle, `STATUS.md` at 9047c72); the signed-off statements are the ones
in this project file.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (widened for
Phase 2, plan Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan
Section 1). Aeneas `nightly-2026.11.28-b434e6e` (until 2026-11-29 `nightly-2026.11.24-fb44cb4`,
until 2026-11-24 `nightly-2026.08.20-5d08da4`). Line numbers refer to upstream `7caec76`, unmodified
(plan Section 13); the generated `Source:` lines of `model.rs` are two higher (patch 01).

Definitions used: `Defs.JsonRpc` (`kind`, `MessageKind`, `request`, `response`, `notification`,
`error`) and `Defs.Bytes` (`Defs.utf8Bytes`).

External models used (`trusted/Rmcp/FunsExternal.lean`): M13/M14 use the `String` deref model
(line 706), which fails with `maximumSizeExceeded` for a Lean `String` of more than `Usize.max`
bytes (no Rust `String` is), hence their size premises and `_fail` companions; M10 uses
`Vec::is_empty` (`alloc.vec.Vec.is_empty`; until 2026-11-24 a project model, since the Aeneas
upgrade the Aeneas library's definition) and M12 `<[T]>::first` (`core.slice.Slice.first`,
line 799). No statement reaches a native-code assumption (`…_native.decide.ax_<n>`); none
exists since the Aeneas upgrade of 2026-11-24. 13 of the 18 `#print axioms` lists below changed
in that upgrade (standard axioms added), re-signed by the spec owner in the batch of 2026-11-24.

From the Aeneas library (`Aeneas/Std/Vec.lean`; definitions, not trusted models): M09 uses
`<[T]>::into_vec` (`alloc.slice.Slice.into_vec`), M11 `Vec::len` (`alloc.vec.Vec.len`) and M12
`Vec::deref` (`alloc.vec.Vec.deref`).

Statements here, in Rust source order: the 4 `ProtocolVersion` statements of the initialization and
discovery API (I03, I04, each with its failure companion, lines 230–269; section "Initialization and
discovery API (I01–I35)" below), M01 (819), M02 (825), M03 (831), M04 (837), M05 (843), the 39
non-composition statements of I05–I35 (lines 1250–1754, in the order of that section's table), the
26 top-level non-composition statements of RP01–RP22 of the request/notification parameter builders
(lines 1770–2228; section "Request/notification parameter builders (RP01–RP43)" below, each function
with its failure companion), the 18 non-composition statements of the subscription filter API
(section "Subscription filter API (Z01–Z13)" below; Z01–Z13, lines 2261–2456, Z09 and Z10 each
followed by their failure companions), the 26 top-level non-composition statements of RP24–RP43 of
the request/notification parameter builders (lines 2493–2828), the 3 `ToolChoice` statements of the
sampling API (O01–O03, lines 2895–2911; section "Sampling API (O01–O45)" below), M09 (2926), M10
(2934), M11 (2942), the sampling API's O04 (2951), M12 (2958), the 43 non-composition statements of
O06–O41 (lines 2977–3488, in the order of that section's table: each function with its failure
companions, O34 also with its `Ok` corollary), M13 (3741, with `as_prompt_name_fail`), M14 (3749,
with `as_resource_uri_fail`), with the 35 non-composition statements of the completion API (section
"Completion API (F01–F21)" below) at their place in the source: F01–F17 (lines 3511–3733, each with
its failure companions, corollaries and boundary statements) between O41 and M13, and F18–F21 (lines
3765–3806) after M14, then the 44 top-level non-composition statements of the second half of
`model.rs` (MH01–MH39, lines 3835–5165; section "Second half of `model.rs` (MH01–MH39)" below, each
function with its failure companion) interleaved in source order with the 16 non-composition
statements of the tool-call API (D01–D11, lines 4228–4460; section "Tool-call API (D01–D11)" below,
each function with its failure companion) and the 6 statements of the sampling API's O42–O45 (lines
4501–4532): the 10 statements of MH01–MH09 (lines 3835–4112) before D01, the 10 of D01–D07, the 3 of
MH10, MH12, MH13 (the `ListToolsResult` expansion, lines 4398–4402) between D07 and D08, the 6 of
D08–D11, the 6 of O42–O45, and the 31 of MH14–MH39 (lines 4559–5165) after O45. The compositions
come last: the joint lemmas of plan Section 16.1 (`SamplingContent.is_empty_eq_len_eq_zero`,
`SamplingContent.first_eq_head?_into_vec`, `SamplingContent.len_eq_len_into_vec`,
`JsonRpcMessage.exactly_one_some`), the composition theorem C03 `into_result_eq` (plan Section 16.4,
proved in `Proofs/Model/JsonRpcMessage.lean`), the 8 top-level compositions of the completion API,
the 8 compositions of the subscription filter API, the 8 top-level compositions of the
initialization and discovery API and the 18 top-level corollaries, concrete vectors and compositions
of the sampling API (O34's corollary `validate_eq_ok_of_no_tool_items`, the 12 vectors of O34 and 5
compositions, in the order of that section's table) and the 10 corollary, concrete vectors and
compositions of the tool-call API (D07's corollary `into_typed_of_structured_content_eq_some`, the 2
vectors of D04/D05 and 7 compositions, in the order of that section's table), the 8 top-level
corollaries and compositions of the request/notification parameter builders (the 2 corollaries of
RP24 and RP26 under "every key fits" and 6 compositions, in the order of that section's table) and
the 28 top-level corollaries and compositions of the second half of `model.rs` (8 corollaries and 20
compositions, in the order of that section's table; section "Corollaries and compositions of the
second half of `model.rs` (MH01–MH39)" below).

Not translated (outside the Phase 2 scope, plan Section 13, "Not claimed"): every other item of
`model.rs` except the completion API (F01–F21, below), the subscription filter API (Z01–Z13, Z03a,
below), the initialization and discovery API (I01–I35, I04a, I04b, I16a, I17a, below), the sampling
API (O01–O45, O34a–O34f, below), the tool-call API (D01–D11, below), the request/notification
parameter builders (RP01–RP43, below) and the second half of `model.rs` (MH01–MH39, below). Besides
the thirteen `model.rs` targets (M06/M07 are in `formal/proofs/Proofs/Internal/Model.lean`), the
translation contains the derived `PartialEq` of `NumberOrString` (line 304), which M07 calls; no
statement is about it.

## Completion API (F01–F21)

The 21 targets of the section "COMPLETION AND AUTOCOMPLETE" of `model.rs` (upstream lines
3491–3813): `CompletionContext` (F01–F04), `CompleteRequestParams` (F05, F06), `CompletionInfo`
(F07–F12), `CompleteResult` (F13, F14), `Reference` (F15–F17), `ResourceTemplateReference` (F18),
`PromptReference` (F19, F20) and `ArgumentInfo` (F21). Signed off by the spec owner on 2026-12-01
(decision FS1) and proved in `formal/proofs/Proofs/Model/Completion.lean`; the theorem docstrings
below are the signed-off text, with the bug numbers of decision FS2 added. The 43 top-level
statements are restated below (in source order, see "Statements here"), each as
`Theorems.model.<Type>.<name>`, where `<name>` is the spec theorem's name without `_spec`
(`get_argument_spec_of_keys_fit` becomes `get_argument_of_keys_fit`); the 5 that mention the
intermediate F07 `CompletionInfo::new` (called by F08, F09) or F14 `CompleteResult::new` (called by
F13) are in `formal/proofs/Proofs/Internal/Model.lean`.

F07 `CompletionInfo::new` (upstream 3603–3616, patched 3605–3617), F08 `with_all_values`
(upstream 3619–3626, patched 3620–3627), F09 `with_pagination` (upstream 3629–3640, patched
3630–3641) and F12 `validate` (upstream 3653–3662, patched 3654–3662) are translated through hunk
F1 of translation patch 15 (linkage `patch-15`), which moves the `format!` of the error message
into `prim::too_many_values_message` (patched lines 3668–3670); the other 17 from the unmodified
source (`ORIGINAL`). Line numbers are upstream `7caec76` unless marked "patched"; the patched copy
is `.llbc/work/crates/rmcp/src/model.rs`. Definitions used: `Defs.utf8Bytes` (`Defs.Bytes`),
`Defs.Task.resultTypeBytes` and `Defs.Task.resultTypeComplete` (`Defs.Task`; F13, F14) and
`Defs.Skill.UsizeFits` (`Defs.Skill`; F03).

| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| F01 | `CompletionContext::new` | `CompletionContext.new_spec` | `{arguments: None}` | none | Specs |
| F02 | `CompletionContext::with_arguments` | `CompletionContext.with_arguments_spec` | `{arguments: Some(map)}`, the map unchanged (R6) | none | Specs |
| F03 | `CompletionContext::get_argument` | `CompletionContext.get_argument_spec` | `None` without a map; else the value of the first entry whose key has the bytes of `name` (R5) | reached keys fit | Specs |
| F03 | `CompletionContext::get_argument` | `CompletionContext.get_argument_fail` | a key over `usize::MAX` bytes reached before a match: `fail maximumSizeExceeded` (Lean only) | its negation | Specs |
| F03 | `CompletionContext::get_argument` | `CompletionContext.get_argument_spec_of_keys_fit` | as `get_argument_spec` | every key fits | Specs |
| F03 | `CompletionContext::get_argument` | `CompletionContext.get_argument_spec_of_val_eq_utf8Bytes` | for `name` with the bytes of `k : String`: the first entry with key `k` (predicate `decide (e.1 = k)`) | reached keys fit, `name.val = utf8Bytes k` | Specs |
| F04 | `CompletionContext::has_arguments` | `CompletionContext.has_arguments_spec` | `true` iff `Some(m)` with `m` non-empty (R6) | none | Specs |
| F05 | `CompleteRequestParams::new` | `CompleteRequestParams.new_spec` | `{meta: None, ref, argument, context: None}` | none | Specs |
| F06 | `CompleteRequestParams::with_context` | `CompleteRequestParams.with_context_spec` | `context := Some(c)`, others unchanged (R9) | none | Specs |
| F07 | `CompletionInfo::new` | `CompletionInfo.new_spec` | at most 100 values: `Ok {values, None, None}`; more: `Err` of the exact message | none | Internal |
| F08 | `CompletionInfo::with_all_values` | `CompletionInfo.with_all_values_spec` | at most 100: `Ok {values, Some(len), Some(false)}`, `len` exact in `u32` (R8); more: the `Err` of F07 | none | Specs |
| F09 | `CompletionInfo::with_pagination` | `CompletionInfo.with_pagination_spec` | at most 100: `Ok {values, total, Some(has_more)}`, unchecked (R1, bug H46); more: the `Err` of F07 | none | Specs |
| F10 | `CompletionInfo::has_more_results` | `CompletionInfo.has_more_results_spec` | `true` iff `has_more = Some(true)` (R3) | none | Specs |
| F11 | `CompletionInfo::total_available` | `CompletionInfo.total_available_spec` | `total` | none | Specs |
| F12 | `CompletionInfo::validate` | `CompletionInfo.validate_spec` | at most 100 values: `Ok(())`; more: `Err` of the exact message; `total`, `has_more` not read (R2, bug H47) | none | Specs |
| F13 | `Default for CompleteResult` | `CompleteResult.Insts.CoreDefaultDefault.default_spec` | `{Some(COMPLETE), {[], None, None}, None}`, result type text `"complete"` (R7) | none | Specs |
| F14 | `CompleteResult::new` | `CompleteResult.new_spec` | `{Some(COMPLETE), completion, None}`, result type text `"complete"`, not validated (R11) | none | Internal |
| F15 | `Reference::for_prompt` | `Reference.for_prompt_spec`, `Reference.for_prompt_fail` | `Prompt {name: into, title: None}` (R4); a failing conversion is the outcome | caller code | Specs |
| F16 | `Reference::for_resource` | `Reference.for_resource_spec`, `Reference.for_resource_fail` | `Resource {uri: into}`; idem | caller code | Specs |
| F17 | `Reference::reference_type` | `Reference.reference_type_spec` | the bytes of `"ref/prompt"` / `"ref/resource"`, the serde tags | none | Specs |
| F18 | `ResourceTemplateReference::new` | `ResourceTemplateReference.new_spec`, `…new_fail` | `{uri: into}`; idem | caller code | Specs |
| F19 | `PromptReference::new` | `PromptReference.new_spec`, `…new_fail` | `{name: into, title: None}`; idem | caller code | Specs |
| F20 | `PromptReference::with_title` | `PromptReference.with_title_spec`, `…with_title_fail` | `title := Some(into)`, `name` kept (R9); idem | caller code | Specs |
| F21 | `ArgumentInfo::new` | `ArgumentInfo.new_spec`, `…new_fail_name`, `…new_fail_value` | `{name: into, value: into}`; the first failing conversion, `name` first | caller code | Specs |
| F07 bounds | `new` at 100, 101 values | `CompletionInfo.new_of_length_eq_100`, `…_101` | `Ok {values, None, None}`; `Err("Too many completion values: 101 (max: 100)")` | length | Internal |
| F08 bounds | `with_all_values` at 100, 101 | `CompletionInfo.with_all_values_of_length_eq_100`, `…_101` | `Ok` with `total = Some(100)`; the `Err` at 101 | length | Specs |
| F09 bounds | `with_pagination` at 100, 101 | `CompletionInfo.with_pagination_of_length_eq_100`, `…_101` | `Ok`; the `Err` at 101 | length | Specs |
| F12 bounds | `validate` at 100, 101 | `CompletionInfo.validate_of_length_eq_100`, `…_101` | `Ok(())`; the `Err` at 101 | length | Specs |
| F12 ∘ F07 | `new(v)?.validate()` | `CompletionInfo.new_validate` | `Ok(())` for every `Ok` of F07 | successful call | Internal |
| F12 ∘ F08 | `with_all_values(v)?.validate()` | `CompletionInfo.with_all_values_validate` | `Ok(())` for every `Ok` of F08 | successful call | Specs |
| F12 ∘ F09 | `with_pagination(v, t, h)?.validate()` | `CompletionInfo.with_pagination_validate` | `Ok(())` for every `Ok` of F09, whatever `t`, `h` (R1, bug H46, R2, bug H47) | successful call | Specs |
| F10 ∘ F08 | `with_all_values(v)?.has_more_results()` | `CompletionInfo.with_all_values_has_more_results` | `false` | successful call | Specs |
| F11 ∘ F08 | `with_all_values(v)?.total_available()` | `CompletionInfo.with_all_values_total_available` | `Some(n)` with `n = v.len()` | successful call | Specs |
| F10 ∘ F09 | `with_pagination(v, t, h)?.has_more_results()` | `CompletionInfo.with_pagination_has_more_results` | `h` | successful call | Specs |
| F11 ∘ F09 | `with_pagination(v, t, h)?.total_available()` | `CompletionInfo.with_pagination_total_available` | `t` | successful call | Specs |
| F15 = F19 | `for_prompt(n)` vs `Prompt(PromptReference::new(n))` | `Reference.for_prompt_eq_promptReference_new` | the same `Result` for every instance and argument (R4) | none | Specs |
| F16 = F18 | `for_resource(u)` vs `Resource(ResourceTemplateReference::new(u))` | `Reference.for_resource_eq_resourceTemplateReference_new` | idem | none | Specs |

### What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). Every postcondition determines the result: a
whole-structure equality, a `match` whose arms each fix one value, an `↔` on a `Bool`, the bytes of
a `Str` (F17), or, for the `u32` total of F08, its value through the injectivity of `U32.val`. For
the four functions that return a Rust `Result` (F07, F08, F09, F12) the `match` covers `Ok` and the
one `Err` and states the exact condition of each, `values.len() ≤ 100` against `> 100` (line 3604,
resp. 3654, `>` against `MAX_VALUES = 100`, line 3600); the `Err` text is the exact model of
`prim::too_many_values_message` (patch 15; `formal/trusted/Rmcp/FunsExternal.lean`, section
"`model.rs` completion API"): `"Too many completion values: " ++ toString n ++ " (max: 100)"`,
where `n` is the number of values in decimal (`toString` of a `Nat`, the `Display` of `usize`) and
`100` is `toString 100`. The boundary statements instantiate it at 100 and 101 values, with the
literal message of the Rust test `f15_completion_info_new`.

The `as u32` cast of F08 (line 3622) is a truncating `UScalar.cast .U32` in the translation; F08
states the value of the stored total exactly (`total.val = values.len()`), which holds because the
cast runs only after F07 has accepted at most 100 values (R8).

### Premises (caller must ensure)

* **caller code** (`h_…_into`, F15, F16, F18–F21): the caller's `Into<String>` conversion returns
  the value the hypothesis names, as in `prompt.rs`/`resource.rs` (lead decision QR4, model UD1);
  the instance is quantified over; no model of a `From` impl is used. The `_fail` companions state
  the `fail e` case, in Rust's order of evaluation (a diverging conversion is not stated; F21:
  `name` at line 3808 before `value` at line 3809).
* **reached keys fit** (`h_size`, F03 only): on `arguments = Some(m)`, every key of `m` that the
  lookup borrows before it reaches the first key equal to `name` (the entries of
  `m.entries.takeWhile`, keys whose bytes differ from `name`) has at most `usize::MAX` UTF-8 bytes
  (`Defs.Skill.UsizeFits`, i.e. `e.1.utf8ByteSize ≤ Usize.max`).
  Why: the model of `HashMap::get` (`ExtModel.HashMap.find`) borrows each key as `&str`, in entry
  order, until one is equal to `name`; the `Borrow<str>` model of `String` is the `String::as_bytes`
  model, which fails (`maximumSizeExceeded`) for a Lean `String` of more than `Usize.max` bytes,
  which no Rust `String` is. The premise is exactly the success condition: a key equal to `name`
  has the bytes of a `Str`, so it fits, and the lookup stops there; keys after it are never
  borrowed. "Every key of `m` fits" (the premise of J07/J08, M13/M14 style) implies it.
  `get_argument_fail` states the complementary case (`fail maximumSizeExceeded`, premise
  `¬ Defs.Skill.UsizeFits e.1` for some such key), so the two cover
  every input. `name : &str` needs no premise (a `Str` is a slice, at most `Usize.max` bytes).
  The `takeWhile` order is the entry-list order of the Lean model `ExtModel.HashMap.find` and has
  no meaning in Rust (where `get` hashes `name` and probes); the premise is a Lean-only size
  condition, met by every Rust map (no Rust `String` exceeds `usize::MAX` bytes).
  `get_argument_spec_of_keys_fit` restates F03 under the simpler premise "every key of `m` fits"
  (`Defs.Skill.UsizeFits`, as J07/J08); `get_argument_spec_of_val_eq_utf8Bytes` restates it for a
  `name` with the bytes of a Lean `k : String`, with the lookup predicate `decide (e.1 = k)` of
  `Theorems.External.HashMap.find?_key_of_mem`, `find?_key_of_not_mem` and
  `find?_key_isSome_iff` (`formal/proofs/Proofs/Internal/External.lean`), for callers.
* **length** (boundary statements): `values.len()` is 100, resp. 101.
* **successful call** (compositions with F07–F09): the statement takes `f … = ok (.Ok info)` as a
  hypothesis; it covers only successful calls and does not show that any call succeeds (the
  `_spec` statements of F07–F09 say when one does).
* No other premise: every other external call cannot fail in its model (`Option::as_ref`, the `?`
  of `Option` and `Result`, `Option::is_some_and`, `HashMap::is_empty`, `Option::unwrap_or`,
  `Vec::len`, the `Default` of `Option` and `Vec`, the cast, `prim::too_many_values_message`).

### External models used

`formal/trusted/Rmcp/FunsExternal.lean`: `model.prim.too_many_values_message` (section "`model.rs`
completion API", patch 15; F07, F08, F09, F12); `std.collections.hash.map.HashMap.get` with
`ExtModel.HashMap.find`, `alloc.string.String.Insts.CoreBorrowBorrowStr.borrow` (through
`String::as_bytes`) and `Str.Insts.CoreCmpPartialEqStr.eq` (F03); `HashMap::is_empty` (F04);
`core.option.Option.as_ref` (F03, F04); the `Try`/`FromResidual` of `Option` (F03); the `Default` of
`Option` (F01, F13) and of `Vec` (F13). From the Aeneas library: `core.option.Option.is_some_and`
(F04), `core.option.Option.unwrap_or` (F10), `alloc.vec.Vec.len`, `UScalar.cast` (F08), the
`Try`/`FromResidual` of `Result` (F08, F09). The generated closure of F04 (`!args.is_empty()`,
line 3529) is not a model. No statement reaches a native-code assumption (the `toStr` literals of
F17, and of F13 and F14 through `model.ResultType.COMPLETE` = `Cow.Borrowed (toStr "complete")`
(`Rmcp/Funs.lean` with sha256 `06c978d7…`, line 8022; upstream line 1033), are discharged by the
kernel-checked default argument of `toStr`).

### Not covered

Allocation failure; `CompletionContext::argument_names` (lines 3532–3539: doc 3532, function
3533–3539; FD2, not translated, Aeneas issue 2 of `formal/trusted/issues/aeneas-completion.md`); the
`RequestParamsMeta` impl of `CompleteRequestParams` (lines 3575–3582; FD3);
`Reference::as_prompt_name`, `as_resource_uri` (M13, M14, already verified); the derived `Default`
of `CompletionContext` and `CompletionInfo` (lines 3499, 3586) except as called by F01, F13; the
derived `Debug`, `Clone`, `PartialEq`, `Serialize`, `Deserialize` (and `JsonSchema`) impls,
including that deserialization accepts more than 100 values without validation (R2); the hashing of
`HashMap::get` (not modelled; faithful for `K = String`, `Q = str`, see the model's docstring); drop
glue of a replaced `context` (F06) or `title` (F20); the marker type
`const_string!(CompleteRequestMethod = "completion/complete")` (line 3795, with the derived impls
(lines 87–89 of the `const_string!` definition) and the `ConstString`, `Serialize`, `Deserialize`
(its lines 91–120) and feature-gated `JsonSchema` (its lines 122–138) impls that `const_string!`
generates; not translated, and no target calls them) and the type alias `CompleteRequest` (line
3584; an alias, no function of its own).

### Bugs and recorded behaviours (decision FS2)

Stated exactly; signed off 2026-12-01 (decision FS1). Classified on 2026-12-01 (decision FS2): R1
is bug **H46** and R2 is bug **H47**, both of low severity (`formal/docs/FINDINGS.md`, "Bugs
found"); R3–R11 are recorded behaviours, not bugs.

* **R1** (bug H46, low severity): `with_pagination` (lines 3629–3640) stores `total` and `has_more`
  unchecked: `total < values.len()` (e.g. `Some(0)` with 5 values), `total = Some(n)` with
  `has_more = true` and `n = values.len()`, `has_more = false` with `total > values.len()` (e.g.
  `Some(10)` with 5 values and no more results), `total = None` are all accepted, and
  `Some(u32::MAX)` too. `with_pagination_spec`, `with_pagination_validate`.
* **R2** (bug H47, low severity): `validate` (lines 3653–3662) checks only `values.len() ≤ 100`, not
  the consistency of `total` and `has_more` with the values; the fields are `pub`, so a value
  built by `Default` and mutation, or by `Deserialize`, may hold more than 100 values or
  inconsistent pagination, and only the first is caught by `validate`. `validate_spec`.
* **R3** (recorded behaviour): `has_more_results` (line 3644) is `has_more.unwrap_or(false)`: an
  absent `hasMore` (`None`, as `CompletionInfo::new` and `Default` leave it) reads as "no more
  results". `has_more_results_spec`.
* **R4** (recorded behaviour, documented by the code comment lines 3718–3720): `for_prompt` sets
  `title` to `None` and offers no way to pass a title; `Reference::Prompt(PromptReference::new(n)
  .with_title(t))` is the way. `for_prompt_spec`, `for_prompt_eq_promptReference_new`.
* **R5** (recorded behaviour): `get_argument` (line 3524) returns `None` both without a map and for
  a name that is not a key, and matches the name byte for byte (case-sensitive, no trimming); with
  duplicate keys (impossible in a Rust map, possible in the Lean model) it returns the first entry.
  `get_argument_spec`.
* **R6** (recorded behaviour): `with_arguments(HashMap::new())` stores `Some` of the empty map
  (line 3518), which `has_arguments` reports as `false` (line 3529), the same as `new()`; the
  two contexts are not equal and serialize differently (`"arguments": {}` against no field, by
  `#[serde(skip_serializing_if = "Option::is_none")]` on `arguments`, line 3505).
  `with_arguments_spec`, `has_arguments_spec`.
* **R7** (recorded behaviour): `CompleteResult::default()` (lines 3687–3691) is not field-wise
  default: `result_type` is `Some(ResultType::COMPLETE)` (through `new`, line 3697), as the type's
  doc (lines 3670–3678) says of the constructors.
  `CompleteResult.Insts.CoreDefaultDefault.default_spec`.
* **R8** (recorded behaviour): the `as u32` cast of `with_all_values` (line 3622) never truncates,
  since at most 100 values reach it. `with_all_values_spec`.
* **R9** (recorded behaviour): `with_context` (line 3570) and `with_title` (line 3790) replace a
  previous value, they do not merge. `with_context_spec`, `with_title_spec`.
* **R10** (recorded behaviour): no builder validates its strings: names, URIs, values and titles may
  be empty or arbitrary (F15, F16, F18–F21); `for_resource` does not check that `uri` is a URI or a
  URI template.
* **R11** (recorded behaviour): nothing in the SDK calls `CompletionInfo::validate` (a search of
  `crates/` at `7caec76` finds only the test `crates/rmcp/tests/test_completion.rs` line 79). The
  default `ServerHandler::complete` (`handler/server.rs` lines 463–469) returns
  `CompleteResult::default()` (line 468); `Peer<RoleClient>::complete_prompt_argument`
  (`service/client.rs` lines 2049–2068) and `complete_resource_argument` (lines 2080–2099) return
  the server's `result.completion` (lines 2066–2067, resp. 2097–2098) without validating it; and
  `CompleteResult::new` (F14, lines 3695–3701) wraps any `CompletionInfo`, also one with more than
  100 values, which is reachable through `Default` and mutation of the `pub` fields or through
  `Deserialize` (R2). The 100-value bound is enforced only by the constructors F07–F09.
  `CompleteResult.new_spec`, `validate_spec`.

### Rust tests

The FD tests of translation patch 02 (`mod completion_boundary_tests` at the end of `model.rs`;
expected values from the upstream source, not the Lean models): `f15_completion_info_new` (F07,
bounds 0/100/101/1000/12345 and the message), `f15_completion_info_validate` (F12),
`f15_completion_info_with_all_values` (F08, totals 0/3/100, 101),
`f15_completion_info_with_pagination` (F09, unchecked totals, R1), `f15_completion_info_getters`
(F10, F11, R3), `f15_completion_context` (F01–F04, R5, R6), `f15_complete_request_params` (F05,
F06), `f15_complete_result` (F13, F14, R7), `f15_references_and_argument_info` (F15–F21, R4).
Upstream `tests/test_completion.rs` (not run by the `--lib` command) checks the 101-value case of
F07 only with `is_err`.

## Subscription filter API (Z01–Z13)

The 13 targets of the section "SUBSCRIPTIONS" of `model.rs` (upstream lines 2234–2471, up to the
type alias `SubscriptionsListenRequest`; the section continues with the `subscriptions/listen`
result types from line 2473 and the acknowledgement notification, lines 2596–2632, up to line
2633, none of them covered, decision ZD3): `SubscriptionFilter` (Z01 `new`, Z02 `builder`, Z03
`intersection`, Z04 `is_subset_of`, Z05 `supported_by`), `SubscriptionFilterBuilder` (Z06
`tools_list_changed`, Z07 `prompts_list_changed`, Z08 `resources_list_changed`, Z09
`resource_subscriptions`, Z10 `resource_subscription`, Z11 `build`) and
`SubscriptionsListenRequestParams` (Z12 `new`, Z13 `with_meta`), plus the private helper Z03a
`accepted_uris` that hunk S1 of translation patch 16 adds. Signed off by the spec owner on
2026-12-02 (decision ZS1) and proved in `formal/proofs/Proofs/Model/Subscriptions.lean`; the
theorem docstrings below are the signed-off text. No target calls another target (each body calls
only the derived `Default` impls, the external models and its own generated closures), so Z01–Z13
are all top-level, and every composition combines top-level functions only: the 26 top-level
statements are restated below (in source order, see "Statements here", the compositions last),
each as `Theorems.model.<Type>.<name>`, where `<name>` is the spec theorem's name without `_spec`.
Z03a, private and patch-only, called by Z03 through the generated closure
`intersection.closure.closure`, is in `formal/proofs/Proofs/Internal/Model.lean`. Definitions
used: `Defs.CodecState.IterYields` (Z09). Z03, Z03a, Z04 and Z09 are translated through hunks
S1–S3 of translation patch 16 (linkage `patch-16`), the other targets from the unmodified source
(`ORIGINAL`); line numbers are upstream `7caec76` unless marked "patched" (see "Source lines").

| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| Z01 | `SubscriptionFilter::new` | `SubscriptionFilter.new_spec` | every field `None` | none | Specs |
| Z02 | `SubscriptionFilter::builder` | `SubscriptionFilter.builder_spec` | the builder of the filter with every field `None` | none | Specs |
| Z03 | `SubscriptionFilter::intersection` | `SubscriptionFilter.intersection_spec` | flag `Some(true)` iff both `Some(true)`, else `None` (ZR6); URIs: self's list filtered by membership in other's, self's order and duplicates (ZR1), `None` if either side is `None` or nothing is kept (ZR2) | none | Specs |
| Z03a | `SubscriptionFilter::accepted_uris` (patch 16) | `SubscriptionFilter.accepted_uris_spec` | `requested` filtered by membership in `accepted` | none | Internal |
| Z04 | `SubscriptionFilter::is_subset_of` | `SubscriptionFilter.is_subset_of_spec` | `true` iff each flag `Some(true)` in self is `Some(true)` in other, and each URI of self's list is in other's list (ZR5, ZR8) | none | Specs |
| Z05 | `SubscriptionFilter::supported_by` | `SubscriptionFilter.supported_by_spec` | flag `Some(true)` iff self's flag and the capability's `list_changed` are `Some(true)`, else `None` (ZR6); URIs: self's, unchanged, iff `resources.subscribe = Some(true)`, else `None` (ZR3, ZR7) | none | Specs |
| Z06 | `SubscriptionFilterBuilder::tools_list_changed` | `SubscriptionFilterBuilder.tools_list_changed_spec` | `tools_list_changed := Some(true)`, others unchanged | none | Specs |
| Z07 | `SubscriptionFilterBuilder::prompts_list_changed` | `SubscriptionFilterBuilder.prompts_list_changed_spec` | `prompts_list_changed := Some(true)`, others unchanged | none | Specs |
| Z08 | `SubscriptionFilterBuilder::resources_list_changed` | `SubscriptionFilterBuilder.resources_list_changed_spec` | `resources_list_changed := Some(true)`, others unchanged | none | Specs |
| Z09 | `SubscriptionFilterBuilder::resource_subscriptions` | `SubscriptionFilterBuilder.resource_subscriptions_spec` | `resource_subscriptions := Some(the converted items, in order)`, replacing any list (ZR4, ZR9) | caller code (Rust-level condition ZD5/ZD5a/ZD5b/ZD5c, not a Lean hypothesis), list size | Specs |
| Z09 | `SubscriptionFilterBuilder::resource_subscriptions` | `…resource_subscriptions_fail_into_iter`, `…_fail_into`, `…_fail_size` | the failing `into_iter`, the first failing `into`, or more than `usize::MAX` items (Lean only) is the outcome | caller code (`_fail_into`, `_fail_size`: Rust-level condition ZD5/ZD5a/ZD5b/ZD5c, not a Lean hypothesis) | Specs |
| Z10 | `SubscriptionFilterBuilder::resource_subscription` | `SubscriptionFilterBuilder.resource_subscription_spec` | the converted URI appended to the list (an absent list read as empty), duplicates kept (ZR9) | caller code, list size | Specs |
| Z10 | `SubscriptionFilterBuilder::resource_subscription` | `…resource_subscription_fail_into`, `…_fail_size` | a failing conversion, or a list of `usize::MAX` URIs (Lean only), is the outcome | caller code | Specs |
| Z11 | `SubscriptionFilterBuilder::build` | `SubscriptionFilterBuilder.build_spec` | the stored filter | none | Specs |
| Z12 | `SubscriptionsListenRequestParams::new` | `SubscriptionsListenRequestParams.new_spec` | `{meta: None, notifications}` (ZR10) | none | Specs |
| Z13 | `SubscriptionsListenRequestParams::with_meta` | `SubscriptionsListenRequestParams.with_meta_spec` | `meta := Some(meta)`, `notifications` unchanged | none | Specs |
| Z11 ∘ Z02 | `builder().build()` vs `new()` | `SubscriptionFilter.builder_build_eq_new` | the same `Result` | none | Specs |
| Z04 | `a.is_subset_of(a)` | `SubscriptionFilter.is_subset_of_refl` | `true` | none | Specs |
| Z04 | `is_subset_of` transitive | `SubscriptionFilter.is_subset_of_trans` | `a ⊆ b` and `b ⊆ c` give `a ⊆ c` | successful calls | Specs |
| Z04 ∘ Z03 | `a.intersection(b).is_subset_of(a)` | `SubscriptionFilter.intersection_is_subset_of_left` | `true` | none | Specs |
| Z04 ∘ Z03 | `a.intersection(b).is_subset_of(b)` | `SubscriptionFilter.intersection_is_subset_of_right` | `true` | none | Specs |
| Z04 ∘ Z05 | `a.supported_by(c).is_subset_of(a)` | `SubscriptionFilter.supported_by_is_subset_of` | `true` | none | Specs |
| Z05 ∘ Z05 | `a.supported_by(c).supported_by(c)` | `SubscriptionFilter.supported_by_supported_by` | `a.supported_by(c)` (idempotent) | none | Specs |
| Z03, Z04, Z05 | the `subscriptions/listen` pipeline of `handler/server.rs` | `SubscriptionFilter.listen_accepted_is_subset_of` | the accepted filter is a subset of the requested and of the advertised filter | none | Specs |

So 13 targets and one patch-only helper, the 5 failure companions (Z09 three, Z10 two) and 8
compositions: 27 statements, 26 for `Specs`, 1 (Z03a) for `Internal`.

### What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). No target returns a Rust `Result`. Every
postcondition determines the result: a whole-structure equality, a conjunction fixing each of the
four fields of a `SubscriptionFilter`, an `↔` on a `Bool` (Z04), or the list of a `Vec` (a
`Vec` is determined by its list, Aeneas `Vec.eq_iff`; Z03 and Z03a state `Option.map (·.val)`,
resp. `.val`, of the result; Z09 and Z10 an `∃ v` with `v.val` fixed).
Z01–Z08, Z11–Z13 and Z03a cannot fail in the Lean model (no premise). The only failures are those
of caller code (Z09, Z10: the caller's `Into<String>` and, for Z09, `IntoIterator`/`Iterator`
instances) and the Lean `Vec::push` bound (Z09, Z10: the model fails when a vector would exceed
`Usize.max` elements; no Rust `Vec<String>` gets near it, as `isize::MAX` bytes bound it first).
The `_fail` companions state these cases in Rust's order of evaluation, for Z09 under the
Rust-level condition ZD5/ZD5a/ZD5b/ZD5c (see "Premises"; not a Lean hypothesis): upstream `collect`
also calls the iterator's `size_hint`, which the patched loop never calls, and may consume the
iterator through `fold`/`try_fold` instead of `next`.

### Premises (caller must ensure)

* **caller code** (Z09, Z10), following lead decision QR4 (`task.rs` Q01/Q02) and human decision
  ZD2, as `prompt.rs`/`resource.rs` (model UD1) and, for the iterator, R15
  `RequestStateCodec::new_with_keyring` (`Specs/Model/RequestState.lean`):
  * Z10 `h_into`: the caller's `uri.into()` returns `uri_string`.
  * Z09 `h_into_iter`: `uris.into_iter()` (caller code) returns the iterator `it`; `h_yields`:
    `it` yields the items `items` and then `None` (`Defs.CodecState.IterYields`, the existing
    definition of R15, reused unchanged; a finite list is assumed, an infinite iterator has no such
    list); `h_into`: each item converts by the caller's `into()` to the string at the same position
    of `strings` (`List.Forall₂`). The instances are quantified over; no model of a `From` impl is
    used. Side effects of caller code outside its arguments or state are not described (stated
    exception of `IterYields`). As for R15 (lead decision 2026-11-25), the premises are
    unconditional: in `resource_subscriptions_fail_into` and `_fail_size` the iterator must also
    yield (finitely) the items after the failing one, which Rust never requests; if that `next`
    would panic or diverge the companion says nothing. So the `_fail` companions require the
    iterator to yield the remaining items and then stop; a failing or diverging `next` is not
    stated (lead decision, kept as for R15; `IterYields` definition unchanged, docstring extended
    to name Z09).
  * Z09, Rust-level condition (human decision ZD5, 2026-12-02, tightened by human decisions ZD5a,
    ZD5b and ZD5c, 2026-12-02; not expressible in a Lean statement about the patched code, and not a
    hypothesis of any Lean theorem: the theorems hold for the patched code without it, the condition
    only says when they also describe upstream): the caller's iterator is finite; its `size_hint`
    returns, without side effect or panic, with a lower bound not exceeding the number of items
    still to be yielded; and (ZD5b, amended by ZD5c) no impl, written outside the standard library,
    of an unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`,
    `TrustedRandomAccess`, `TrustedRandomAccessNoCoerce`, `TrustedStep`) applies to the caller's
    iterator or anything it is built from (the std impls, e.g. of `vec::IntoIter`,
    `array::IntoIter`, `Map`, `Take`, are allowed). The whole trait family (ZD5c), because std
    adapters such as `Map`, `Take`, `Zip` and `Range<A: TrustedStep>` inherit these impls
    (`core/src/iter/traits/marker.rs` lines 116–118 for `TrustedStep`, `core/src/iter/range.rs` line
    1350), and the in-place `TrustedRandomAccess` path uses `size` and `__iterator_get_unchecked`
    (`alloc/src/vec/in_place_collect.rs` lines 389–413). Why: upstream
    `uris.into_iter().map(Into::into).collect()` (line 2381) calls `size_hint` (forwarded by `Map`,
    rust-src `nightly-2026-11-25` `core/src/iter/adapters/map.rs` lines 111–113); on the general
    path after the first item, then `Vec::with_capacity(max(MIN_NON_ZERO_CAP,
    lower.saturating_add(1)))` (`alloc/src/vec/spec_from_iter_nested.rs` lines 18–43, the first item
    lines 24–30), and again whenever the vector is full, then
    `self.reserve(lower.saturating_add(1))` (`extend_desugared`, `alloc/src/vec/mod.rs` lines
    4333–4356, line 4345); a larger lower bound can make it panic with "capacity overflow", a
    diverging `size_hint` makes it diverge. Hunk S3's loop never calls `size_hint`, so the Lean
    statements are about upstream only under this condition, apart from capacity overflow and
    allocation failure (not modelled). Exception (ZD5a, ZD5b): a finite length whose `Vec<String>`
    would exceed `isize::MAX` bytes, announced by `size_hint` (e.g. `std::iter::repeat_n("a",
    usize::MAX)`), makes both forms fail, at different points: upstream with "capacity overflow"
    before any item (`TrustedLen` path) or after the first item (general path,
    `spec_from_iter_nested.rs` lines 24–30), the loop when memory runs out; not modelled (capacity,
    allocation). The specialised paths: for a `TrustedLen` iterator upstream takes
    `spec_from_iter_nested.rs` lines 46–63 (`size_hint().1` before any `next`, then
    `Vec::with_capacity(upper)` and `extend_trusted`, `alloc/src/vec/spec_extend.rs` lines 22–29 and
    `mod.rs` lines 4361–4391, whose loop is `for_each`, i.e. `fold`). For a std `InPlaceIterable`
    source or chain (`vec::IntoIter` or `binary_heap::IntoIter`, `alloc/src/vec/into_iter.rs` lines
    633–650, `alloc/src/collections/binary_heap/mod.rs` lines 1774–1791, possibly under std adapters
    such as `Filter`, `Take`, `Skip`, `Enumerate`, `Zip`) whose source item type has the alignment
    of `String` and at least its size (`in_place_collectible`, `alloc/src/vec/in_place_collect.rs`
    lines 168–190) upstream takes the in-place path (lines 227–247 select `from_iter_in_place`,
    lines 249–337), which does not allocate from `size_hint`: `collect_in_place` calls `try_fold`
    (lines 375–386) or, for a `TrustedRandomAccessNoCoerce` chain such as `vec::IntoIter<T0>` with
    `T0: Copy` (`NonDrop`, `alloc/src/vec/into_iter.rs` lines 579–593), `__iterator_get_unchecked`
    for the indices `0..len` (lines 389–413; `Map` applies the caller's `into`, `map.rs` lines
    134–141). `TrustedLen` and `InPlaceIterable` are unstable (`core/src/iter/traits/marker.rs`
    lines 64–67 and 89–92). Under ZD5c only std iterators reach these paths: std `TrustedLen`
    iterators (e.g. `vec::IntoIter`, `array::IntoIter`, under `Map` or `Take`), whose `size_hint` is
    exact, and std `InPlaceIterable` chains (e.g. `vec::IntoIter`, `binary_heap::IntoIter`, under
    `Filter`, `Take`, `Skip`, `Enumerate`, `Zip`), whose `size_hint` need not be exact (`Filter`)
    but is not used for allocation there; they yield the same items in order as `next`, and on each
    path the caller's `into` is called once per item, in order, so the agreement holds there too.
    ZD5b also covers the iterators the caller's iterator is built from because std adapters such as
    `Map` and `Take` inherit `TrustedLen` from the iterator they wrap (`map.rs` line 194,
    `core/src/iter/adapters/take.rs` line 263), so a caller's own impl reaches `extend_trusted` →
    `fold` through them. Without ZD5b a nightly caller could implement `TrustedLen` with an honest
    `size_hint` but a `fold` yielding other items than `next`; upstream's `extend_trusted` →
    `for_each` → `fold` would then collect those items, while hunk S3 collects those of `next`.
* **list size** (Z09 `h_len`, Z10 `h_len`): the result list has at most `Usize.max` elements
  (Z09: `strings.length ≤ Usize.max`; Z10: an existing list has fewer than `Usize.max`
  elements). Why: the Aeneas `Vec::push` (`Aeneas/Std/Alloc/Vec.lean` lines 166–173) fails with
  `maximumSizeExceeded` when the new length exceeds `Usize.max`. This is exactly the success
  condition of the pushes (Z09 pushes at lengths 1 … `strings.length`; Z10 once, at the old length
  plus one); the `_fail_size` companions state the other case. Lean only: every Rust value meets
  it (a `Vec<String>` has at most `isize::MAX / 24` elements; earlier, a Rust `push` panics on
  capacity overflow or aborts on allocation failure, which is not modelled).
* **successful calls** (`is_subset_of_trans` only): the statement takes `is_subset_of a b = ok
  true` and `is_subset_of b c = ok true` as hypotheses (`is_subset_of_spec` shows every call
  succeeds).
* No other premise. Z03 needs none: the pushes of `accepted_uris` stay within the length of
  `requested`, a `Vec`, so at most `Usize.max`.

### External models used

`formal/trusted/Rmcp/FunsExternal.lean`, section "`model.rs` subscription filter API (Z01–Z13,
translation patch 16)" (drafted in the same cycle, decision ZD1):
`core.option.Option.filter` (Z03), `core.option.Option.is_none_or` (Z04),
`core.option.OptionOption.flatten` and `core.option.Option.Insts.CoreCloneClone.clone` (Z05),
`core.option.Option.get_or_insert_default` (Z10). Earlier sections: `core.bool.Bool.then_some`
(Z03, Z05), `core.option.Option.as_ref`, `core.option.Option.and_then`, the `Option` equality
`core.option.Option.Insts.CoreCmpPartialEqOption.eq` (Z03–Z05), the `String` equality
`alloc.string.String.Insts.CoreCmpPartialEqString.eq` (`ok (decide (self = other))`, through
`<[String]>::contains`; Z03a, Z04) and `Clone` (`ok self`; Z03a, Z05), the `slice::Iter` override
of `Iterator::all` with `ExtModel.sliceIterAll` (Z04), the `Default` of `Option` (Z01, Z02) and of
`Vec` (Z10). From the Aeneas library (`nightly-2026.11.28-b434e6e`; definitions, not trusted
models): `core.option.Option.map`, `core.option.Option.is_some_and`, `core.bool.Bool.then`
(`Aeneas/Std/Core/CoreOption.lean`), `core.slice.Slice.contains`, `core.slice.Slice.iter`,
`core.slice.iter.IteratorSliceIter.next`, the `IntoIterator` of `&[T]`
(`Aeneas/Std/SliceIter.lean`), `alloc.vec.Vec.new`, `alloc.vec.Vec.push`, `alloc.vec.Vec.deref`,
`alloc.vec.Vec.is_empty`, the `Clone` of `Vec` (`alloc.vec.CloneVec.clone` through `Slice.clone`;
Z05), `Array.to_slice` and the `PartialEq` of `bool`. No `opaque` constant is reached; no
statement reaches a native-code assumption.

### Not covered

Allocation failure and capacity overflow of `Vec::push` / `collect`; the drop glue of a replaced
list (Z09, which drops the previous `Option<Vec<String>>`) and of a replaced `_meta` (Z13, a
`RequestMetaObject` map of `Value`s, which recurses and may overflow the stack, as for B02/P05: drop
glue is not modelled); after a panic in caller code, the unwinding drop of `self`, the iterator, the
items not yet consumed and the strings already converted (the Lean result is already `fail`); a
caller iterator violating ZD5/ZD5a/ZD5b/ZD5c (Z09: an infinite iterator, or a `size_hint` that
panics, diverges, has a side effect or a lower bound above the number of items left, upstream may
then panic with capacity overflow or diverge where the patched loop returns; or a caller iterator
to which, or to anything it is built from, an impl written outside the standard library of an
unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`,
`TrustedRandomAccess`, `TrustedRandomAccessNoCoerce`, `TrustedStep`; ZD5c) applies, whose
`fold`/`try_fold`, or `size` and `__iterator_get_unchecked` (the in-place `TrustedRandomAccess`
path), upstream may use instead of `next`); the ZD5a exception, a finite length whose `Vec<String>`
would exceed `isize::MAX` bytes, announced by `size_hint` (e.g. `repeat_n("a", usize::MAX)`:
upstream panics with capacity overflow before any item on the `TrustedLen` path or after the first
item on the general path, the loop fails when memory runs out, while the Lean statement, which
models neither, gives success up to `Usize.max` items);
a caller `next` that fails or diverges (Z09; `IterYields` describes only successful calls)
and a diverging `into` or `into_iter`; side effects of caller code; the capacity of the produced
vectors (patch 16 may change it, Vec equality ignores it); the derived `Default`, `Debug`, `Clone`,
`PartialEq`, `Eq`, `Serialize`, `Deserialize` (and, with feature `schemars`, `JsonSchema`) impls of
the three types (lines 2240–2243, 2351–2352, 2427–2430) except the `Default` of `SubscriptionFilter`
and `SubscriptionFilterBuilder` as called by Z01, Z02, with the `camelCase`/`_meta` renames and the
`skip_serializing_if` attributes (so the different wire forms of `None` and `Some(vec![])`, ZR2–ZR4,
are stated only in the Lean values); the `RequestParamsMeta` impl of
`SubscriptionsListenRequestParams` (lines 2459–2467), the `subscriptions_listen_request_meta_schema`
function (feature `schemars`, lines 2402–2424), the `ListenResult` and `Acknowledged` types and
their impls (lines 2473–2632, after the targets' part of the section), the marker type
`const_string!(SubscriptionsListenRequestMethod = "subscriptions/listen")` (line 2400) and the
type alias `SubscriptionsListenRequest` (lines 2470–2471) (decision ZD3); the callers in
`handler/server.rs` and `service/client.rs` (only the pipeline of `listen_accepted_is_subset_of` is
restated from them, as a composition of the targets).

### Recorded behaviours (decision ZS2)

Each is stated exactly by the statements cited; none is weakened. The spec owner classified all of
them as recorded behaviours, none as a bug (decision ZS2, 2026-12-02); ZR10 is kept as a recorded
behaviour: the required `_meta` is left `None` by `new()`, and the SDK send paths fill it through
the request extensions. (The prefix `ZR` avoids a clash with the completion behaviours R1–R11 of
the section "Completion API (F01–F21)" above.)

* **ZR1** (`intersection` is a list filter, not a set intersection): the kept URIs are
  `requested.filter (· ∈ accepted)` (lines 2276–2282; patched `accepted_uris`, lines 2302–2310), in
  `self`'s order and with `self`'s duplicates; `other`'s order and multiplicity are ignored. So
  `a.intersection(b)` and `b.intersection(a)` can differ in their URI list (`[x, x, y]` with
  `[y, x]` gives `[x, x, y]`, the other way `[y, x]`), while the flags are symmetric. Matching is
  exact string equality (no URI normalisation). `intersection_spec`, `accepted_uris_spec`.
* **ZR2** (`intersection` normalises an empty list to `None`): `.filter(|uris| !uris.is_empty())`
  (line 2284) turns an empty result into `None`, so `Some(vec![])` on either side, two disjoint
  lists, and `None` on either side all give `None`; `intersection` never returns `Some(vec![])`.
  `intersection_spec`.
* **ZR2/ZR6 consequence** (`intersection` is not idempotent): `a.intersection(&a) ≠ a` when `a` has
  a flag `Some(false)` (it becomes `None`, ZR6) or the URI list `Some(vec![])` (it becomes `None`,
  ZR2); otherwise `a.intersection(&a)` equals `a`. `intersection_spec`.
* **ZR3** (`supported_by` does not normalise): the URI list is `self.resource_subscriptions.clone()`
  (line 2344), so `Some(vec![])` is kept when `resources.subscribe = Some(true)`, unlike ZR2.
  `supported_by_spec`.
* **ZR4** (builder: empty iterator gives `Some(vec![])`): `resource_subscriptions` of an empty
  iterator stores `Some(vec![])` (line 2381), while `new()`/`builder().build()` have `None`; the two
  filters are not equal and serialize differently (`"resourceSubscriptions": []` against no field,
  `skip_serializing_if = "Option::is_none"`, line 2254), although they let through the same
  resource-update notifications: the delivery checks `resource_subscriptions.as_ref()
  .is_some_and(|uris| uris.contains(&update.params.uri))` (`service/server.rs` lines 199–204,
  `service/client.rs` lines 634–638) reject every URI for both `None` and `Some(vec![])` (cf. ZR5
  for `is_subset_of`). `resource_subscriptions_spec`, `new_spec`.
* **ZR5** (`is_subset_of` treats `Some(vec![])` like `None`): `is_none_or(|accepted|
  accepted.iter().all(…))` (lines 2308–2315) is vacuously `true` for an empty list, so a URI
  list `Some(vec![])` or `None` passes the URI part of the check against every filter (the flags
  are still checked: `{tools: Some(true), uris: Some([])}.is_subset_of(new())` is `false`); a
  non-empty list fails the URI part against a filter whose list is `None` or `Some(vec![])`.
  `is_subset_of_spec`.
* **ZR6** (`Some(false)` is not kept): `intersection` and `supported_by` produce `Some(true)` or
  `None` for each flag (`.then_some(true)`, lines 2288, 2291, 2294, 2327, 2333, 2339), so an
  explicit `Some(false)` becomes `None`; `is_subset_of` treats `Some(false)` like `None` (line
  2307). `intersection_spec`, `supported_by_spec`, `is_subset_of_spec`.
* **ZR7** (`supported_by`: URIs follow `resources.subscribe` only): the URI list is kept exactly
  when `capabilities.resources` is `Some(r)` with `r.subscribe = Some(true)` (lines 2340–2345),
  whatever `r.list_changed` and `self.resources_list_changed`; the `resources_list_changed` flag
  needs `r.list_changed = Some(true)` (lines 2334–2339), whatever `r.subscribe`. The URIs are not
  checked against any resource list. `supported_by_spec`.
* **ZR8** (`is_subset_of` ignores order and multiplicity): it checks membership only (line 2313,
  `requested.contains(uri)`), so a URI list `[x, x]` passes the URI part of the check against
  `[x]` (the whole result also needs the flag part). `is_subset_of_spec`.
* **ZR9** (the two URI setters differ): `resource_subscriptions` replaces any previous list (line
  2381: `= Some(…)`), also one built by `resource_subscription`, so
  `resource_subscription("a").resource_subscriptions(["b"])` gives `["b"]` while the other order
  gives `["b", "a"]`; `resource_subscription` appends (lines 2387–2390, `get_or_insert_default`
  then `push`), creating the list if absent. Neither removes duplicates; neither validates the
  strings as URIs. `resource_subscriptions_spec`, `resource_subscription_spec`.
* **ZR10** (`SubscriptionsListenRequestParams::new` leaves `_meta` unset): `meta` is `None` (line
  2447) although the field's doc says it is "Required by the 2026-07-28 wire schema" (line 2432)
  and the schema marks it `required` (line 2436); `with_meta` sets it (line 2454). On the SDK's
  own send path the wire still carries `_meta`: `Peer::listen` (`service/client.rs` lines
  1288–1297) delegates to `listen_with_channel_capacity_inner` (lines 1317–1327; also used by
  `listen_with_capacity`, lines 1308–1315), which builds `SubscriptionsListenRequestParams::new(..)`
  (lines 1322–1324) and calls `send_subscription_request` (lines 1325–1327; `service.rs` lines
  960–975), which calls
  `send_request_with_option_and_subscription` (`service.rs` line 889); that writes, when
  `client_request_metadata` is set, the protocol version, client info and capabilities (lines
  903–908) and always the progress token (lines 912–914) into the request *extensions* through
  `GetMeta::get_meta_mut` (`model/meta.rs` lines 161–165, `ClientRequest: RequestMetaObject`,
  lines 173–174), and `Request::serialize` (`model/serde_impl.rs` lines 173–193, line 187:
  `_meta: request_meta(&self.extensions)`) merges the extension meta into `params._meta`
  (`WithMeta::serialize`, lines 58–103, the merge lines 75–84). A hand-serialized
  `SubscriptionsListenRequestParams::new(..)` lacks `_meta`. Kept for the owner. `new_spec`
  (Z12), `with_meta_spec`.
* **ZR11** (no builder setter clears a flag or the list): the builder setters only set `Some(true)`
  or set or extend the URI list (lines 2359–2391), and the builder's one field `filter` is private
  (line 2354), so a filter built by `builder()`, setters and `build()` never has a flag
  `Some(false)` and, once a list is set, keeps a list. Outside the builder, a filter with
  `Some(false)` comes only from the `pub` fields or `Deserialize`, while a filter whose list (or a
  `Some(true)` flag) is dropped to `None` also comes from `intersection` (ZR2, ZR6) and
  `supported_by` (ZR6, ZR7). Z06–Z10.

Behaviour that the SDK relies on and that holds (compositions): the `subscriptions/listen` handler
(`handler/server.rs` lines 189–191) computes `accepted = requested.intersection(candidate)
.intersection(requested.supported_by(capabilities))`, documented as "Categories that were not
requested or advertised are always removed" (lines 518–521); the client rejects an
acknowledgement unless `accepted.is_subset_of(requested)` (`service/client.rs` line 1349).
`listen_accepted_is_subset_of` states that this check passes for the accepted filter as computed
(before serialization) for every `requested`, `candidate` and `capabilities`, and that the accepted
filter is also a subset of the advertised one.

### Rust tests

The ZD tests of translation patch 02 (`mod subscriptions_boundary_tests` at the end of `model.rs`,
expected values from the upstream source, not from the Lean models): `z16_new_builder_build` (Z01,
Z02, Z11, `builder_build_eq_new`), `z16_builder_flags` (Z06–Z08), `z16_resource_subscriptions`
(Z09, hunk S3, ZR4, ZR9; the caller type `Z16Uri` counts the `into` calls, in order),
`z16_resource_subscription` (Z10, ZR9), `z16_intersection` (Z03, hunk S1, ZR1, ZR2, ZR6; all
nine flag pairs), `z16_is_subset_of` (Z04, hunk S2, ZR5, ZR6, ZR8), `z16_supported_by` (Z05, ZR3,
ZR7), `z16_listen_params` (Z12, Z13, ZR10), `z16_external_models` (the five `Option` models of
patch 16).
One upstream `mod tests` test calls a target directly: `crates/rmcp/src/service/client.rs`
(`mod tests`, lines 2429–2430; test `server_cancellation_retires_subscription_responder`, line
2434, through `check_subscription_cancellation`, line 2453) builds
`SubscriptionsListenRequestParams::new(SubscriptionFilter::default())` (Z12) at line 2632, as the
payload of a raw listen request; it checks that a cancelled request is retired, not the value of
Z12. The upstream integration tests in `crates/rmcp/tests/test_subscriptions.rs` also call targets
directly (e.g. `supported_by` at lines 61, 98, 136; `builder().…_list_changed().build()` at lines
281, 408–411, 417, 476), as part of end-to-end listen scenarios, not as checks of their values.

### Source lines

Line numbers in the docstrings are upstream `7caec76` unless marked "patched". The patched copy
is the copy after patches 01–16 (`scripts/apply-patches.sh`); its lines are the ones the generated
`Source:` comments of `Rmcp/Funs.lean` give. Patch 01 adds two lines near the top and hunks S1–S3
of patch 16 rewrite parts of lines 2276–2381, so a patched line is the upstream line plus 2 up to
line 2275, plus 17 for lines 2320–2374 (Z05–Z08) and plus 25 from line 2384 on (Z10–Z13). The
patched lines below were measured on a copy of `.llbc/work/crates/rmcp/src/model.rs` (patches
01–15) with patch 16 applied (`patch -p1 -F 0`), and agree with the `Source:` comments of
`Rmcp/Funs.lean`. Z03, Z03a, Z04 and Z09 are translated through patch 16 (linkage `patch-16`); the
other targets from the unmodified source (`ORIGINAL`).

| ID | Function | Upstream lines | Patched lines |
|---|---|---|---|
| Z01 | `SubscriptionFilter::new` | 2261–2263 | 2263–2265 |
| Z02 | `SubscriptionFilter::builder` | 2266–2268 | 2268–2270 |
| Z03 | `SubscriptionFilter::intersection` | 2271–2297 | 2273–2296 (hunk S1) |
| Z03a | `SubscriptionFilter::accepted_uris` | none (patch-only) | 2302–2310 (hunk S1) |
| Z04 | `SubscriptionFilter::is_subset_of` | 2300–2317 | 2317–2334 (hunk S2) |
| Z05 | `SubscriptionFilter::supported_by` | 2320–2347 | 2337–2364 |
| Z06 | `SubscriptionFilterBuilder::tools_list_changed` | 2359–2362 | 2376–2379 |
| Z07 | `SubscriptionFilterBuilder::prompts_list_changed` | 2365–2368 | 2382–2385 |
| Z08 | `SubscriptionFilterBuilder::resources_list_changed` | 2371–2374 | 2388–2391 |
| Z09 | `SubscriptionFilterBuilder::resource_subscriptions` | 2377–2383 | 2398–2408 (hunk S3) |
| Z10 | `SubscriptionFilterBuilder::resource_subscription` | 2386–2392 | 2411–2417 |
| Z11 | `SubscriptionFilterBuilder::build` | 2395–2397 | 2420–2422 |
| Z12 | `SubscriptionsListenRequestParams::new` | 2445–2450 | 2470–2475 |
| Z13 | `SubscriptionsListenRequestParams::with_meta` | 2453–2456 | 2478–2481 |

## Initialization and discovery API (I01–I35)

The 35 targets of the initialization and discovery API of `model.rs` (upstream lines 156–1754):
`ProtocolVersion` (I01 `Default`, I02 `as_str`, I03 `has_initialize`, I04 `known_up_to`),
`InitializeRequestParams` (I05 `new`, I06 `with_protocol_version`, I24 `Default`),
`InitializeResult` (I07 `new`, I08 `with_instructions`, I09 `with_server_info`, I10
`with_protocol_version`, I23 `Default`), `ServerPeerInfo` (I11 `new`, I12 `with_server_info`, I13
`with_instructions`, I14 `From<InitializeResult>`, I22 `from_discover_result`), `DiscoverResult`
(I15 `new`, I16 `server_info`, I17 `set_server_info`, I18 `with_server_info`, I19
`from_server_info`, I20 `with_ttl_ms`, I21 `with_cache_scope`), `Icon` (I25 `new`, I26
`with_mime_type`, I27 `with_sizes`, I28 `with_theme`) and `Implementation` (I29 `Default`, I30
`new`, I31 `from_build_env`, I32 `with_title`, I33 `with_description`, I34 `with_icons`, I35
`with_website_url`), plus four helpers: the patch-only `count_known_up_to` (I04a) and
`known_at_most` (I04b) of hunk K1 of translation patch 17, and the private upstream
`server_info_from_meta` (I16a) and `set_server_info_on_meta` (I17a), whose serde calls hunks D1 and
D2 move into `model::prim`. Not targets (decision ID4): the `RequestParamsMeta` impl of
`InitializeRequestParams`, `Display for ProtocolVersion`, and the derived and serde/schemars impls.
Signed off by the spec owner on 2026-12-02 (decision IS1) and proved in
`formal/proofs/Proofs/Model/Initialization.lean`; the theorem docstrings below are the signed-off
text, with the bug numbers of decision IS2 added. The 51 top-level statements are restated below (in
source order, see "Statements here", the compositions last), each as `Theorems.model.<Type>.<name>`,
where `<name>` is the spec theorem's name without `_spec` (`server_info_spec_of_keys_fit` becomes
`server_info_of_keys_fit`); the 16 about intermediate, private or patch-only functions and the
compositions that mention them are in `formal/proofs/Proofs/Internal/Model.lean` (52 and 15 when
signed off: the composition I16 ∘ I18 moved there unchanged in the cycle of the second half of
`model.rs`, decision MHD9a). I04 and the patch-only I04a, I04b are translated through hunk K1, I16a
through hunk D1 and I17a through hunk D2 of translation patch 17; linkage `patch-17` for I04,
I16–I19 and I22 (which reach the changed code), `ORIGINAL` for I01–I03, I05–I15, I20, I21 and
I23–I35; line numbers are upstream `7caec76` unless marked "patched" (see "Source lines").
Definitions used: `Defs.utf8Bytes`, `Defs.Meta.versionBytes`, `Defs.Meta.VersionFits`,
`Defs.Meta.KeysFit`, `Defs.Meta.Inserted`, `Defs.Skill.mapLookup`, `Defs.Skill.UsizeFits`.

| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| I01 | `Default for ProtocolVersion` | `ProtocolVersion.Insts.CoreDefaultDefault.default_spec` | `V_2026_07_28` (`LATEST`), text `"2026-07-28"` (IR4, bug H49) | none | Internal |
| I02 | `ProtocolVersion::as_str` | `ProtocolVersion.as_str_spec` | the version's bytes | (P) | Internal |
| I02 | `…::as_str` (`_fail`) | `ProtocolVersion.as_str_fail` | owned text over `usize::MAX` bytes: fails (Lean only) | (P̄) | Internal |
| I03 | `ProtocolVersion::has_initialize` | `ProtocolVersion.has_initialize_spec` | bytes `< "2026-07-28"` (IR1) | (P) | Specs |
| I03 | `…::has_initialize` (`_fail`) | `ProtocolVersion.has_initialize_fail` | as I02 `_fail` | (P̄) | Specs |
| I04 | `ProtocolVersion::known_up_to` (patch 17) | `ProtocolVersion.known_up_to_spec` | a prefix of `KNOWN_VERSIONS`, the known texts `≤` the bytes of `max` (IR2) | (P) | Specs |
| I04 | `…::known_up_to` (`_fail`) | `ProtocolVersion.known_up_to_fail` | as I02 `_fail` | (P̄) | Specs |
| I04a | `ProtocolVersion::count_known_up_to` (patch-only) | `ProtocolVersion.count_known_up_to_spec` | the number of known texts `≤ max` | none | Internal |
| I04b | `ProtocolVersion::known_at_most` (patch-only) | `ProtocolVersion.known_at_most_spec` | `true` iff `index < 5` and the `index`-th known text `≤ max` | none | Internal |
| I05 | `InitializeRequestParams::new` | `InitializeRequestParams.new_spec` | `{meta: None, version: V_2026_07_28, capabilities, client_info}` (IR4, bug H49) | none | Specs |
| I06 | `InitializeRequestParams::with_protocol_version` | `InitializeRequestParams.with_protocol_version_spec` | the version replaced | none | Specs |
| I07 | `InitializeResult::new` | `InitializeResult.new_spec` | `V_2026_07_28`, `capabilities`, server info `rmcp 3.10.0` (IR3, bug H48), no instructions, no meta | none | Specs |
| I08 | `InitializeResult::with_instructions` | `InitializeResult.with_instructions_spec`, `_fail` | `instructions := Some(s)`; a failing `into` is the outcome | caller code | Specs |
| I09 | `InitializeResult::with_server_info` | `InitializeResult.with_server_info_spec` | the server info replaced | none | Specs |
| I10 | `InitializeResult::with_protocol_version` | `InitializeResult.with_protocol_version_spec` | the version replaced | none | Specs |
| I11 | `ServerPeerInfo::new` | `ServerPeerInfo.new_spec` | `{version, capabilities, None, None, None}` | none | Specs |
| I12 | `ServerPeerInfo::with_server_info` | `ServerPeerInfo.with_server_info_spec` | `server_info := Some(info)` | none | Specs |
| I13 | `ServerPeerInfo::with_instructions` | `ServerPeerInfo.with_instructions_spec`, `_fail` | `instructions := Some(s)`; a failing `into` is the outcome | caller code | Specs |
| I14 | `From<InitializeResult> for ServerPeerInfo` | `ServerPeerInfo.Insts.CoreConvertFromInitializeResult.from_spec` | every field moved, server info wrapped in `Some` | none | Specs |
| I16a | `server_info_from_meta` (private) | `server_info_from_meta_spec` | `decodeImplementationOwned` of the value under the key, `None` if absent (IR5) | (K) | Internal |
| I16a | `server_info_from_meta` (`_fail`) | `server_info_from_meta_fail` | a reached key over `usize::MAX` bytes: fails (Lean only) | (K̄) | Internal |
| I16a | `server_info_from_meta` (all keys fit) | `server_info_from_meta_spec_of_keys_fit` | as I16a | (KF) | Internal |
| I17a | `set_server_info_on_meta` (private) | `set_server_info_on_meta_spec` | the key set to `encodeImplementation info` | none | Internal |
| I15 | `DiscoverResult::new` | `DiscoverResult.new_spec` | `COMPLETE`, versions, capabilities, no instructions, ttl 0, `Private`, no meta | none | Specs |
| I16 | `DiscoverResult::server_info` | `DiscoverResult.server_info_spec` | `None` without meta, else as I16a (IR5) | (K) | Internal |
| I16 | `…::server_info` (`_fail`) | `DiscoverResult.server_info_fail` | as I16a `_fail` | (K̄) | Internal |
| I16 | `…::server_info` (all keys fit) | `DiscoverResult.server_info_spec_of_keys_fit` | as I16 | (KF) | Internal |
| I17 | `DiscoverResult::set_server_info` | `DiscoverResult.set_server_info_spec` | meta created if absent, the key set to `encodeImplementation info` | none | Internal |
| I18 | `DiscoverResult::with_server_info` | `DiscoverResult.with_server_info_spec` | as I17 | none | Specs |
| I19 | `DiscoverResult::from_server_info` | `DiscoverResult.from_server_info_spec` | the config's capabilities, instructions and meta, its server info under the key; version dropped (IR6) | none | Specs |
| I20 | `DiscoverResult::with_ttl_ms` | `DiscoverResult.with_ttl_ms_spec` | `ttl_ms` replaced | none | Specs |
| I21 | `DiscoverResult::with_cache_scope` | `DiscoverResult.with_cache_scope_spec` | `cache_scope` replaced | none | Specs |
| I22 | `ServerPeerInfo::from_discover_result` | `ServerPeerInfo.from_discover_result_spec` | the given version, the result's capabilities, instructions, meta, and its decoded server info (IR5, IR7) | (K) | Specs |
| I22 | `…::from_discover_result` (`_fail`) | `ServerPeerInfo.from_discover_result_fail` | as I16a `_fail` | (K̄) | Specs |
| I22 | `…::from_discover_result` (all keys fit) | `ServerPeerInfo.from_discover_result_spec_of_keys_fit` | as I22 | (KF) | Specs |
| I23 | `Default for InitializeResult` | `InitializeResult.Insts.CoreDefaultDefault.default_spec` | as I07 with the all-`None` capabilities (IR3, bug H48, IR4, bug H49) | none | Specs |
| I24 | `Default for InitializeRequestParams` | `InitializeRequestParams.Insts.CoreDefaultDefault.default_spec` | no meta, `V_2026_07_28`, all-`None` capabilities, `rmcp 3.10.0` (IR3, bug H48, IR4, bug H49) | none | Specs |
| I25 | `Icon::new` | `Icon.new_spec`, `_fail` | `{src, None, None, None}`; a failing `into` is the outcome | caller code | Specs |
| I26 | `Icon::with_mime_type` | `Icon.with_mime_type_spec`, `_fail` | `mime_type := Some(s)` | caller code | Specs |
| I27 | `Icon::with_sizes` | `Icon.with_sizes_spec` | `sizes := Some(sizes)` (IR9) | none | Specs |
| I28 | `Icon::with_theme` | `Icon.with_theme_spec` | `theme := Some(theme)` | none | Specs |
| I29 | `Default for Implementation` | `Implementation.Insts.CoreDefaultDefault.default_spec` | `rmcp 3.10.0`, the optional fields `None` (IR3, bug H48) | none | Specs |
| I30 | `Implementation::new` | `Implementation.new_spec`, `_fail_name`, `_fail_version` | `{name, None, version, None, None, None}`; the first failing `into` is the outcome | caller code | Specs |
| I31 | `Implementation::from_build_env` | `Implementation.from_build_env_spec` | `rmcp 3.10.0`, the optional fields `None` (IR3, bug H48) | none | Internal |
| I32 | `Implementation::with_title` | `Implementation.with_title_spec`, `_fail` | `title := Some(s)` | caller code | Specs |
| I33 | `Implementation::with_description` | `Implementation.with_description_spec`, `_fail` | `description := Some(s)` | caller code | Specs |
| I34 | `Implementation::with_icons` | `Implementation.with_icons_spec` | `icons := Some(icons)` | none | Specs |
| I35 | `Implementation::with_website_url` | `Implementation.with_website_url_spec`, `_fail` | `website_url := Some(s)` | caller code | Specs |
| I03 | monotone | `ProtocolVersion.has_initialize_of_le` | `a ≤ b` (bytes) and `b` has the handshake: `a` has it | (P), successful call | Specs |
| I03 | the five known versions | `ProtocolVersion.mapM_has_initialize_known_versions` | `[true, true, true, true, false]` | none | Specs |
| I04 | monotone | `ProtocolVersion.known_up_to_prefix_of_le` | `a ≤ b` (bytes): `known_up_to a` is a prefix of `known_up_to b` | successful calls | Specs |
| I04 | at a known version | `ProtocolVersion.known_up_to_getElem_known_versions` | the `i`-th known version gives the first `i + 1` | none | Specs |
| I23 = I07 | `InitializeResult::default()` | `InitializeResult.default_eq_new` | `= new(ServerCapabilities::default())` | none | Specs |
| I24 = I05 | `InitializeRequestParams::default()` | `InitializeRequestParams.default_eq_new` | `= new(ClientCapabilities::default(), Implementation::default())` | none | Specs |
| I16 ∘ I17 | `set_server_info`, then `server_info` | `DiscoverResult.server_info_set_server_info` | `decodeImplementationOwned (encodeImplementation info)` (unopened, IR8) | (KF) | Internal |
| I16 ∘ I18 | `with_server_info`, then `server_info`, for an `info` that round-trips | `DiscoverResult.server_info_with_server_info_of_decode_encode` | `Some(info)` (IR8) | (KF), (RT) | Internal (MHD9a) |
| I22 ∘ I19 | `from_server_info`, then `from_discover_result` | `ServerPeerInfo.from_discover_result_from_server_info` | the given version, the config's capabilities and instructions, `decodeImplementationOwned (encodeImplementation config.server_info)` (IR8) | (KF) | Specs |
| I22 ∘ I19 | the same, for a server info that round-trips | `ServerPeerInfo.from_discover_result_from_server_info_of_decode_encode` | as above with server info `Some(config.server_info)` (IR8) | (KF), (RT) | Specs |

So 35 targets and 4 helpers (39 function statements), 15 failure companions (I02, I03, I04, I08,
I13, I16a, I16, I22, I25, I26, I30 two, I32, I33, I35), 3 corollaries under "every key fits" (I16a,
I16, I22) and 10 compositions: 67 statements, 51 for `Specs` and 16 for `Internal` (I01, I02 with
its `_fail`, I04a, I04b, I16a and I16 each with `_fail` and corollary, I17a, I17, I31, the
composition I16 ∘ I17 and, since decision MHD9a, I16 ∘ I18).

### Placement (top-level rule, computed from the bodies in `Rmcp/Funs.lean`)

Intermediate (called by another target), statements in `proofs/Proofs/Internal/Model.lean`: I01
`Default for ProtocolVersion` (called by I05, I07, I23, I24), I02 `as_str` (I03, I04, I04b; also by
the verified `meta.rs` Y15 `set_protocol_version` and Y22 `missing_required_keys`), I16
`server_info` (I22), I17 `set_server_info` (I18, I19), I31 `from_build_env` (I07, I23, I24, I29).
Private or patch-only, also `Internal`: I04a, I04b (hunk K1; reached from I04 only), I16a (I16; also
RP26 `SubscriptionsListenResultMeta::server_info` of the request/notification parameter builders,
section "Request/notification parameter builders (RP01–RP43)"), I17a (I17; also RP27
`SubscriptionsListenResultMeta::set_server_info`); their `_fail` companions and `_of_keys_fit`
corollaries go with them. The composition I16 ∘ I17 mentions intermediate functions only, so it is
`Internal`; its round-trip variant I16 ∘ I18 starts from the top-level `with_server_info` and was
placed in `Specs` when signed off, but it also mentions the intermediate I16, so by the written rule
of `formal/CONTRIBUTING.md` it moved unchanged to `Internal` (decision MHD9a, 2026-12-05).
Everything else is top-level (no target calls it; I11 `ServerPeerInfo::new` is not called by I14 or
I22, which build the struct directly; I07 is not called by I23, which builds the struct directly,
lines 1591–1601; I29 is called by no target): `Specs/Model.lean`.

### What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). No target returns a Rust `Result`. Every
postcondition determines the result: a whole-structure equality, or (I04) the slice's list through
two clauses (a prefix of the constant, and its texts), or (I17, I17a, I18, I19, I22 ∘ I19 meta) a
map through `Inserted`, which determines the entries of a sorted map (every Rust `BTreeMap`; the
entry order of an unsorted map, which exists only in Lean, is not stated; the stored map of a
fresh `_meta` is given entry by entry), or (I16, I16a) an `Option` equal to a term in the opaque
decoder. The only failures of the Lean model are the caller's `Into<String>` conversions (`_fail`
companions, in Rust's order of evaluation), the `usize::MAX` size bound of an owned protocol
version text (`_fail` companions of I02–I04; Lean only) and the same bound on a `_meta` key that
the lookup of the server-information key borrows (`_fail` companions of I16a, I16, I22; Lean
only): for each reader the premise and its `_fail` companion cover every input.

### Premises (caller must ensure)

* **caller code** (I08, I13, I25, I26, I30, I32, I33, I35): the caller's `into()` returns the
  string the hypothesis names (as `resource.rs` U01–U08, `prompt.rs`; side effects not described).
  The `_fail` companions take the failing conversion instead.
* **(P)** `Defs.Meta.VersionFits v` for the version read through `as_str` (I02 `self`, I03 `self`,
  I04 `max`; `has_initialize_of_le` both): an owned text has at most `usize::MAX` UTF-8 bytes, the
  exact success condition of the model of `String::borrow` (`fail maximumSizeExceeded` otherwise);
  a borrowed text needs nothing. Every Rust `String` meets it. **(P̄)** its negation, in the `_fail`
  companions.
* **(K) reached keys fit** (I16a, I16, I22; on the `_meta` map `m` that is read, for I16/I22 only
  when the meta is present): every key of `m` that the lookup borrows before it reaches the first
  key equal to `"io.modelcontextprotocol/serverInfo"` (the entries of
  `m.entries.takeWhile (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo"))`) has at most
  `usize::MAX` UTF-8 bytes (`Defs.Skill.UsizeFits`, i.e. `e.1.utf8ByteSize ≤ Usize.max`). Why: the
  model of `Map::get` (`serde_json.map.MapStringValue.get`, i.e. `ExtModel.HashMap.find` with the
  `Borrow<str>` of `String` and the `Eq` of `str`) borrows each key as `&str`, in entry order, and
  compares its bytes with those of the query until they are equal; the `Borrow<str>` model of
  `String` fails (`maximumSizeExceeded`) for a Lean `String` of more than `Usize.max` bytes, which
  no Rust `String` is. The model compares bytes (`utf8 e.1 = q.val`); as `Defs.utf8Bytes` is
  injective, that is `e.1 = "io.modelcontextprotocol/serverInfo"`. The premise is exactly the
  success condition: the matching key has the bytes of the literal, so it fits, and the keys after
  it are never borrowed. **(K̄)** its negation (some such key does not fit), in the `_fail`
  companions (`fail maximumSizeExceeded`). The `takeWhile` order is the entry-list order of the Lean
  model, with no meaning in Rust (where `BTreeMap::get` searches by `Ord`); the premise is a
  Lean-only size condition, met by every Rust map (precedent: F03 `get_argument`, `completion`
  section).
* **(KF) every key fits**: `Defs.Meta.KeysFit m` (every key of `m` has at most `usize::MAX` UTF-8
  bytes), which implies (K) (the `takeWhile` entries are entries of `m`). The `_of_keys_fit`
  corollaries restate I16a, I16, I22 under it, and the compositions take it (their read map is the
  written one, whose entry order `Inserted` does not state). Every Rust map meets it. Writers (I17,
  I17a, I18, I19) need no premise (`Map::insert` compares keys through `ExtModel.utf8`, which never
  fails).
* **(RT) round trip of the given value** (the two `_of_decode_encode` compositions only):
  `ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation info) = some info` for the
  specific server information `info` stored; not assumed for every value
  (`formal/docs/TRUSTED_BASE.md`, "Serde outcomes", decision YD1). Both sides are opaque
  constants, so no Lean proof can discharge it; it is backed only by the Rust tests
  `i17_external_models` and `i17_discover_result_server_info`.
* **successful calls** (`has_initialize_of_le` takes `has_initialize b = ok true`;
  `known_up_to_prefix_of_le` takes `known_up_to a = ok ra` and `known_up_to b = ok rb`): they cover
  only successful calls; I03/I04 show when calls succeed.
* No other premise: the text comparisons of I03/I04 never fail (`ExtModel.bytesCmp`), the count of
  I04a is at most 5 (`count + 1` cannot overflow, the index is checked before
  `KNOWN_VERSIONS[index]`), the `to_owned` of the literal key and of `"rmcp"`/`"3.10.0"` is of
  UTF-8 literals, and `implementation_to_value`/`implementation_from_value` are `ok` of opaque
  outcomes.

### External models used

`formal/trusted/Rmcp/FunsExternal.lean`: section "`model.rs` initialization and discovery API
(I01–I35, translation patch 17)" (drafted in this cycle): `model.prim.implementation_from_value`
(`ok (ExtModel.decodeImplementationOwned value)`, new opaque constant; I16a, I16, I22) and
`model.prim.implementation_to_value` (`ok (ExtModel.encodeImplementation server_info)`, the
reviewed opaque outcome of patch 09; I17a, I17, I18, I19). Earlier sections: `Cow`'s `Deref` (I02),
`String::borrow`/`String::deref`/`String::as_bytes` (I02, owned versions), the `PartialOrd` of
`str` through `partial_cmp` and `ExtModel.bytesCmp` (I03, I04b), `str::to_owned` (I17a, I31),
`Map::get` with `Q = str` (`ExtModel.HashMap.find`; I16a) and `Map::insert` (`ExtModel.mapInsert`;
I17a), the `Default` of `Map` (I17, through the derived `Default` of `MetaObject`),
`Option::as_ref`, `Option`'s `Try::branch`/`FromResidual::from_residual` (I16),
`Option::and_then` (I16a), `Option::get_or_insert_default` (I17), the `Default` of `Option` (I23,
I24, through the derived `Default` of `ServerCapabilities`/`ClientCapabilities`). From the Aeneas
library: `Slice.len`, `Slice.index_usize`, the `RangeTo` index of a slice (I04, I04b), `loop`
(I04a). No statement opens `decodeImplementationOwned` or `encodeImplementation`
(`formal/docs/TRUSTED_BASE.md`, "Serde outcomes", decision YD1); their round trip is assumed for
no value: the two `_of_decode_encode` compositions take it as the premise (RT) on the specific
value stored.

### Not covered

Allocation failure; the `env!` expansion itself (Charon records `CARGO_CRATE_NAME` and
`CARGO_PKG_VERSION` of the translated build as the literals `"rmcp"` and `"3.10.0"`; a build of
another crate version would give another literal, IR3, bug H48); the derived `Default` of
`ServerCapabilities`/`ClientCapabilities` beyond the values they produce (I23, I24); the serde
(de)serialization of the types (wire forms, `camelCase`, `_meta`, `skip_serializing_if`) and the
derived `Clone`/`PartialEq`/`Debug`/`Hash`/`PartialOrd`; `Display for ProtocolVersion`; the
`RequestParamsMeta` impl of `InitializeRequestParams` (lines 1265–1272); the constants
`LATEST_WITH_INITIALIZE` and `STANDARD_HEADERS` (not translated); a stack overflow of the recursive
`Value` clone, decode or drop under the server-info key (stated exception of the patch-17 models);
the `serde_json` feature `preserve_order` (the `Inserted` sortedness clause; off in the translated
configuration); drop glue of replaced fields; caller `Into` side effects; the callers in
`service/server.rs` (`negotiate_protocol_version`, lines 478–509; its callers `handler/server.rs`
lines 431–436, `service/server.rs` line 699, `transport/streamable_http_server/tower.rs` line 497)
and `service/client.rs` (lines 306–318, 996–1006, 1071–1089; `select_protocol_version`, lines
281–292), described only in IR1, IR4, bug H49, IR7 and IR10, bug H50.

### Bugs and recorded behaviours (decision IS2)

Stated exactly; signed off 2026-12-02 (decision IS1). Classified on 2026-12-02 (decision IS2): IR3
is bug **H48**, IR4 is bug **H49** and IR10 is bug **H50**, all of low severity
(`formal/docs/FINDINGS.md`, "Bugs found"; IR10 concerns `negotiate_protocol_version`, which is not
a target); IR1, IR2 and IR5–IR9 are recorded behaviours, not bugs. (The prefix `IR` avoids a clash
with R1–R11, ZR1–ZR11.)

* **IR1** (`has_initialize` is a byte comparison with `"2026-07-28"`): `as_str() <
  NO_INITIALIZE.as_str()` (lines 230–232), the lexicographic order of the UTF-8 bytes, for every
  string, not a date comparison. The doc (lines 221–223) says unknown versions "are compared
  lexically, which orders correctly because every revision is dated YYYY-MM-DD"; outside that form
  the result is the byte order: `""`, `"10000-01-01"` (a later date with a five-digit year) and
  `"1.0"` have the handshake; `"2026-07-28-draft"`, `"draft"`, `"DRAFT-2026"` and `"2026-7-1"` do
  not. `has_initialize_spec`; patch-02 test `i17_protocol_version` checks `""`, `"10000-01-01"`,
  `"2026-07-28-draft"`, `"draft"`, `"DRAFT-2026"`, `"é"` and `"２０２５"` (`"1.0"` and `"2026-7-1"`
  follow from the statement and are not tested). The server's `negotiate_protocol_version`
  (`service/server.rs` lines 478–509, at 483 and 486) and the client (`service/client.rs` lines 310,
  1000) branch on it.
* **IR2** (`known_up_to` is the same byte order): the known versions whose text is `≤` the bytes of
  `max` (lines 263–269), so `"10000-01-01"` gives `[]`, `"9"`, `"draft"` and `"2026-07-28-draft"`
  give all five, `"2024-11-05a"` the first; `max` need not be a known version (documented, lines
  238–239). `known_up_to_spec`; patch-02 test `i17_known_up_to` checks `"10000-01-01"`, `"9"`,
  `"2026-07-28-draft"`, `"2024-11-05a"` and `"2025-06-18é"` (`"draft"` follows from the statement
  and is not tested).
* **IR3** (bug H48, low severity; the SDK's own identity): `Implementation::from_build_env` (lines
  1721–1730) is `env!("CARGO_CRATE_NAME")`/`env!("CARGO_PKG_VERSION")`, expanded when rmcp itself is
  compiled, so it is always `"rmcp"`/`"3.10.0"` (at `7caec76`), never the application's name.
  Through it `Implementation::default()` (I29), `InitializeResult::new` (I07, the documented
  `ServerConfig::new`), `InitializeResult::default()` (I23) and `InitializeRequestParams::default()`
  (I24) identify the application to its peer as `rmcp 3.10.0` unless `with_server_info` (or the
  field) replaces it; `InitializeRequestParams::new` (I05) takes the client info as an argument.
  Statements I07, I23, I24, I29, I31.
* **IR4** (bug H49, low severity; the default version has no handshake):
  `ProtocolVersion::default()` is `LATEST` = `V_2026_07_28` = `NO_INITIALIZE` (lines 156–160, 176,
  183), for which `has_initialize` is `false`; so `InitializeRequestParams::new`/`default()` and
  `InitializeResult::new`/`default()` carry a version that, by the doc of `LATEST_WITH_INITIALIZE`
  (lines 185–201), a server replying to the handshake "can never name". The SDK's negotiation
  compensates (`negotiate_protocol_version`, `service/server.rs` lines 478–509): when the requested
  version is a supported version with the handshake (line 483) it is answered as is; otherwise the
  `preferred_fallback` is used if it has the handshake, and else the newest supported version that
  has one (lines 486–490); when there is none it returns `UNSUPPORTED_PROTOCOL_VERSION` (lines
  491–500). The `preferred_fallback` is the version of the handler's `InitializeResult`:
  `get_info().protocol_version` in `ServerHandler::negotiate_initialize` (`handler/server.rs` lines
  431–436), and the version of the handler's response at `service/server.rs` line 699 and
  `transport/streamable_http_server/tower.rs` line 497 (the fallback is not checked against the
  supported list, IR10, bug H50). Statements I01, I05, I07, I23, I24.
* **IR5** (`server_info` conflates three cases): `DiscoverResult::server_info` (lines 1523–1525,
  `server_info_from_meta`, lines 1497–1500) returns `None` when `_meta` is absent, when the key is
  absent, and when the stored value does not decode (`from_value(..).ok()`); the caller cannot tell
  them apart. Unknown fields inside the value are ignored by the derived decoder (Rust test
  `i17_discover_result_server_info`; only through the opaque decoder here). I16, I16a, I22.
* **IR6** (`from_server_info` drops the configured version and overwrites the key):
  `DiscoverResult::from_server_info` (lines 1539–1561) destructures the config with `..`, so its
  `protocol_version` is dropped (the result carries `supported_versions` instead), and stores the
  server info into the config's own `_meta` under `"io.modelcontextprotocol/serverInfo"`, replacing
  any value the config had there; `ttl_ms` 0 and `Private`. I19.
* **IR7** (`from_discover_result` does not check the version):
  `ServerPeerInfo::from_discover_result` (lines 1578–1587) takes `protocol_version` as given,
  without checking it against `result.supported_versions`; it drops `supported_versions`, `ttl_ms`,
  `cache_scope` and `result_type`, and keeps the whole `_meta`, including the server-info key, so
  the server info is present twice (decoded in `server_info`, encoded in `meta`). The one SDK
  caller selects the version first: `service/client.rs` lines 1072–1083,
  `select_protocol_version(&preferred_versions, &result.supported_versions)` (the first
  client-preferred version the server supports, lines 281–292; none is the error
  `NoCompatibleProtocolVersion`), then `from_discover_result(selected.clone(), result)`. I22.
* **IR8** (the discovery path round-trips the server info through serde): unlike
  `From<InitializeResult>` (I14, `Some(result.server_info)` directly), the discovery path stores
  `serde_json::to_value(info)` and reads back `serde_json::from_value(..).ok()`; the Lean statements
  give `decodeImplementationOwned (encodeImplementation info)` unopened. That this is `some info` is
  tested in Rust (`i17_external_models`, `i17_discover_result_server_info`) and not assumed in Lean
  for every value; the `_of_decode_encode` variants give `Some(info)` under the premise (RT) on the
  specific `info`. (RT) concerns opaque constants, so no Lean proof can discharge it; it is backed
  only by those two Rust tests. `server_info_set_server_info`,
  `from_discover_result_from_server_info`, `server_info_with_server_info_of_decode_encode`,
  `from_discover_result_from_server_info_of_decode_encode`.
* **IR9** (setters do not validate or normalise): `with_instructions("")` gives `Some("")`;
  `with_sizes(vec![])` gives `Some(vec![])`; `Icon::new` does not check that `src` is a URI or
  data URI, `with_sizes` that each size is `WxH` or `"any"` (the field doc, line 1646, says
  "should"), `with_mime_type` a MIME type, `with_website_url` a URL; `Implementation::new` accepts
  any `name` and `version`, the empty string included (lines 1710–1719); no setter clears a field.
  I08, I13, I25–I28, I30, I32–I35.
* **IR10** (bug H50, low severity; the negotiated version is not checked against the supported list;
  not a target, recorded as context for IR4, bug H49): `negotiate_protocol_version`
  (`service/server.rs` lines 478–509) returns `preferred_fallback` whenever it has the handshake
  (lines 486–488), without checking it against `server_supported`. In
  `ServerHandler::negotiate_initialize` (`handler/server.rs` lines 431–436) `preferred_fallback` is
  `get_info().protocol_version`, and the list is `supported_protocol_versions()`, whose doc (lines
  439–445) says that it bounds what the negotiation of the initialization request may agree to;
  the doc of `negotiate_protocol_version` (lines 460–462) says that a server that narrows the list
  is never made to answer the initialization request with a version it cannot serve (both
  paraphrased). Example: `protocol_version = V_2025_11_25` in
  `get_info()`, `supported_protocol_versions()` = `known_up_to(&V_2025_06_18)` (the first three
  known versions), the client requests `"2025-11-25"`: line 483 fails (not in the list), line 486
  succeeds, and the server answers `2025-11-25`, a version it does not support. The same holds on
  the paths at `service/server.rs` line 699 and `transport/streamable_http_server/tower.rs` line
  497, which pass the handler response's version as `preferred_fallback`. No Lean statement covers
  it.

### Rust tests

Upstream `mod tests` of `model.rs` (from line 5171): `known_versions_are_ordered_oldest_first`
(5177–5185, the sortedness that makes I04's prefix a filter),
`latest_with_initialize_is_the_newest_known_version_that_has_one` (5190–5202),
`has_initialize_splits_known_versions_at_no_initialize` (5204–5213, each known version's
`has_initialize` agrees with `< NO_INITIALIZE`; `mapM_has_initialize_known_versions`),
`known_up_to_includes_the_ceiling_itself`,
`known_up_to_the_newest_version_yields_every_known_version`,
`known_up_to_an_unknown_ceiling_stops_at_the_versions_below_it`,
`known_up_to_a_ceiling_below_every_known_version_is_empty` (5215–5248; I04,
`known_up_to_getElem_known_versions`); doc tests of `has_initialize` (lines 225–228) and
`known_up_to` (lines 253–261). Patch-02 module `initialization_boundary_tests` (ID tests, expected
values from the upstream source): `i17_protocol_version` (I01–I03, IR1), `i17_known_up_to` (I04,
IR2), `i17_initialize_request_params` (I05, I06, I24), `i17_initialize_result` (I07–I10, I23,
`default_eq_new`), `i17_server_peer_info` (I11–I14), `i17_discover_result_builders` (I15, I20,
I21), `i17_discover_result_server_info` (I16–I19, I22, IR5–IR8), `i17_icon_builders` (I25–I28),
`i17_implementation_builders` (I29–I35, IR3, bug H48), `i17_external_models` (the two prim models).

### Source lines

Line numbers in the docstrings are upstream `7caec76` unless marked "patched". The patched copy is
`.llbc/work/crates/rmcp/src/model.rs` (patches 01–16) with patch 17 applied (`patch -p1 -F 0`);
its lines are those of the generated `Source:` comments of `Rmcp/Funs.lean`. Patch 01 adds two
lines near the top; hunk K1 adds 13 lines after upstream line 262; hunk D1 adds four comment/
attribute lines before `server_info_from_meta` and hunk D2 removes one line inside
`set_server_info_on_meta`. So a patched line is upstream + 2 up to line 262, + 15 for lines
263–1496 (except inside K1), + 19 for lines 1497–1504, and + 18 for lines 1505–1755 (every target
line). Later lines are also shifted by patches 15 and 16 (e.g. upstream 2479 is patched 2520,
upstream 3598 patched 3639); the module `prim`, which hunks D1 and D2 extend, is patched lines
3706–3720 (`mod prim {` at 3706).

| ID | Function | Upstream lines | Patched lines |
|---|---|---|---|
| I01 | `Default for ProtocolVersion` | 156–160 | 158–162 |
| I02 | `ProtocolVersion::as_str` | 213–215 | 215–217 |
| I03 | `ProtocolVersion::has_initialize` | 230–232 | 232–234 |
| I04 | `ProtocolVersion::known_up_to` | 263–269 | 265–268 (hunk K1) |
| I04a | `ProtocolVersion::count_known_up_to` | none (patch-only) | 274–280 (hunk K1) |
| I04b | `ProtocolVersion::known_at_most` | none (patch-only) | 282–284 (hunk K1) |
| I05 | `InitializeRequestParams::new` | 1250–1257 | 1265–1272 |
| I06 | `InitializeRequestParams::with_protocol_version` | 1259–1262 | 1274–1277 |
| I07 | `InitializeResult::new` | 1298–1306 | 1313–1321 |
| I08 | `InitializeResult::with_instructions` | 1309–1312 | 1324–1327 |
| I09 | `InitializeResult::with_server_info` | 1315–1318 | 1330–1333 |
| I10 | `InitializeResult::with_protocol_version` | 1321–1324 | 1336–1339 |
| I11 | `ServerPeerInfo::new` | 1406–1414 | 1421–1429 |
| I12 | `ServerPeerInfo::with_server_info` | 1417–1420 | 1432–1435 |
| I13 | `ServerPeerInfo::with_instructions` | 1423–1426 | 1438–1441 |
| I14 | `From<InitializeResult> for ServerPeerInfo` | 1430–1438 | 1445–1453 |
| I16a | `server_info_from_meta` | 1497–1500 | 1516–1519 (hunk D1) |
| I17a | `set_server_info_on_meta` | 1502–1506 | 1521–1524 (hunk D2) |
| I15 | `DiscoverResult::new` | 1510–1520 | 1528–1538 |
| I16 | `DiscoverResult::server_info` | 1523–1525 | 1541–1543 |
| I17 | `DiscoverResult::set_server_info` | 1528–1530 | 1546–1548 |
| I18 | `DiscoverResult::with_server_info` | 1533–1536 | 1551–1554 |
| I19 | `DiscoverResult::from_server_info` | 1539–1561 | 1557–1579 |
| I20 | `DiscoverResult::with_ttl_ms` | 1564–1567 | 1582–1585 |
| I21 | `DiscoverResult::with_cache_scope` | 1570–1573 | 1588–1591 |
| I22 | `ServerPeerInfo::from_discover_result` | 1578–1587 | 1596–1605 |
| I23 | `Default for InitializeResult` | 1592–1600 | 1610–1618 |
| I24 | `Default for InitializeRequestParams` | 1605–1612 | 1623–1630 |
| I25 | `Icon::new` | 1657–1664 | 1675–1682 |
| I26 | `Icon::with_mime_type` | 1667–1670 | 1685–1688 |
| I27 | `Icon::with_sizes` | 1673–1676 | 1691–1694 |
| I28 | `Icon::with_theme` | 1679–1682 | 1697–1700 |
| I29 | `Default for Implementation` | 1703–1705 | 1721–1723 |
| I30 | `Implementation::new` | 1710–1719 | 1728–1737 |
| I31 | `Implementation::from_build_env` | 1721–1730 | 1739–1748 |
| I32 | `Implementation::with_title` | 1733–1736 | 1751–1754 |
| I33 | `Implementation::with_description` | 1739–1742 | 1757–1760 |
| I34 | `Implementation::with_icons` | 1745–1748 | 1763–1766 |
| I35 | `Implementation::with_website_url` | 1751–1754 | 1769–1772 |

Definitions used (no new definition): `Defs.utf8Bytes`, `Defs.Meta.versionBytes`,
`Defs.Meta.VersionFits`, `Defs.Meta.KeysFit`, `Defs.Meta.Inserted`, `Defs.Skill.mapLookup`,
`Defs.Skill.UsizeFits`.
## Sampling API (O01–O45)

The 45 targets of the sampling API of `model.rs` (upstream lines 2894–3489 and 4499–4533):
`ToolChoice` (O01 `auto`, O02 `required`, O03 `none`), `SamplingContent` (O04 `Default`, O05
`iter`, O09 `From<T>`, O10 `From<Vec<T>>`, O24 `TryFrom<ContentBlock>`),
`SamplingMessageContentBlock` (O06 `as_text`, O07 `as_tool_use`, O08 `as_tool_result`, O11
`text`, O12 `tool_use`, O13 `tool_result`, O20 `From<TextContent>`, O21 `From<String>`, O22
`From<&str>`, O23 `TryFrom<ContentBlock>`), `SamplingMessage` (O14 `new`, O15 `new_multiple`, O16
`user_text`, O17 `assistant_text`, O18 `user_tool_result`, O19 `assistant_tool_use`),
`CreateMessageRequestParams` (O25 `new`, O26–O33 the eight setters, O34 `validate`),
`ModelPreferences` (O35 `new`, O36–O39 the four setters, O40 `Default`), `ModelHint` (O41 `new`)
and `CreateMessageResult` (O42 `new`, O43 `with_stop_reason`, O44 `with_model`, O45 `validate`),
plus the helpers of O34: the private upstream `validate_tool_use_result_balance` (O34a) and the
patch-only `validate_messages` (O34b), `validate_message` (O34c), `collect_pending` (O34d),
`push_tool_use_ids` (O34e) and `take_tool_result_ids` (O34f) of hunks V1 and V2 of translation
patch 18. Not targets (decision OD4): `SamplingContent::{into_vec, is_empty, len, first}` (M09–M12,
above), the `RequestParamsMeta` impl of `CreateMessageRequestParams` (lines 3230–3237), the
derived, serde and schemars impls and the `STOP_REASON_*` constants (lines 4509–4512). The four
`f32` setters (O29, O37–O39) are targets; `F32` stays abstract (decisions OD5, XD3): their
statements state the field that is set, with the value unchanged, and nothing about the float.
Signed off by the spec owner on 2026-12-03 (decision OS1) and proved in
`formal/proofs/Proofs/Model/Sampling.lean`; the theorem docstrings below are the signed-off text,
with the bug numbers of decision OS2 added. The 71 top-level statements are restated below (in
source order, see "Statements here", the concrete vectors and compositions last), each as
`Theorems.model.<Type>.<name>`, where `<name>` is the spec theorem's name without `_spec`
(`Insts.CoreDefaultDefault.default_spec` becomes `Insts.CoreDefaultDefault.default`); the 29 about
intermediate, private or patch-only functions are in `formal/proofs/Proofs/Internal/Model.lean`.
Linkage (decision OD1): `patch-18` for O05 (hunk E1), O34 with its helpers (hunks V1, V2), O42–O45
(hunks R1–R3; O43 only through the type of hunk R1); `ORIGINAL` for the other 39 targets; line
numbers are upstream `7caec76` unless marked "patched" (see "Source lines"). Definitions used: the
definitions of `formal/specs/Defs/Sampling.lean` (namespace `Defs.Sampling`, signed off with the
statements, decision OS1; see the end of this section), `Defs.utf8Bytes`, `Defs.Skill.UsizeFits`.

| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| O01 | `ToolChoice::auto` | `ToolChoice.auto_spec` | `{mode: Some(Auto)}` | none | Specs |
| O02 | `ToolChoice::required` | `ToolChoice.required_spec` | `{mode: Some(Required)}` | none | Specs |
| O03 | `ToolChoice::none` | `ToolChoice.none_spec` | `{mode: Some(None)}` (OR10) | none | Specs |
| O04 | `Default for SamplingContent<T>` | `SamplingContent.Insts.CoreDefaultDefault.default_spec` | `Multiple(vec![])` (OR11) | none | Specs |
| O05 | `SamplingContent::iter` (patch 18) | `SamplingContent.iter_spec` | the items: `[x]` for `Single(x)`, `v` for `Multiple(v)` | none | Internal |
| O06 | `SamplingMessageContentBlock::as_text` | `SamplingMessageContentBlock.as_text_spec` | `Some(t)` for `Text(t)`, else `None` | none | Specs |
| O07 | `…::as_tool_use` | `SamplingMessageContentBlock.as_tool_use_spec` | `Some(u)` for `ToolUse(u)`, else `None` | none | Specs |
| O08 | `…::as_tool_result` | `SamplingMessageContentBlock.as_tool_result_spec` | `Some(r)` for `ToolResult(r)`, else `None` | none | Specs |
| O09 | `From<T> for SamplingContent<T>` | `SamplingContent.Insts.CoreConvertFrom.from_spec` | `Single(item)` | none | Specs |
| O10 | `From<Vec<T>> for SamplingContent<T>` | `SamplingContent.Insts.CoreConvertFromVec.from_spec` | `Multiple(items)` | none | Specs |
| O11 | `SamplingMessageContentBlock::text` | `SamplingMessageContentBlock.text_spec`, `_fail` | `Text {text, None, None}` | caller code | Internal |
| O12 | `…::tool_use` | `SamplingMessageContentBlock.tool_use_spec`, `_fail_id`, `_fail_name` | `ToolUse {id, name, input, None}`; the first failing `into`, `id` first | caller code | Internal |
| O13 | `…::tool_result` | `SamplingMessageContentBlock.tool_result_spec`, `_fail` | `ToolResult {None, id, content, None, None}` | caller code | Internal |
| O14 | `SamplingMessage::new` | `SamplingMessage.new_spec`, `_fail` | `{role, Single(block), None}` | caller code (`Into<Block>`) | Internal |
| O15 | `SamplingMessage::new_multiple` | `SamplingMessage.new_multiple_spec` | `{role, Multiple(contents), None}` | none | Specs |
| O16 | `SamplingMessage::user_text` | `SamplingMessage.user_text_spec`, `_fail` | `{User, Single(Text {s, None, None}), None}` | caller code | Specs |
| O17 | `SamplingMessage::assistant_text` | `SamplingMessage.assistant_text_spec`, `_fail` | `{Assistant, Single(Text …), None}` | caller code | Specs |
| O18 | `SamplingMessage::user_tool_result` | `SamplingMessage.user_tool_result_spec`, `_fail` | `{User, Single(ToolResult …), None}` | caller code | Specs |
| O19 | `SamplingMessage::assistant_tool_use` | `SamplingMessage.assistant_tool_use_spec`, `_fail_id`, `_fail_name` | `{Assistant, Single(ToolUse …), None}` | caller code | Specs |
| O20 | `From<TextContent> for SamplingMessageContentBlock` | `SamplingMessageContentBlock.Insts.CoreConvertFromTextContent.from_spec` | `Text(text)` | none | Specs |
| O21 | `From<String> for SamplingMessageContentBlock` | `SamplingMessageContentBlock.Insts.CoreConvertFromString.from_spec` | `Text {text, None, None}` | none | Specs |
| O22 | `From<&str> for SamplingMessageContentBlock` | `SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from_spec`, `_fail` | `Text {s, None, None}` for the string `s` of the bytes | (U); `_fail`: (Ū) | Specs |
| O23 | `TryFrom<ContentBlock> for SamplingMessageContentBlock` | `SamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from_spec` | text, image, audio moved; resource, resource link: `Err` of the exact text (OR9) | none | Internal |
| O24 | `TryFrom<ContentBlock> for SamplingContent<Block>` | `SamplingContentSamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from_spec` | as O23 wrapped in `Single` | none | Specs |
| O25 | `CreateMessageRequestParams::new` | `CreateMessageRequestParams.new_spec` | `messages`, `max_tokens`, every other field `None` | none | Specs |
| O26 | `…::with_model_preferences` | `CreateMessageRequestParams.with_model_preferences_spec` | `model_preferences := Some(p)` (OR7) | none | Specs |
| O27 | `…::with_system_prompt` | `CreateMessageRequestParams.with_system_prompt_spec`, `_fail` | `system_prompt := Some(s)` | caller code | Specs |
| O28 | `…::with_include_context` | `CreateMessageRequestParams.with_include_context_spec` | `include_context := Some(c)` | none | Specs |
| O29 | `…::with_temperature` | `CreateMessageRequestParams.with_temperature_spec` | `temperature := Some(t)`, `t` unchanged, unchecked (OR7) | none | Specs |
| O30 | `…::with_stop_sequences` | `CreateMessageRequestParams.with_stop_sequences_spec` | `stop_sequences := Some(v)` (OR7) | none | Specs |
| O31 | `…::with_metadata` | `CreateMessageRequestParams.with_metadata_spec` | `metadata := Some(m)` | none | Specs |
| O32 | `…::with_tools` | `CreateMessageRequestParams.with_tools_spec` | `tools := Some(v)` (OR7) | none | Specs |
| O33 | `…::with_tool_choice` | `CreateMessageRequestParams.with_tool_choice_spec` | `tool_choice := Some(c)` | none | Specs |
| O34 | `CreateMessageRequestParams::validate` (patch 18) | `CreateMessageRequestParams.validate_spec` | `validateResult`: the first message error, else the balance result (OR1–OR6; bugs H51, H52) | (V) | Specs |
| O34 | `…::validate` (`Ok` iff) | `CreateMessageRequestParams.validate_eq_ok_iff` | `Ok(())` iff no message error and no id pending or unmatched | (V) | Specs |
| O34 | `…::validate` (`_fail`, four) | `CreateMessageRequestParams.validate_fail_pending`, `_fail_unmatched_id`, `_fail_unmatched_message`, `_fail_unbalanced_message` | the Lean-only and size failures, exactly (complement of (V)) | (V̄) cases | Specs |
| O34c | `validate_message` (patch-only) | `CreateMessageRequestParams.validate_message_spec` | `messageError`: the first role error of an item, else the mixing error | none | Internal |
| O34a | `validate_tool_use_result_balance` (private) | `CreateMessageRequestParams.validate_tool_use_result_balance_spec` | `balanceResult`: unmatched id (verbatim), or the remaining ids in `Debug` form, or `Ok` (OR4, bug H52) | (B) | Internal |
| O34a | `…_balance` (`_fail`, four) | `CreateMessageRequestParams.validate_tool_use_result_balance_fail_pending`, `_fail_unmatched_id`, `_fail_unmatched_message`, `_fail_unbalanced_message` | as the four of O34 (complement of (B)) | (B̄) cases | Internal |
| O34b | `validate_messages` (patch-only) | `CreateMessageRequestParams.validate_messages_spec` | `messagesError`: the first message's error, in order | none | Internal |
| O34d | `collect_pending` (patch-only) | `CreateMessageRequestParams.collect_pending_spec` | `collectPending`: the pending ids, or the first unmatched id with the pending ids at that point | (C) | Internal |
| O34d | `collect_pending` (`_fail`, three) | `CreateMessageRequestParams.collect_pending_fail_pending`, `_fail_unmatched_id`, `_fail_unmatched_message` | `maximumSizeExceeded`, `maximumSizeExceeded`, `panic` (complement of (C)) | (C̄) cases | Internal |
| O34e | `push_tool_use_ids` (patch-only) | `CreateMessageRequestParams.push_tool_use_ids_spec`, `_fail` | the message's ToolUse ids appended in order | (E); `_fail`: (Ē) | Internal |
| O34f | `take_tool_result_ids` (patch-only) | `CreateMessageRequestParams.take_tool_result_ids_spec` | `takeToolResults`: each ToolResult id must be pending and removes every pending copy (OR1, bug H51) | (T) | Internal |
| O34f | `take_tool_result_ids` (`_fail`, two) | `CreateMessageRequestParams.take_tool_result_ids_fail_unmatched_id`, `_fail_unmatched_message` | `maximumSizeExceeded`, `panic` (complement of (T)) | (T̄) cases | Internal |
| O35 | `ModelPreferences::new` | `ModelPreferences.new_spec` | every field `None` | none | Internal |
| O36 | `ModelPreferences::with_hints` | `ModelPreferences.with_hints_spec` | `hints := Some(v)` | none | Specs |
| O37 | `…::with_cost_priority` | `ModelPreferences.with_cost_priority_spec` | `cost_priority := Some(p)`, unchecked (OR7) | none | Specs |
| O38 | `…::with_speed_priority` | `ModelPreferences.with_speed_priority_spec` | `speed_priority := Some(p)`, unchecked (OR7) | none | Specs |
| O39 | `…::with_intelligence_priority` | `ModelPreferences.with_intelligence_priority_spec` | `intelligence_priority := Some(p)`, unchecked (OR7) | none | Specs |
| O40 | `Default for ModelPreferences` | `ModelPreferences.Insts.CoreDefaultDefault.default_spec` | every field `None` | none | Specs |
| O41 | `ModelHint::new` | `ModelHint.new_spec`, `_fail` | `{name: Some(s)}` | caller code | Specs |
| O42 | `CreateMessageResult::new` (patch 18) | `CreateMessageResult.new_spec` | `{model_id, None, message}`, role not checked (OR8) | none | Specs |
| O43 | `CreateMessageResult::with_stop_reason` (patch 18) | `CreateMessageResult.with_stop_reason_spec`, `_fail` | `stop_reason := Some(s)`, any text (OR7) | caller code | Specs |
| O44 | `CreateMessageResult::with_model` (patch 18) | `CreateMessageResult.with_model_spec`, `_fail` | `model_id := s` | caller code | Specs |
| O45 | `CreateMessageResult::validate` (patch 18) | `CreateMessageResult.validate_spec` | `Ok` iff the role is `Assistant`, else `Err` of the exact text; content not read (OR8) | none | Specs |
| O34 | no tool items | `CreateMessageRequestParams.validate_eq_ok_of_no_tool_items` | `Ok(())` when no message holds a ToolUse or ToolResult | none | Specs |
| O34 | vector (OR1, bug H51) | `CreateMessageRequestParams.validate_duplicate_tool_use_ids` | `[use a, use a, result a]`: `Ok(())` | none | Specs |
| O34 | vector (OR1, bug H51) | `CreateMessageRequestParams.validate_duplicate_tool_use_ids_multiple` | one assistant message `[use a, use a]`, then `result a`: `Ok(())` | none | Specs |
| O34 | vector (OR2) | `CreateMessageRequestParams.validate_tool_result_before_tool_use` | `[result a, use a]`: unmatched `a` | none | Specs |
| O34 | vector (OR2) | `CreateMessageRequestParams.validate_repeated_tool_result` | `[use a, result a, result a]`: unmatched `a` | none | Specs |
| O34 | vector (OR3) | `CreateMessageRequestParams.validate_role_error_before_mixed_content` | user `[result a, text, use b]`: the ToolUse role error | none | Specs |
| O34 | vector | `CreateMessageRequestParams.validate_mixed_tool_result_content` | user `[result a, text]`: the mixing error | none | Specs |
| O34 | vector | `CreateMessageRequestParams.validate_tool_result_in_assistant_message` | assistant `result a`: the ToolResult role error | none | Specs |
| O34 | vector (OR3) | `CreateMessageRequestParams.validate_role_error_before_balance` | `[use a, user use b]`: the role error, not the balance error | none | Specs |
| O34 | vector (OR4, bug H52) | `CreateMessageRequestParams.validate_unbalanced_tool_uses` | `[use a, use b"c, use a]`: `ToolUse with id(s) ["a", "b\"c", "a"] not balanced with ToolResult` | none | Specs |
| O34 | vector (OR4, bug H52) | `CreateMessageRequestParams.validate_unmatched_id_verbatim` | `[use a, result it's]`: `ToolResult with toolUseId 'it's' has no matching ToolUse` | none | Specs |
| O34 | vector (OR5) | `CreateMessageRequestParams.validate_empty_messages` | no messages: `Ok(())` | none | Specs |
| O34 | vector (OR5) | `CreateMessageRequestParams.validate_empty_content` | one message with `Multiple(vec![])`: `Ok(())` | none | Specs |
| O34 ∘ O25 ∘ O16/O17 | text messages | `CreateMessageRequestParams.validate_new_of_text_messages` | `Ok(())` for messages built by `user_text`/`assistant_text` | successful calls | Specs |
| O34 ∘ O25 ∘ O19, O18 | a tool round trip | `CreateMessageRequestParams.validate_new_tool_round_trip` | `[assistant_tool_use(i, …), user_tool_result(i, …)]`: `Ok(())` | caller code (`id`, `tool_use_id`), successful calls | Specs |
| O34 ∘ O25 ∘ O19 | a tool use without result | `CreateMessageRequestParams.validate_new_assistant_tool_use` | `Err` of the balance text of `[i]` | caller code (`id`), successful calls, (M) | Specs |
| O45 ∘ O42 ∘ O17 | `assistant_text`, `new`, `validate` | `CreateMessageResult.validate_new_assistant_text` | `Ok(())` | successful calls | Specs |
| O45 ∘ O42 ∘ O16 | `user_text`, `new`, `validate` | `CreateMessageResult.validate_new_user_text` | `Err("CreateMessageResult role must be 'assistant'")` (OR8) | successful calls | Specs |
| O40 = O35 | `ModelPreferences::default()` | `ModelPreferences.default_eq_new` | `= ModelPreferences::new()` | none | Internal |

So 45 targets and 6 helpers (51 function statements), 29 failure companions for 18 functions
(O11, O12 two, O13, O14, O16, O17, O18, O19 two, O22, O27, O34 four, O34a four, O34d three, O34e,
O34f two, O41, O43, O44), one `Ok`-iff corollary and one general corollary of O34, 12 concrete
vectors of O34 and 6 compositions: 100 statements, 71 for `Specs` and 29 for `Internal` (O05, O11
with `_fail`, O12 with two `_fail`, O13 with `_fail`, O14 with `_fail`, O23, O35, the six helpers
with their 10 `_fail` companions, and `default_eq_new`).

### Placement (top-level rule, computed from the bodies in `Rmcp/Funs.lean`)

Intermediate (called by another target), statements in `proofs/Proofs/Internal/Model.lean`: O05
`SamplingContent::iter` (called by the helpers `validate_message`, `push_tool_use_ids`,
`take_tool_result_ids` of O34; `Rmcp/Funs.lean` with sha256 `06c978d7…`, lines 11555, 11623, 11786,
11838), O11 `SamplingMessageContentBlock::text` (O16, O17, O21, O22; lines 11205, 11218, 11266,
11274), O12 `tool_use` (O19; line 11247), O13 `tool_result` (O18; line 11231), O14
`SamplingMessage::new` (O16–O19, lines 11206, 11219, 11233, 11249, with the identity `Into` of
`SamplingMessageContentBlock`), O23 `TryFrom<ContentBlock> for SamplingMessageContentBlock` (O24;
line 11320), O35 `ModelPreferences::new` (O40; line 12011). Private or patch-only, also `Internal`:
`validate_tool_use_result_balance` (private upstream, reached from O34 only), `validate_messages`,
`validate_message`, `collect_pending`, `push_tool_use_ids`, `take_tool_result_ids` (patch-only,
hunks V1, V2; reached from O34 only); their companions go with them. The composition
`ModelPreferences.default_eq_new` mentions the intermediate O35, so it is `Internal`. Everything
else is top-level (no target calls it; O20–O22 are not called by O14, whose callers pass the
identity `Into` (`core.convert.IntoFrom (core.convert.FromSame _)`), and no target calls O01–O04,
O06–O10, O15–O19, O24–O34, O36–O45): `Specs/Model.lean`. The two `model::prim` functions of hunk V2
are trusted models (`formal/trusted/Rmcp/FunsExternal.lean`), not targets, and get no statement
here.

Effect on earlier statements (decision OD8, 2026-12-03): the sampling API makes the `content.rs`
constructors B14 `ToolUseContent::new` (called by O12 `tool_use`, reached from O19
`assistant_tool_use`) and B15 `ToolResultContent::new` (called by O13 `tool_result`, reached from
O18 `user_tool_result`) intermediate; their five signed-off statements (`ToolUseContent.new`,
`new_fail_id`, `new_fail_name`, `ToolResultContent.new`, `new_fail`) and their restatements moved
unchanged from `formal/specs/Specs/Model/Content.lean` to
`formal/proofs/Proofs/Internal/Model/Content.lean` (32 top-level and 17 internal statements of
`content.rs`, previously 37 and 12). B01 `TextContent::new`, called by O11, was already
intermediate (called by B17) and restated there.

### What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). The postcondition of every `_spec` statement,
failure companion and vector determines the result (the corollary `validate_eq_ok_iff` states only
the `Ok` case exactly; the compositions take successful calls): a whole-structure equality, a
`match` whose arms each fix one value, the list of a vector (O05, O34d–O34f: a Lean `Vec` is
determined by its list), or an equality with a `Defs.Sampling` definition that computes the value
(O34 and its helpers). For the functions that return a Rust `Result` (O23, O24, O34, O34a–O34d,
O34f, O45) the statement gives the `Ok` case and every `Err` case, in the Rust order of checks:
through the `match` of the statement (O23, O24, O45) or the order of the definition
(`Defs.Sampling.validateResult` and the definitions it uses, whose docstrings list the checks in the
Rust order with their lines). The failures of the Lean model are the caller's conversions (`_fail`
companions, in Rust's order of evaluation), the UTF-8 of a `&str` (O22, Lean only), and for O34: a
pending-id vector longer than `usize::MAX` (Lean only), an unmatched id of more than `usize::MAX`
bytes (Lean only) and an error text of more than `isize::MAX` bytes (`panic`); for each the premise
and its `_fail` companions cover every input.

The `panic` of the error texts is the models' `ExtModel.growString`, which panics when the text
would exceed `isize::MAX` bytes (`ExtModel.maxStringBytes`). The unmatched text reaches that with an
id of nearly `isize::MAX` bytes, the balance text (about `4n + 6b + c` bytes for `n` ids of `b`
bytes in all, since `Debug` escapes a byte into up to 6, e.g. `\u{1f}`) with ids totalling at least
about `isize::MAX / 6` bytes (≈ `2^60.4`) or about `isize::MAX / 4` ids, far beyond the `2^57`-byte
address space of `x86_64-unknown-linux-gnu`. Rust's amortized growth (`RawVec::grow_amortized`,
`alloc/src/raw_vec/mod.rs` lines 540–550 of nightly-2026-11-25) may already panic with "capacity
overflow" earlier (an unmatched id above about `isize::MAX / 2` bytes), which is not modelled. As in
every model (`formal/trusted/Rmcp/FunsExternal.lean`, conventions "Memory" and "Size convention",
lines 95–112), `ok` means that the call returns, or aborts or panics for memory reasons; an input
that reaches the unmatched-text panic is at least about `2^63` bytes long, outside the size
convention, where the models make no claim; the balance-text panic is stated by the models for
inputs inside the size convention, but only for ids totalling at least about `isize::MAX / 6` bytes
(≈ `2^60.4`) or about `isize::MAX / 4` ids, far beyond the `2^57`-byte address space of
`x86_64-unknown-linux-gnu`.

### Premises (caller must ensure)

* **caller code** (O11–O14, O16–O19, O27, O41, O43, O44): the caller's `into()` returns the value
  the hypothesis names (as `resource.rs` U01–U08, `prompt.rs`, the initialization API; side
  effects not described). The `_fail` companions take the failing conversion instead, in Rust's
  order of evaluation (O12, O19: `id` before `name`, `model/content.rs` lines 218–219 of
  `ToolUseContent::new`;
  a diverging conversion is not stated). O14 takes the caller's `Into<SamplingMessageContentBlock>`
  (any instance; the SDK's own callers O16–O19 pass the identity).
* **(U)** (O22): the bytes of the `&str` are the UTF-8 encoding of a string `s`
  (`text.val = Defs.utf8Bytes s`); every Rust `&str` is. **(Ū)** no string has these bytes: the
  model of `From<&str> for String` fails with `undef` (Lean only).
* **(V)** (O34; `Defs.Sampling.ValidateFits self.messages.val`): when no message has a role or
  mixing error, **(B)** holds. **(B)** (O34a; `Defs.Sampling.BalanceFits`): (i) the pending-id
  vector never needs more than `usize::MAX` entries before the pass stops
  (`Defs.Sampling.PendingFits`, Lean only: `Vec::push` fails with `maximumSizeExceeded` past
  `usize::MAX` entries in the Aeneas library; a Rust vector of `String`s cannot get there), and (ii)
  the error text of the balance pass, if any, has at most `isize::MAX` UTF-8 bytes
  (`Defs.Sampling.MessageFits`, the bound of `ExtModel.growString` in the models of the two `prim`
  texts; it implies that an unmatched id has at most `usize::MAX` bytes, the bound of the `String`
  deref model). Every Rust value of the parameters meets (i), and (ii) fails only for an unmatched
  id of nearly `isize::MAX` bytes or balance ids totalling at least about `isize::MAX / 6` bytes (≈
  `2^60.4`) or about `isize::MAX / 4` ids, far beyond the `2^57`-byte address space of
  `x86_64-unknown-linux-gnu` (see "What the statements promise"). The `_fail` companions of O34 take
  each way to violate (V), exactly: (i) violated (`maximumSizeExceeded`), the unmatched id over
  `usize::MAX` bytes (`maximumSizeExceeded`), the unmatched text over `isize::MAX` bytes with the id
  within `usize::MAX` (`panic`), the balance text over `isize::MAX` bytes (`panic`); the four
  `_fail` companions of O34a do the same for (B). **(C)** (O34d): (i) from the given pending ids,
  and (ii) for an unmatched id; its three `_fail` companions take (i) violated, the id over
  `usize::MAX` bytes, the text over `isize::MAX` bytes. **(T)** (O34f): (ii) for an unmatched id;
  its two `_fail` companions take the id over `usize::MAX` bytes and the text over `isize::MAX`
  bytes. **(E)** (O34e): the pending ids and the message's ToolUse ids together fit in `usize::MAX`
  entries; **(Ē)** its negation.
* **(M)** (`validate_new_assistant_tool_use`): the balance text of `[i]` has at most `isize::MAX`
  bytes (`Defs.Sampling.MessageFits`).
* **successful calls** (compositions): the statement takes `f … = ok r` as hypotheses; it covers
  only successful calls and does not show that any call succeeds (the `_spec` statements of the
  builders say when one does).
* No other premise: the role comparisons (the derived `PartialEq` of `Role`), `String` equality,
  `<[String]>::contains`, `Vec::retain` with its closure, `Iterator::any`, `Vec::is_empty`, the
  `?` of `Result`, the `Into<String>` of the error literals (`From<&str> for String` of a UTF-8
  literal) and the iterators over slices and vectors never fail in their models.

### External models used

`formal/trusted/Rmcp/FunsExternal.lean`, section "`model.rs` sampling API (O01–O45, translation
patch 18)" (decision OD2): `alloc.vec.Vec.retain` (`ExtModel.retainDecisions`,
`ExtModel.keptElements`; O34f, O34d, O34a, O34), `model.prim.unmatched_tool_result_message`
(`"ToolResult with toolUseId '" ++ id ++ "' has no matching ToolUse"`, `fail undef` on non-UTF-8
bytes, `ExtModel.growString`; O34f, O34d, O34a, O34), `model.prim.unbalanced_tool_use_message`
(`"ToolUse with id(s) " ++ ExtModel.stringsDebug ids ++ " not balanced with ToolResult"`,
`ExtModel.growString`; O34a, O34), with `ExtModel.stringsDebug`, `ExtModel.strDebug`,
`ExtModel.strDebugChar` and the opaque `ExtModel.nonAsciiDebugEscaped`. Earlier sections:
`String`'s `PartialEq`, `Clone` and `Deref` (`String::as_bytes`: `maximumSizeExceeded` over
`usize::MAX` bytes), `From<&str> for String` (`ExtModel.strOfBytes?`; O22 and the error
literals), `ExtModel.growString`, `ExtModel.maxStringBytes`. From the Aeneas library: `Vec::new`,
`Vec::push` (`maximumSizeExceeded` past `usize::MAX` entries), `Vec::is_empty`, `Vec::deref`, the
`IntoIterator` of `Vec` and `vec::IntoIter::next`, `slice::iter`, `Iterator::collect` into a
`Vec`, the `IntoIterator` of `&[T]` and `slice::Iter::next`, `<[T]>::contains`, the default
`Iterator::any` (a reviewed model), `Result`'s `Try::branch`/`FromResidual::from_residual`,
`core.convert.IntoFrom`, `core.convert.FromSame`, `loop`. No statement opens
`ExtModel.nonAsciiDebugEscaped`: the balance text is stated through `ExtModel.stringsDebug`
unopened, exact for every id; for ASCII ids it is computable and the same text on Rust 1.96 and
the pinned nightly (the vector `validate_unbalanced_tool_uses`); every non-ASCII character,
`U+FF9E` and `U+FF9F` included (decision OD2a, 2026-12-03), goes through the opaque
`ExtModel.nonAsciiDebugEscaped`. The `toStr` literals of O23, O24 are discharged by the
kernel-checked default argument of `toStr`; no native-code assumption.

### Not covered

Allocation failure (also of the extra vectors of hunks E1 and V1, which the patched code allocates
and the upstream code does not); the capacity of the vector of O05 (1 upstream, 4 patched; not
observable through the returned iterator); the `impl Iterator` return type of O05 (stated as the
`vec::IntoIter` it is); the float values of O29, O37–O39 (`F32` abstract); the serde
(de)serialization of the types (wire forms, `camelCase`, `_meta`, `#[serde(flatten)]` of
`CreateMessageResult::message`, the wire name `model` of the field renamed `model_id` in Lean by
hunk R1, `#[serde(untagged)]` of `SamplingContent`, `json_float::option_f32`) and the derived
`Default`, `Clone`, `PartialEq`, `Debug`; the non-targets of decision OD4; the `#[deprecated]`
attributes; drop glue of replaced fields and of the ids removed by `retain`; caller `Into` side
effects; the SDK callers (`Peer<RoleServer>::create_message`, `service/server.rs` lines 895–923,
calls `CreateMessageRequestParams::validate` at lines 909–911; no SDK code calls
`CreateMessageResult::validate`), described only in OR12 (bug H53).

### Bugs and recorded behaviours (decision OS2)

Stated exactly; signed off 2026-12-03 (decision OS1). Classified on 2026-12-03 (decision OS2): OR1
is bug **H51**, OR4 is bug **H52** and OR12 is bug **H53**, all of low severity
(`formal/docs/FINDINGS.md`, "Bugs found"; OR12 concerns the SDK's callers of the two `validate`
functions, which are not targets); OR2, OR3 and OR5–OR11 are recorded behaviours, not bugs. (The
prefix `OR` avoids a clash with R1–R11, ZR1–ZR11, IR1–IR10.)

* **OR1** (bug H51, low severity; one ToolResult answers every pending copy of its id):
  `take_tool_result_ids` (upstream line 3368, `pending_tool_use_ids.retain(|id| id !=
  &tr.tool_use_id)`) removes every pending copy, so `[assistant use a, assistant use a, user result
  a]` validates, and so does one assistant message `[use a, use a]` followed by `result a`.
  Statements `validate_duplicate_tool_use_ids`, `validate_duplicate_tool_use_ids_multiple`,
  `take_tool_result_ids_spec`. Rust test `o18_validate_balance`.
* **OR2** (order-sensitive, one-shot matching): a ToolResult before its ToolUse is unmatched (line
  3362, checked against the ids pushed so far), and a second ToolResult for an id already answered
  is unmatched too (the first removed every copy, OR1): `[use a, result a, result a]` is an error
  although `[use a, use a, result a]` is not. Statements `validate_tool_result_before_tool_use`,
  `validate_repeated_tool_result`. Rust test `o18_validate_balance`.
* **OR3** (error precedence): within a message, every item's role check runs before the mixing
  check (lines 3314–3325 before 3327–3341), so a later item's role error wins over the message's
  mixing error (`[result a, text, use b]` in a user message gives the ToolUse role error);
  messages are checked in order (an earlier message's mixing error wins over a later message's
  role error); and the role and mixing pass over all messages runs before the balance pass (line
  3345), so a role error anywhere wins over an unmatched or unbalanced id anywhere. Statements
  `validate_role_error_before_mixed_content`, `validate_role_error_before_balance`,
  `validate_spec`. Rust test `o18_validate_roles_and_mixing`.
* **OR4** (bug H52, low severity; two quoting conventions in the error texts): the balance error
  lists the remaining ids in `Debug` form (`{:?}` of the `Vec<String>`, lines 3374–3377): each id
  quoted and escaped, in push order with duplicates repeated (`["a", "b\"c", "a"]`); exact for ASCII
  ids (the same text on Rust 1.96 and the pinned nightly), and for every non-ASCII character,
  `U+FF9E` and `U+FF9F` included (decision OD2a), through the opaque
  `ExtModel.nonAsciiDebugEscaped`. The unmatched error inserts the id verbatim between single quotes
  (`{}`, lines 3363–3366), unescaped: an id containing `'`, a newline or a NUL gives a text in which
  the id cannot be delimited (`'it's'`). Statements `validate_unbalanced_tool_uses`,
  `validate_unmatched_id_verbatim`. Rust tests `o18_validate_balance`, `o18_external_models_debug`,
  `o18_review_unpinned`.
* **OR5** (what `validate` does not check): an empty `messages` list validates; a message with
  empty content (`Multiple(vec![])`, e.g. `SamplingContent::default()`) validates; ids are not
  checked (the empty id is an id like any other); ToolUse names are not checked against `tools`;
  `tool_choice` is not read (e.g. `ToolChoice::none()` with ToolUse messages validates); the
  other fields (`max_tokens` 0, `temperature`, `system_prompt`, …) are not read. Statements
  `validate_empty_messages`, `validate_empty_content`, `validate_spec` (`validateResult` reads
  only `messages`). Rust test `o18_validate_roles_and_mixing`.
* **OR6** (no adjacency): a ToolResult may answer a ToolUse of any earlier assistant message, with
  any messages between (text messages do not touch the pending ids, and an assistant message
  without ToolUse neither); one user message may answer ToolUses of several assistant messages;
  ToolUses need not be answered before the next assistant message. Statement `validate_spec`
  (`collectPending`). Rust test `o18_validate_balance`.
* **OR7** (setters do not validate): `with_temperature`, `with_cost_priority`,
  `with_speed_priority`, `with_intelligence_priority` store any `f32` (NaN, negative, above 1),
  although the field docs (lines 3207, 3400, 3407, 3414) say "0.0 to 1.0"; `with_stop_sequences`
  and `with_tools` store an empty vector as `Some([])`; `with_stop_reason` stores any text, not
  only the `STOP_REASON_*` constants (lines 4509–4512); every setter replaces the previous value.
  Statements O26–O33, O36–O39, O43. Rust test `o18_request_params_builders` (NaN, -0.0, infinity
  stored bit for bit).
* **OR8** (`CreateMessageResult` checks only the role): `new` (O42) accepts a message of any role;
  `validate` (O45, lines 4527–4532) checks only that the role is `Assistant`: a result whose
  content holds a ToolResult, mixes content, or holds a ToolUse without the stop reason
  `"toolUse"` passes. Statements `CreateMessageResult.new_spec`,
  `CreateMessageResult.validate_spec`, `validate_new_user_text`. Rust test
  `o18_create_message_result`. See also OR12, bug H53 (the SDK never calls this `validate`).
* **OR9** (`TryFrom<ContentBlock>` drops no data but rejects two kinds): `Text`, `Image`, `Audio`
  are moved unchanged (with their `meta` and `annotations`); `Resource` and `ResourceLink` give a
  `&'static str` error; no `ContentBlock` converts to `ToolUse` or `ToolResult`. Statements O23,
  O24. Rust test `o18_try_from_content_block`.
* **OR10** (`ToolChoice::none()` is not "no choice"): it is `{mode: Some(ToolChoiceMode::None)}`
  ("Model must not use tools", line 2876), distinct from the derived `ToolChoice::default()`
  `{mode: None}` (line 2881), whose serialized `mode` is absent. Statement `none_spec`. Rust test
  `o18_tool_choice`.
* **OR11** (`SamplingContent::default()` is empty): `Multiple(vec![])` (lines 2950–2954), for
  which `iter` yields nothing, `is_empty()` is `true` (M10) and `first()` is `None` (M12); a
  message with it validates (OR5). Statements O04, O05, `validate_empty_content`. Rust test
  `o18_sampling_content`.
* **OR12** (bug H53, low severity; where the SDK validates; not a target):
  `Peer<RoleServer>::create_message` (`service/server.rs` lines 895–923) checks the tools capability
  (lines 899–907) and then `params.validate()` (lines 909–911, the error mapped to `invalid_params`)
  before sending, but returns the client's `CreateMessageResult` without calling
  `CreateMessageResult::validate` (line 920); on the client side, `ClientHandler` dispatch
  (`handler/client.rs` lines 22–26) passes the received parameters to `create_message` without
  calling `validate`. A search of `crates/rmcp/src` at `7caec76` finds no call of
  `CreateMessageResult::validate` outside the tests. No Lean statement covers it.

### Rust tests

Patch-02 module `sampling_boundary_tests` (OD tests, expected values from the upstream source and
the rust-src of the pinned nightly): `o18_tool_choice` (O01–O03), `o18_sampling_content` (O04,
O05, O09, O10), `o18_content_block_builders` (O06–O08, O11–O13, O20–O22),
`o18_sampling_message_builders` (O14–O19), `o18_try_from_content_block` (O23, O24),
`o18_request_params_builders` (O25–O33, O35–O41), `o18_validate_roles_and_mixing` (O34, hunk
V1), `o18_validate_balance` (O34, hunk V2), `o18_external_models_debug`,
`o18_external_models_retain` (the models), `o18_create_message_result` (O42–O45),
`o18_review_unpinned` (O34). Upstream `crates/rmcp/tests/test_sampling.rs` (36 tests; not run by
the `--lib` command).

### Source lines

Line numbers in the docstrings are upstream `7caec76` unless marked "patched". The patched copy is
`.llbc/work/crates/rmcp/src/model.rs` with patches 01–18 (`patch -p1 -F 0`); its lines are those
of the generated `Source:` comments of `Rmcp/Funs.lean`. A patched line is upstream + 41 for lines
2894–2965 (O01–O04), + 44 for O05 (hunk E1 adds 3 lines before the function and 4 in it), + 48
for lines 2974–3311 (O06–O33), + 85 for lines 3383–3489 (O35–O41), + 118 for lines 4499–4500, +
120 for lines 4501–4524 (O42–O44; hunk R1 adds 3 lines in the struct, R2 2 before `new`), + 123
for O45 (R3).

| ID | Function | Upstream lines | Patched lines |
|---|---|---|---|
| O01 | `ToolChoice::auto` | 2895–2899 | 2936–2940 |
| O02 | `ToolChoice::required` | 2901–2905 | 2942–2946 |
| O03 | `ToolChoice::none` | 2907–2911 | 2948–2952 |
| O04 | `Default for SamplingContent<T>` | 2951–2953 | 2992–2994 |
| O05 | `SamplingContent::iter` | 2966–2972 | 3010–3020 (hunk E1) |
| O06 | `SamplingMessageContentBlock::as_text` | 2977–2982 | 3025–3030 |
| O07 | `…::as_tool_use` | 2985–2990 | 3033–3038 |
| O08 | `…::as_tool_result` | 2993–2998 | 3041–3046 |
| O09 | `From<T> for SamplingContent<T>` | 3002–3004 | 3050–3052 |
| O10 | `From<Vec<T>> for SamplingContent<T>` | 3008–3010 | 3056–3058 |
| O11 | `SamplingMessageContentBlock::text` | 3055–3057 | 3103–3105 |
| O12 | `…::tool_use` | 3059–3061 | 3107–3109 |
| O13 | `…::tool_result` | 3063–3065 | 3111–3113 |
| O14 | `SamplingMessage::new` | 3069–3075 | 3117–3123 |
| O15 | `SamplingMessage::new_multiple` | 3077–3083 | 3125–3131 |
| O16 | `SamplingMessage::user_text` | 3085–3087 | 3133–3135 |
| O17 | `SamplingMessage::assistant_text` | 3089–3091 | 3137–3139 |
| O18 | `SamplingMessage::user_tool_result` | 3093–3098 | 3141–3146 |
| O19 | `SamplingMessage::assistant_tool_use` | 3100–3109 | 3148–3157 |
| O20 | `From<TextContent> for SamplingMessageContentBlock` | 3113–3115 | 3161–3163 |
| O21 | `From<String> for SamplingMessageContentBlock` | 3120–3122 | 3168–3170 |
| O22 | `From<&str> for SamplingMessageContentBlock` | 3126–3128 | 3174–3176 |
| O23 | `TryFrom<ContentBlock> for SamplingMessageContentBlock` | 3134–3146 | 3182–3194 |
| O24 | `TryFrom<ContentBlock> for SamplingContent<Block>` | 3152–3154 | 3200–3202 |
| O25 | `CreateMessageRequestParams::new` | 3241–3255 | 3289–3303 |
| O26 | `…::with_model_preferences` | 3258–3261 | 3306–3309 |
| O27 | `…::with_system_prompt` | 3264–3267 | 3312–3315 |
| O28 | `…::with_include_context` | 3270–3273 | 3318–3321 |
| O29 | `…::with_temperature` | 3276–3279 | 3324–3327 |
| O30 | `…::with_stop_sequences` | 3282–3285 | 3330–3333 |
| O31 | `…::with_metadata` | 3288–3291 | 3336–3339 |
| O32 | `…::with_tools` | 3294–3297 | 3342–3345 |
| O33 | `…::with_tool_choice` | 3300–3303 | 3348–3351 |
| O34 | `…::validate` | 3312–3348 | 3360–3367 (hunk V1) |
| O34c | `validate_message` | 3314–3341 (loop body) | 3376–3407 (hunk V1) |
| O34a | `validate_tool_use_result_balance` | 3350–3380 | 3413–3420 (hunk V2) |
| O34b | `validate_messages` | 3313 (the loop) | 3422–3427 (hunk V1) |
| O34d | `collect_pending` | 3352–3372 (the loop) | 3429–3441 (hunk V2) |
| O34e | `push_tool_use_ids` | 3354–3358 | 3443–3449 (hunk V2) |
| O34f | `take_tool_result_ids` | 3360–3370 | 3452–3465 (hunk V2) |
| prim | `unmatched_tool_result_message` (model) | 3363–3366 (`format!`) | 3765–3770 (hunk V2) |
| prim | `unbalanced_tool_use_message` (model) | 3374–3377 (`format!`) | 3772–3777 (hunk V2) |
| O35 | `ModelPreferences::new` | 3425–3432 | 3510–3517 |
| O36 | `ModelPreferences::with_hints` | 3435–3438 | 3520–3523 |
| O37 | `…::with_cost_priority` | 3441–3444 | 3526–3529 |
| O38 | `…::with_speed_priority` | 3447–3450 | 3532–3535 |
| O39 | `…::with_intelligence_priority` | 3453–3456 | 3538–3541 |
| O40 | `Default for ModelPreferences` | 3460–3462 | 3545–3547 |
| O41 | `ModelHint::new` | 3484–3488 | 3569–3573 |
| O42 | `CreateMessageResult::new` | 4501–4507 | 4621–4627 (hunk R2) |
| O43 | `CreateMessageResult::with_stop_reason` | 4515–4518 | 4635–4638 |
| O44 | `CreateMessageResult::with_model` | 4521–4524 | 4641–4644 (hunk R2) |
| O45 | `CreateMessageResult::validate` | 4527–4532 | 4650–4655 (hunk R3) |

Definitions used (`formal/specs/Defs/Sampling.lean`, namespace `Defs.Sampling`; drafted with the
statements and signed off with them, decision OS1): `contentItems`, `isToolUse`, `isToolResult`,
`toolUseRoleMessage`, `toolResultRoleMessage`, `mixedContentMessage`, `roleError`,
`messageError`, `messagesError`, `toolUseIds`, `takeToolResults`, `collectPending`,
`unmatchedMessage`, `unbalancedMessage`, `balanceResult`, `validateResult`, `MessageFits`,
`PendingFits`, `BalanceFits`, `ValidateFits`. Used besides: `Defs.utf8Bytes` (`Defs.Bytes`),
`Defs.Skill.UsizeFits`.

## Tool-call API (D01–D11)

The 11 targets of the tool-call API of `model.rs` (upstream lines 4227–4461): `CallToolResult`
(D01 `Default`, D02 `success`, D03 `error`, D04 `structured`, D05 `structured_error`, D06
`with_meta`, D07 `into_typed<T>`) and `CallToolRequestParams` (D08 `new`, D09 `with_arguments`,
D10 `with_input_responses`, D11 `with_request_state`). Not targets (decisions DD3, DD4): the custom
`Deserialize` of `CallToolResult` (lines 4177–4225, its comment from line 4168) with its helper
`deserialize_present_value` (lines 4124–4129), the `RequestParamsMeta` impl of
`CallToolRequestParams` (lines 4463–4470), its derived `Default`, and the derived, serde and
schemars impls (see "Not covered", which records the wire rules of the custom `Deserialize`).
Signed off by the spec owner on 2026-12-04 (decision DS1) and proved in
`formal/proofs/Proofs/Model/ToolCall.lean`; the theorem docstrings below are the signed-off text,
with the bug numbers of decision DS2 added. All 26 statements are top-level and restated below (in
source order, see "Statements here", the corollary, the vectors and the compositions last), each as
`Theorems.model.<Type>.<name>`, where `<name>` is the spec theorem's name without `_spec`
(`Insts.CoreDefaultDefault.default_spec` becomes `Insts.CoreDefaultDefault.default`). Linkage
(decision DD1): `patch-19` for D04 and D05 (hunk H1: `value.to_string()` becomes
`prim::value_to_string(&value)`) and D07 (hunk T1: the `match` on the pair becomes two early
returns and a final call, in the same order, `Value::Null` becomes `prim::null_value()`);
`ORIGINAL` for the other eight targets; line numbers are upstream `7caec76` unless marked
"patched" (see "Source lines"). Definitions used: `Defs.ToolCall.JsonTextFits`
(`formal/specs/Defs/ToolCall.lean`, signed off with the statements, decision DS1),
`Defs.utf8Bytes`, `Defs.Skill.UsizeFits`.


| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| D01 | `Default for CallToolResult` | `CallToolResult.Insts.CoreDefaultDefault.default_spec` | `{Some(COMPLETE), [], None, None, None}` (DR6) | none | Specs |
| D02 | `CallToolResult::success` | `CallToolResult.success_spec` | `{Some(COMPLETE), content, None, Some(false), None}` (DR6) | none | Specs |
| D03 | `CallToolResult::error` | `CallToolResult.error_spec` | `{Some(COMPLETE), content, None, Some(true), None}` (DR6) | none | Specs |
| D04 | `CallToolResult::structured` (patch 19) | `CallToolResult.structured_spec`, `_fail` | `{Some(COMPLETE), [Text(jsonText v)], Some(v), Some(false), None}` (DR7) | (J); `_fail`: (J̄) | Specs |
| D05 | `CallToolResult::structured_error` (patch 19) | `CallToolResult.structured_error_spec`, `_fail` | as D04 with `is_error: Some(true)` (DR7) | (J); `_fail`: (J̄) | Specs |
| D06 | `CallToolResult::with_meta` | `CallToolResult.with_meta_spec` | `meta := meta` (`None` clears, DR8) | none | Specs |
| D07 | `CallToolResult::into_typed<T>` (patch 19) | `CallToolResult.into_typed_spec`, `_fail` | `from_value(v)` if `structured_content` is `Some(v)`; else `from_str` of the first block's text if it is text; else `from_value(Null)` (DR1–DR5; bugs H54–H57) | (S); `_fail`: (S̄) | Specs |
| D08 | `CallToolRequestParams::new` | `CallToolRequestParams.new_spec`, `_fail` | `{None, name.into(), None, None, None}` (DR8) | caller code | Specs |
| D09 | `…::with_arguments` | `CallToolRequestParams.with_arguments_spec` | `arguments := Some(a)` (DR8) | none | Specs |
| D10 | `…::with_input_responses` | `CallToolRequestParams.with_input_responses_spec` | `input_responses := Some(r)` (DR8) | none | Specs |
| D11 | `…::with_request_state` | `CallToolRequestParams.with_request_state_spec`, `_fail` | `request_state := Some(s.into())` (DR8) | caller code | Specs |
| D07 | structured content present | `CallToolResult.into_typed_of_structured_content_eq_some` | `from_value(v)`, whatever the content (DR2) | none | Specs |
| D04 | vector (DR7) | `CallToolResult.structured_nested_object` | `{"\n":"v","a":[1,{"c":null}],"b":1}` | none | Specs |
| D05 | vector (DR7) | `CallToolResult.structured_error_control_chars` | `"\n\t\r\b\f\u0000\u001f\u000b"` | none | Specs |
| D07 ∘ D04 | `structured(v).into_typed()` | `CallToolResult.into_typed_structured` | `from_value(v)` (DR2) | (J) | Specs |
| D07 ∘ D05 | `structured_error(v).into_typed()` | `CallToolResult.into_typed_structured_error` | `from_value(v)`, the error flag ignored (DR3, bug H55) | (J) | Specs |
| D07 ∘ D02 | `success(c).into_typed()` | `CallToolResult.into_typed_success` | `from_str` of the first block's text if it is text, else `from_value(Null)` (DR1, bug H54; DR4, bug H56) | (S) for `c` | Specs |
| D07 ∘ D03 | `error(c).into_typed()` | `CallToolResult.into_typed_error` | as for `success(c)`, the error flag ignored (DR3, bug H55) | (S) for `c` | Specs |
| D07 ∘ D01 | `CallToolResult::default().into_typed()` | `CallToolResult.into_typed_default` | `from_value(Null)` (DR4, bug H56) | none | Specs |
| D07 ∘ D02 | vector (DR1, bug H54) | `CallToolResult.into_typed_success_image_first` | `[image, text]`: `from_value(Null)`, the text never read | none | Specs |
| D07 ∘ D02 | vector (DR1, bug H54) | `CallToolResult.into_typed_success_two_texts` | `[text t₁, text t₂]`: `from_str` of `t₁` only | (S) for `t₁` | Specs |

So 11 targets (11 function statements), 5 failure companions for 5 functions (D04, D05, D07, D08,
D11; D08 and D11 one each, the conversion; D04, D05, D07 one each, a Lean-only or size
condition), one corollary of D07, 2 concrete vectors of D04/D05, and 7 compositions (2 of them
vectors): 26 statements, all for `Specs` (this file).

### Placement (top-level rule, computed from the bodies in `Rmcp/Funs.lean`)

No target is called by another target or by any other translated function: `Rmcp/Funs.lean` with
sha256 `06c978d7…` defines D01–D11 at lines 12466, 12480, 12496, 12512, 12534, 12556, 12565, 12704,
12722, 12732, 12743, and no body calls any of them (the only other functions that mention
`CallToolResult`, `mrtr::CallToolResponse::from` at line 4235, `From<CallToolResponse> for
ServerResult` at line 4251, `ServerResult::from` at line 13384 and the MH targets
`ServerResult::strip_result_type_for_legacy_peer` (line 13454) and
`ServerResult::fill_missing_cache_hints` (line 13605), take or match a value and call none of
D01–D07). All eleven are top-level, `Specs/Model.lean`, and so are the corollary, the vectors and
the compositions (they mention only D01–D05, D07).

Effect on earlier statements (decision DD6, 2026-12-04, as decision OD8 of the sampling API): D07
calls B23 `ContentBlock::as_text` (line 12579), which so far was top-level
(`formal/specs/Specs/Model/Content.lean`). B23 became intermediate: its restatement
`Theorems.content.ContentBlock.as_text` and the composition `ContentBlock.as_text_image` (B18+B23),
which mentions it, moved unchanged to `formal/proofs/Proofs/Internal/Model/Content.lean` (top-level
and internal statements of `content.rs`: 30 and 19, previously 32 and 17). D04 and D05 call B17
`ContentBlock::text` (lines 12516, 12538), which is already intermediate (B29, P11).

### What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). Every postcondition determines the result: a
whole-structure equality (D01–D03, D06, D08–D11), the five fields of a `CallToolResult` (D04, D05
and their vectors: a Lean `Vec` is determined by its list, so `result.content.val` fixes the
content), or an equality with one decoder outcome (D07 and its compositions). D07 returns a Rust
`Result<T, serde_json::Error>`; its `Ok` and `Err` cases are those of the decoder that it applies,
an opaque outcome (`ExtModel.serdeJsonFromValue`, `ExtModel.serdeJsonFromStr`): the statements say
exactly which decoder is applied to which input, in the Rust order of the three cases, and never
open a decoder or relate two decoder outcomes (review rule of the models, decision DD2; as
`decodeImplementationOwned`, decision ID3). The failures of the Lean model are the caller's
conversions (D08, D11: `_fail` companions), the compact JSON text of D04/D05 over `isize::MAX`
bytes (`ExtModel.growString`, `fail panic`) and the text of D07's first block over `usize::MAX`
bytes (`String`'s `Deref` model, `fail maximumSizeExceeded`, Lean only); for each the premise and
its `_fail` companion cover every input.

### Premises (caller must ensure)

* **caller code** (D08, D11): the caller's `into()` returns the value the hypothesis names (as
  `tool.rs` L10, the sampling API O27, O41); side effects not described. The `_fail` companions
  take the failing conversion instead (one conversion per function, so no order question). D08
  takes the caller's `Into<Cow<'static, str>>` (any instance: `&'static str` gives
  `Cow::Borrowed`, `String` gives `Cow::Owned`; the statement keeps whatever `Cow` it returns).
* **(J)** (D04, D05, `into_typed_structured`, `into_typed_structured_error`;
  `Defs.ToolCall.JsonTextFits value`): the compact JSON text of the value has at most `isize::MAX`
  UTF-8 bytes (`ExtModel.maxStringBytes`, the bound of `ExtModel.growString` in the model of
  `prim::value_to_string`). **(J̄)** its negation: `fail panic` (the capacity-overflow panic of the
  text's `String`). A float contributes its opaque text `ExtModel.f64JsonText` of at most
  `ExtModel.f64JsonTextMaxBytes` = 24 bytes (decision DD2a), so (J) follows from the size of the
  value with each float counted at 24 bytes, and its negation from the size of the value without its
  floats; (J) is computable for values without floats, and only values within 24 bytes per float of
  the bound are undetermined. Rust-side context: a value whose text exceeds `isize::MAX` bytes holds
  at least about `isize::MAX / 6` bytes of strings and keys (an escape writes at most 6 bytes per
  input byte) or about `isize::MAX / 30` values (a number, `null` or a boolean writes at most about
  24 bytes, plus quotes, `:` and `,`), each of 32 bytes in memory: far beyond the `2^57`-byte
  address space of `x86_64-unknown-linux-gnu`; Rust's amortized growth may already panic earlier,
  which is not modelled (as the sampling texts, "What the statements promise" of that section).
* **(S)** (D07; `into_typed_success`, `into_typed_error` for their content,
  `into_typed_success_two_texts` for `t₁`): when `structured_content` is `None` and the first
  content block is `Text(t)`, `t.text` has at most `usize::MAX` UTF-8 bytes
  (`Defs.Skill.UsizeFits`; the bound of the `String` `Deref` model, `String::as_bytes`, which no
  Rust `String` exceeds). **(S̄)** `structured_content` is `None`, the first block is `Text(t)` and
  `t.text` has more than `usize::MAX` bytes: `fail maximumSizeExceeded` (Lean only). No premise
  when `structured_content` is `Some` or the first block is not text.
* No other premise: `Vec::new`, `vec![x]` (`Array.to_slice`, `Slice::into_vec`),
  `ContentBlock::text` with the identity `Into<String>` (B17), `<[T]>::first`, `Vec`'s `Deref`,
  `ContentBlock::as_text` (B23), `prim::null_value` and the two decoder models never fail in their
  models.

### External models used

`formal/trusted/Rmcp/FunsExternal.lean`, section "`model.rs` tool-call API (D01–D11, translation
patch 19)" (decision DD2): `model.prim.value_to_string` (`ExtModel.growString (ExtModel.jsonText
value)`: the compact JSON text, `serde_json 1.0.154`, with `ExtModel.jsonEscapeChar`,
`ExtModel.jsonStringText`, `ExtModel.jsonNumberText`, `ExtModel.jsonItems`,
`ExtModel.jsonMembers`, and the opaque `ExtModel.f64JsonText` for the text of a float, a text of at
most `ExtModel.f64JsonTextMaxBytes` = 24 bytes, decision DD2a; D04, D05),
`model.prim.null_value` (`ok Value.Null`; D07), `serde_json::from_value` (`ok
(ExtModel.serdeJsonFromValue inst v)`; D07) and `serde_json::from_str` (`ok
(ExtModel.serdeJsonFromStr inst s.val)`; D07). Earlier sections: `String`'s `Deref` to `str`
(`String::as_bytes`, `maximumSizeExceeded` over `usize::MAX` bytes; D07), `<[T]>::first` (D07),
`ExtModel.growString`, `ExtModel.maxStringBytes`. From the Aeneas library: `Vec::new`,
`Vec::deref`, `Array.to_slice`, `alloc.slice.Slice.into_vec`, `core.convert.IntoFrom`,
`core.convert.FromSame`. Translated targets of earlier cycles reached: B17
`ContentBlock::text` (through B01 `TextContent::new`; D04, D05) and B23 `ContentBlock::as_text`
(D07). No statement opens `ExtModel.serdeJsonFromValue`, `ExtModel.serdeJsonFromStr` or
`ExtModel.f64JsonText`; the vectors use no float, so their texts are computable.

### Not covered

Allocation failure; a stack overflow of the serializer or of drop glue on a deeply nested `Value`
(stated exceptions of the models, decision DD2); drop glue of replaced fields (D06, D09, D10, D11)
and of the unused `content` in D07 (dropped at function exit, after the decoding call, both before
and after hunk T1; the patch-19 header records the drop order as unchanged); what the decoders
return (opaque: the caller's `Deserialize` impl and `serde_json`'s parser, e.g. that `from_str`
accepts surrounding whitespace and rejects trailing characters, checked by the Rust test
`d19_into_typed` only); the text of a float (`ExtModel.f64JsonText`, `F64` abstract, decision XD3);
caller `Into` side effects (D08, D11); the serde (de)serialization of both types and the derived
`Default` (of `CallToolRequestParams`), `Clone`, `PartialEq`, `Debug`, `JsonSchema`; the
`RequestParamsMeta` impl of `CallToolRequestParams` (lines 4463–4470: `meta()` is
`self.meta.as_ref()`, `meta_mut()` is `&mut self.meta`); the `#[non_exhaustive]` attributes.

Wire rules of the custom `Deserialize for CallToolResult` (lines 4177–4225, comment from line
4168; not a target,
decision DD3), recorded as read from the source: it deserializes a private `Helper` with the
camelCase fields `resultType` (`#[serde(default)]`), `content`, `structuredContent`
(`#[serde(default, deserialize_with = "deserialize_present_value")]`), `isError` and `_meta`, all
`Option`; unknown fields are ignored (no `deny_unknown_fields`). Then, in this order: (1) a present
`resultType` whose string is not exactly `"complete"` (`ResultType::is_complete`, line 1048) is
rejected with the custom error `CallToolResult requires resultType to be "complete" when present`
(lines 4196–4205); (2) if `content`, `structuredContent` and `isError` are all `None` the object
is rejected with `expected at least one known CallToolResult field (content, structuredContent, or
isError)` (lines 4207–4215): `_meta` and `resultType` do not count, and `"content": null` and
`"isError": null` deserialize to `None` and so count as absent (as do `"resultType": null`, which
therefore passes check (1), and `"_meta": null`), while `"structuredContent": null`
is kept as `Some(Value::Null)` (`deserialize_present_value`, lines 4124–4129) and counts as
present; (3) otherwise the result has `content` defaulted to `[]` when absent or `null` and the
other fields as read (lines 4217–4223). The derived `Serialize` (line 4135, `rename_all =
"camelCase"`) writes `content` always and the four `Option` fields only when `Some`
(`skip_serializing_if`, lines 4150–4164). `CallToolRequestParams` derives `Serialize` and
`Deserialize` (line 4409), `_meta` defaulted, `name` required, the three other `Option` fields
skipped when `None`.

### Bugs and recorded behaviours (decision DS2)

Stated exactly; signed off 2026-12-04 (decision DS1). Classified on 2026-12-04 (decision DS2): DR1
is bug **H54**, DR3 is bug **H55**, DR4 is bug **H56** and DR5 is bug **H57**, all of low severity
(`formal/docs/FINDINGS.md`, "Bugs found"; DR5 concerns the Rust doc comment of `into_typed`); DR2
and DR6–DR9 are recorded behaviours, not bugs. (The prefix `DR` avoids a clash with R…, OR…, IR…,
ZR….)

* **DR1** (bug H54, low severity; `into_typed` reads only the first content block): with no
  structured content, `into_typed` looks at `self.content.first()` only (upstream line 4375; patched
  line 4508): a text block after a non-text first block is never read (the result is
  `from_value(Null)`), and of several text blocks only the first is decoded. Statements
  `into_typed_spec`, `into_typed_success_image_first`, `into_typed_success_two_texts`. Rust test
  `d19_into_typed`.
* **DR2** (a present structured content never falls back to the text): when
  `structured_content` is `Some(v)`, the result is `from_value(v)` whatever the content (line
  4376), also for `v = Null` and for a `v` of the wrong shape, where `from_value` returns `Err`
  although the text block might decode. Statements `into_typed_spec`,
  `into_typed_of_structured_content_eq_some`, `into_typed_structured`. Rust test
  `d19_into_typed` (`Null` with `T = u8` gives the `from_value` error although the text is `5`).
* **DR3** (bug H55, low severity; `into_typed` ignores `is_error`): an error result decodes exactly
  like a success result: `structured_error(v).into_typed()` is `from_value(v)` and
  `error(c).into_typed()` decodes the first text block; the error flag is not reported. Statements
  `into_typed_structured_error`, `into_typed_error`, `into_typed_spec` (does not read `is_error`).
* **DR4** (bug H56, low severity; nothing to decode is `null`): with no structured content and no
  text first block (`Default`, `success(vec![])`, an image first), `into_typed` returns
  `from_value(Value::Null)` (line 4390), not a dedicated error: for a `T` that accepts `null`
  (`Option<_>`, `()`) the result is `Ok` (`Ok(None)`, `Ok(())`), so an empty or image-only result
  silently decodes. Statements `into_typed_default`, `into_typed_success`,
  `into_typed_success_image_first`. Rust test `d19_into_typed`.
* **DR5** (bug H57, low severity; `into_typed` documentation): the doc comment says "Convert the
  `structured_content` part of response into a certain type" (line 4365), but without structured
  content the function decodes the first text block (DR1) or `null` (DR4). Statement
  `into_typed_spec`.
* **DR6** (the `is_error` and `result_type` of the constructors): `Default` gives `is_error:
  None`, `success` and `structured` `Some(false)`, `error` and `structured_error` `Some(true)`, so
  `CallToolResult::default()` differs from `success(vec![])`; every constructor sets
  `result_type: Some(ResultType::COMPLETE)` (the borrowed `"complete"`) and `meta: None`; the
  content of `success`/`error` is stored unchanged (empty allowed). Statements D01–D05. Rust test
  `d19_call_tool_result_constructors`.
* **DR7** (`structured`/`structured_error` duplicate the value): `content` is exactly one text block
  holding the compact JSON text of the value (no whitespace; object keys in the order of the model's
  `entries`, which for every Rust value is ascending, the byte order of the `BTreeMap` of
  `serde_json::Map` without `preserve_order`, not the order of a `json!` literal; `"`, `\` and the
  controls below `U+0020` escaped, `/`, `U+007F` and non-ASCII characters written as they are), and
  `structured_content` holds the value itself; the text of a float is the opaque
  `ExtModel.f64JsonText`, of at most 24 bytes (`ExtModel.f64JsonTextMaxBytes`, decision DD2a; the
  text itself stays opaque). Two assumptions on `serde_json` are named: without the feature
  `preserve_order` (key order) and without `arbitrary_precision` (the `Number` model); the
  translated configuration enables neither, but rmcp's dev-dependencies enable
  `arbitrary_precision`, under which a number keeps its parsed text (e.g. a parsed `-0` prints
  `-0`). Statements `structured_spec`, `structured_error_spec`, `structured_nested_object`,
  `structured_error_control_chars`. Rust tests `d19_structured`, `d19_external_models_json_text`.
* **DR8** (setters store without checks and replace): `with_meta(None)` clears the meta and
  `with_meta(Some(m))` replaces it (D06); `CallToolRequestParams::new` accepts any name (empty
  included, not checked against any tool list) and sets every other field to `None`;
  `with_arguments` stores any map (`Some({})` for an empty one); `with_input_responses` and
  `with_request_state` store any value independently of each other (the MRTR retry pairing of
  the field docs, lines 4422–4423 and 4426–4427, is not enforced); each setter replaces a
  previous value and touches no other field. Statements D06, D08–D11. Rust tests
  `d19_call_tool_result_constructors`, `d19_call_tool_request_params`.
* **DR9** (wire, not stated; custom `Deserialize`, decision DD3): `"structuredContent": null`
  counts as a present field while `"content": null` and `"isError": null` count as absent (and
  `"resultType": null` and `"_meta": null` read as `None`, absent), so
  `{"structuredContent": null}` deserializes and `{"content": null}` is rejected; an object with
  only `_meta` and/or `resultType` is rejected; unknown fields are ignored (see "Not covered").
  No Lean statement covers it.

### Rust tests

Patch-02 module `toolcall_boundary_tests` (DD tests, expected values from the upstream source
and `serde_json 1.0.154`): `d19_call_tool_result_constructors` (D01–D03, D06), `d19_structured`
(D04, D05, hunk H1), `d19_external_models_json_text` (the model `ExtModel.jsonText`),
`d19_into_typed` (D07, hunk T1), `d19_call_tool_request_params` (D08–D11),
`d19_float_text_bound` (the 24-byte bound of `ExtModel.f64JsonText`, decision DD2a): six DD tests.
Upstream `crates/rmcp/tests/test_structured_output.rs` and `test_result_type_wire.rs` (not run by
the `--lib` command).

### Source lines

Line numbers in the docstrings are upstream `7caec76` unless marked "patched". The patched copy is
`.llbc/work/crates/rmcp/src/model.rs` with patches 01–19 (`patch -p1 -F 0`); its lines are those
of the generated `Source:` comments of `Rmcp/Funs.lean`. A patched line is upstream + 123 up to
line 4324, + 125 for lines 4325–4351 (hunk H1 adds two comment lines in D04), + 127 for lines
4352–4374 (two more in D05), + 123 from line 4391 on (hunk T1 removes 4 lines net); the body of
D07 in between (lines 4375–4390) is rewritten by hunk T1 (patched lines 4502–4513).

| ID | Function | Upstream lines | Patched lines |
|---|---|---|---|
| D01 | `Default for CallToolResult` | 4228–4236 | 4351–4359 |
| D02 | `CallToolResult::success` | 4241–4249 | 4364–4372 |
| D03 | `CallToolResult::error` | 4299–4307 | 4422–4430 |
| D04 | `CallToolResult::structured` | 4322–4330 | 4445–4455 (hunk H1) |
| D05 | `CallToolResult::structured_error` | 4349–4357 | 4474–4484 (hunk H1) |
| D06 | `CallToolResult::with_meta` | 4360–4363 | 4487–4490 |
| D07 | `CallToolResult::into_typed` | 4371–4391 | 4498–4514 (hunk T1) |
| D08 | `CallToolRequestParams::new` | 4434–4442 | 4557–4565 |
| D09 | `…::with_arguments` | 4445–4448 | 4568–4571 |
| D10 | `…::with_input_responses` | 4451–4454 | 4574–4577 |
| D11 | `…::with_request_state` | 4457–4460 | 4580–4583 |
| prim | `value_to_string` (model) | 4325, 4352 (`value.to_string()`) | 3779–3781 (patch 19) |
| prim | `null_value` (model) | 4390 (`serde_json::Value::Null`) | 3783–3785 (patch 19) |

Definitions used (`formal/specs/Defs/ToolCall.lean`, namespace `Defs.ToolCall`; drafted with the
statements and signed off with them, decision DS1): `JsonTextFits`. Used besides: `Defs.utf8Bytes`
(`Defs.Bytes`), `Defs.Skill.UsizeFits`, and the trusted `ExtModel.jsonText`,
`ExtModel.maxStringBytes`, `ExtModel.serdeJsonFromValue`, `ExtModel.serdeJsonFromStr`.

## Request/notification parameter builders (RP01–RP43)

The 43 targets of the request and notification parameter builders of `model.rs` (upstream lines
1769–2830; scope and decisions RPD1–RPD5 of 2026-12-04), in Rust source order:
`PaginatedRequestParams` (RP01 `with_cursor`), `ProgressNotificationParam` (RP02 `new`, RP03
`with_total`, RP04 `with_message`), the three expansions of `paginated_result!` (its body, lines
1894–1972) for `ListResourcesResult` (invocation lines 1982–1984: RP05 `Default`, RP06
`with_all_items`, RP07 `with_ttl_ms`, RP08 `with_cache_scope`), `ListResourceTemplatesResult`
(invocation 1991–1993: RP09–RP12, the same four) and `ListPromptsResult` (invocation 2643–2645:
RP32–RP35, the same four), `ReadResourceRequestParams` (RP13 `new`, RP14 `with_meta`, RP15
`with_input_responses`, RP16 `with_request_state`), `ReadResourceResult` (RP17 `new`, RP18
`with_ttl_ms`, RP19 `with_cache_scope`), RP20 `SubscribeRequestParams::new`, RP21
`UnsubscribeRequestParams::new`, RP22 `ResourceUpdatedNotificationParam::new`,
`SubscriptionsListenResultMeta` (RP23 `new`, RP24 `subscription_id`, RP25
`set_subscription_id`, RP26 `server_info`, RP27 `set_server_info`), `SubscriptionsListenResult`
(RP28 `new`, RP29 `complete`), `SubscriptionsAcknowledgedNotificationParams` (RP30 `new`, RP31
`with_meta`), `GetPromptRequestParams` (RP36 `new`, RP37 `with_arguments`, RP38 `with_meta`, RP39
`with_input_responses`, RP40 `with_request_state`), RP41 `SetLevelRequestParams::new`,
`LoggingMessageNotificationParam` (RP42 `new`, RP43 `with_logger`).

Not targets (decisions RPD2, RPD3): the six `RequestParamsMeta` impls (of `PaginatedRequestParams`,
`ReadResourceRequestParams`, `SubscribeRequestParams`, `UnsubscribeRequestParams`,
`GetPromptRequestParams`, `SetLevelRequestParams`), the custom `Deserialize` (lines 2518–2530),
the `Deref` (lines 2532–2538) and `DerefMut` (lines 2540–2544) and the `JsonSchema` impl (lines
2547–2568, `#[cfg(feature = "schemars")]` at line 2546) of `SubscriptionsListenResultMeta`,
`deserialize_ttl_ms` (lines 1865–1871) and `deserialize_cache_scope` (lines 1880–1892), the
derived `Default` of `PaginatedRequestParams` (line 1757) and `GetPromptRequestParams` (line
2649), the other derived/serde/schemars impls, `ListToolsResult`, `ListSkillsResult` (the other two
`paginated_result!` expansions, second half), and `SubscriptionsListenRequestParams::{new,
with_meta}` (lines 2445–2456; Z12, Z13 of the subscription filter API, signed off earlier).

Linkage (decisions RPD1, RPD4): `patch-20` for RP23 `SubscriptionsListenResultMeta::new` and
RP25 `set_subscription_id` (hunk S1: `subscription_id.into_json_value()` becomes
`prim::request_id_to_value(subscription_id)`), RP24 `subscription_id` (hunk S2: the closure body
`RequestId::deserialize(value).ok()` becomes `prim::request_id_from_value(value)`) and RP29
`SubscriptionsListenResult::complete` (calls RP23); `patch-17` for RP26 `server_info` and RP27
`set_server_info` (no hunk of their own; they call I16a `server_info_from_meta` and I17a
`set_server_info_on_meta`, hunks D1/D2 of patch 17); `ORIGINAL` for the other 37 targets.

Signed off by the spec owner on 2026-12-04 (decision RPS1) and proved in
`formal/proofs/Proofs/Model/ReqParams.lean`; the theorem docstrings below are the signed-off text,
with the bug numbers of decision RPS2 added. The 60 top-level statements are restated below (in
source order, see "Statements here", the corollaries and compositions last), the 11 about
intermediate functions and the compositions that mention them in
`formal/proofs/Proofs/Internal/Model.lean` (65 and 6 when signed off: five compositions moved there
unchanged in the cycle of the second half of `model.rs`, decision MHD9a), each as
`Theorems.model.<Type>.<name>`, where `<name>` is the spec theorem's name without `_spec`
(`Insts.CoreDefaultDefault.default_spec` becomes `Insts.CoreDefaultDefault.default`,
`subscription_id_spec_of_keys_fit` becomes `subscription_id_of_keys_fit`). Line numbers are upstream
`7caec76` unless marked "patched" (see "Source lines"). No new definition: the statements use
`Defs.Meta` (`KeysFit`, `StringAtFits`, `Inserted`, `NumberOrStringEncodes`,
`NumberOrStringDecodes`, signed off with `meta.rs`, decision YS1) and `Defs.Skill` (`mapLookup`,
`UsizeFits`).

| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| RP01 | `PaginatedRequestParams::with_cursor` | `PaginatedRequestParams.with_cursor_spec` | `cursor := cursor` (`None` clears, RPR1) | none | Specs |
| RP02 | `ProgressNotificationParam::new` | `ProgressNotificationParam.new_spec` | `{token, progress, None, None, None}` (RPR2) | none | Specs |
| RP03 | `…::with_total` | `ProgressNotificationParam.with_total_spec` | `total := Some(total)` (RPR2) | none | Specs |
| RP04 | `…::with_message` | `ProgressNotificationParam.with_message_spec`, `_fail` | `message := Some(m.into())` | caller code | Specs |
| RP05 | `Default for ListResourcesResult` | `ListResourcesResult.Insts.CoreDefaultDefault.default_spec` | `{Some(COMPLETE), None, None, None, None, []}` (RPR3) | none | Specs |
| RP06 | `ListResourcesResult::with_all_items` | `ListResourcesResult.with_all_items_spec` | `{Some(COMPLETE), None, None, None, None, items}` (RPR4, bug H58) | none | Internal |
| RP07 | `ListResourcesResult::with_ttl_ms` | `ListResourcesResult.with_ttl_ms_spec` | `ttl_ms := Some(t)` (RPR5) | none | Specs |
| RP08 | `ListResourcesResult::with_cache_scope` | `ListResourcesResult.with_cache_scope_spec` | `cache_scope := Some(s)` (RPR5) | none | Specs |
| RP09 | `Default for ListResourceTemplatesResult` | `ListResourceTemplatesResult.Insts.CoreDefaultDefault.default_spec` | as RP05 (RPR3) | none | Specs |
| RP10 | `ListResourceTemplatesResult::with_all_items` | `ListResourceTemplatesResult.with_all_items_spec` | as RP06 (RPR4, bug H58) | none | Internal |
| RP11 | `ListResourceTemplatesResult::with_ttl_ms` | `ListResourceTemplatesResult.with_ttl_ms_spec` | as RP07 | none | Specs |
| RP12 | `ListResourceTemplatesResult::with_cache_scope` | `ListResourceTemplatesResult.with_cache_scope_spec` | as RP08 | none | Specs |
| RP13 | `ReadResourceRequestParams::new` | `ReadResourceRequestParams.new_spec`, `_fail` | `{None, uri.into(), None, None}` (RPR6) | caller code | Specs |
| RP14 | `…::with_meta` | `ReadResourceRequestParams.with_meta_spec` | `meta := Some(meta)` (RPR5) | none | Specs |
| RP15 | `…::with_input_responses` | `ReadResourceRequestParams.with_input_responses_spec` | `input_responses := Some(r)` (RPR5) | none | Specs |
| RP16 | `…::with_request_state` | `ReadResourceRequestParams.with_request_state_spec`, `_fail` | `request_state := Some(s.into())` (RPR5) | caller code | Specs |
| RP17 | `ReadResourceResult::new` | `ReadResourceResult.new_spec` | `{Some(COMPLETE), None, None, contents, None}` (RPR4, bug H58) | none | Specs |
| RP18 | `ReadResourceResult::with_ttl_ms` | `ReadResourceResult.with_ttl_ms_spec` | `ttl_ms := Some(t)` (RPR5) | none | Specs |
| RP19 | `ReadResourceResult::with_cache_scope` | `ReadResourceResult.with_cache_scope_spec` | `cache_scope := Some(s)` (RPR5) | none | Specs |
| RP20 | `SubscribeRequestParams::new` | `SubscribeRequestParams.new_spec`, `_fail` | `{None, uri.into()}` (RPR6) | caller code | Specs |
| RP21 | `UnsubscribeRequestParams::new` | `UnsubscribeRequestParams.new_spec`, `_fail` | `{None, uri.into()}` (RPR6) | caller code | Specs |
| RP22 | `ResourceUpdatedNotificationParam::new` | `ResourceUpdatedNotificationParam.new_spec`, `_fail` | `{uri.into(), None}` (RPR6) | caller code | Specs |
| RP23 | `SubscriptionsListenResultMeta::new` (patch 20) | `SubscriptionsListenResultMeta.new_spec`, `_fail` | the one entry subscription-id key ↦ the id's JSON value (RPR7) | (U); `_fail`: (Ū) | Internal |
| RP24 | `…::subscription_id` (patch 20) | `SubscriptionsListenResultMeta.subscription_id_spec`, `_fail_key`, `_fail_value` | `None` if the key is absent, else the `NumberOrString` decoding of its value (RPR8, bug H59) | (K), (V); `_fail_key`: (K̄); `_fail_value`: (K), (V̄) | Specs |
| RP25 | `…::set_subscription_id` (patch 20) | `SubscriptionsListenResultMeta.set_subscription_id_spec`, `_fail` | the key set to the id's JSON value (`Inserted`, RPR7) | (U); `_fail`: (Ū) | Specs |
| RP26 | `…::server_info` (patch 17) | `SubscriptionsListenResultMeta.server_info_spec`, `_fail` | as I16a on the map (RPR9) | (K); `_fail`: (K̄) | Specs |
| RP27 | `…::set_server_info` (patch 17) | `SubscriptionsListenResultMeta.set_server_info_spec` | as I17a on the map (`Inserted`) | none | Specs |
| RP28 | `SubscriptionsListenResult::new` | `SubscriptionsListenResult.new_spec` | `{COMPLETE, meta}` (RPR10, bug H60) | none | Internal |
| RP29 | `SubscriptionsListenResult::complete` (patch 20) | `SubscriptionsListenResult.complete_spec`, `_fail` | `COMPLETE`, meta as RP23 (RPR10, bug H60) | (U); `_fail`: (Ū) | Specs |
| RP30 | `SubscriptionsAcknowledgedNotificationParams::new` | `SubscriptionsAcknowledgedNotificationParams.new_spec` | `{None, notifications}` | none | Specs |
| RP31 | `…::with_meta` | `SubscriptionsAcknowledgedNotificationParams.with_meta_spec` | `meta := Some(meta)` (RPR5) | none | Specs |
| RP32 | `Default for ListPromptsResult` | `ListPromptsResult.Insts.CoreDefaultDefault.default_spec` | as RP05 (RPR3) | none | Specs |
| RP33 | `ListPromptsResult::with_all_items` | `ListPromptsResult.with_all_items_spec` | as RP06 (RPR4, bug H58) | none | Internal |
| RP34 | `ListPromptsResult::with_ttl_ms` | `ListPromptsResult.with_ttl_ms_spec` | as RP07 | none | Specs |
| RP35 | `ListPromptsResult::with_cache_scope` | `ListPromptsResult.with_cache_scope_spec` | as RP08 | none | Specs |
| RP36 | `GetPromptRequestParams::new` | `GetPromptRequestParams.new_spec`, `_fail` | `{None, name.into(), None, None, None}` (RPR6) | caller code | Specs |
| RP37 | `…::with_arguments` | `GetPromptRequestParams.with_arguments_spec` | `arguments := Some(a)` (RPR5) | none | Specs |
| RP38 | `…::with_meta` | `GetPromptRequestParams.with_meta_spec` | `meta := Some(meta)` (RPR5) | none | Specs |
| RP39 | `…::with_input_responses` | `GetPromptRequestParams.with_input_responses_spec` | `input_responses := Some(r)` (RPR5) | none | Specs |
| RP40 | `…::with_request_state` | `GetPromptRequestParams.with_request_state_spec`, `_fail` | `request_state := Some(s.into())` (RPR5) | caller code | Specs |
| RP41 | `SetLevelRequestParams::new` | `SetLevelRequestParams.new_spec` | `{None, level}` (RPR12) | none | Specs |
| RP42 | `LoggingMessageNotificationParam::new` | `LoggingMessageNotificationParam.new_spec` | `{level, None, data, None}` (RPR12) | none | Specs |
| RP43 | `…::with_logger` | `LoggingMessageNotificationParam.with_logger_spec`, `_fail` | `logger := Some(l.into())` (RPR12) | caller code | Specs |
| RP24 | all keys fit | `SubscriptionsListenResultMeta.subscription_id_spec_of_keys_fit` | as RP24 | (KF), (V) | Specs |
| RP26 | all keys fit | `SubscriptionsListenResultMeta.server_info_spec_of_keys_fit` | as RP26 | (KF) | Specs |
| RP05 = RP06 | `ListResourcesResult::default()` | `ListResourcesResult.default_eq_with_all_items` | `= with_all_items(Vec::new())` (RPR3) | none | Internal (MHD9a) |
| RP09 = RP10 | `ListResourceTemplatesResult::default()` | `ListResourceTemplatesResult.default_eq_with_all_items` | `= with_all_items(Vec::new())` (RPR3) | none | Internal (MHD9a) |
| RP32 = RP33 | `ListPromptsResult::default()` | `ListPromptsResult.default_eq_with_all_items` | `= with_all_items(Vec::new())` (RPR3) | none | Internal (MHD9a) |
| RP29 = RP28 ∘ RP23 | `complete(id)` | `SubscriptionsListenResult.complete_eq_new` | `= new(SubscriptionsListenResultMeta::new(id))` | none | Internal (MHD9a) |
| RP24 ∘ RP23 | `SubscriptionsListenResultMeta::new(id).subscription_id()` | `SubscriptionsListenResultMeta.subscription_id_new` | `Some(id)` | (U) | Internal (MHD9a) |
| RP24 ∘ RP25 | `set_subscription_id(id)`, then `subscription_id()` | `SubscriptionsListenResultMeta.subscription_id_set_subscription_id` | `Some(id)` | (KF), (U) | Specs |
| RP24 ∘ RP29 | `complete(id).meta.subscription_id()` | `SubscriptionsListenResult.subscription_id_meta_complete` | `Some(id)` | (U) | Specs |
| RP26 ∘ RP27 | `set_server_info(info)`, then `server_info()` | `SubscriptionsListenResultMeta.server_info_set_server_info` | `decodeImplementationOwned (encodeImplementation info)`, unopened (RPR9) | (KF) | Specs |
| RP26 ∘ RP27 | the same, for an `info` that round-trips | `SubscriptionsListenResultMeta.server_info_set_server_info_of_decode_encode` | `Some(info)` (RPR9) | (KF), (RT) | Specs |
| RP24 ∘ RP27 | `set_server_info(info)`, then `subscription_id()` | `SubscriptionsListenResultMeta.subscription_id_set_server_info` | `= subscription_id()` of the original, as computations | none | Specs |
| RP26 ∘ RP25 | `set_subscription_id(id)`, then `server_info()` | `SubscriptionsListenResultMeta.server_info_set_subscription_id` | `= server_info()` of the original, as computations | (U) | Specs |

So 43 targets (43 function statements), 15 failure companions (caller code: RP04, RP13, RP16, RP20,
RP21, RP22, RP36, RP40, RP43, one each; Lean only: RP23, RP25, RP29 one each for (Ū), RP24 two, RP26
one), 2 corollaries under "every key fits" (RP24, RP26) and 11 compositions: 71 statements, 60 for
`Specs` and 11 for `Internal` (RP06, RP10, RP33, RP23 with its `_fail`, RP28, and since decision
MHD9a the five compositions that mention them: the three `default_eq_with_all_items`,
`complete_eq_new` and `subscription_id_new`).

### Placement (top-level rule, computed from the bodies in `Rmcp/Funs.lean`; decisions RPD1–RPD5)

`Rmcp/Funs.lean` with sha256 `06c978d7…` defines RP01–RP22 at lines 9399–9844, RP23–RP31 at
10611–10735 and RP32–RP43 at 10779–10966. The only calls of a target from another translated body
are: RP06 `ListResourcesResult::with_all_items` from RP05 (line 9532), RP10
`ListResourceTemplatesResult::with_all_items` from RP09 (line 9614), RP33
`ListPromptsResult::with_all_items` from RP32 (line 10799), RP23
`SubscriptionsListenResultMeta::new` from RP29 (line 10720) and RP28
`SubscriptionsListenResult::new` from RP29 (line 10721). These five are intermediate:
`formal/proofs/Proofs/Internal/Model.lean` (with RP23's `_fail`). The other 38 are top-level,
`formal/specs/Specs/Model.lean`. Every composition mentions a top-level function (the `Default`s,
`complete`, `subscription_id`, `set_subscription_id`, `server_info`, `set_server_info`), so all
eleven were placed in `Specs` when signed off (precedent: I16 ∘ I18 of the initialization API). By
the written rule of `formal/CONTRIBUTING.md` ("Spec files": a composition that mentions an
intermediate function is internal; decision MHD9a, 2026-12-05, in the cycle of the second half of
`model.rs`) the five that also mention an intermediate function, the three
`default_eq_with_all_items` (RP06, RP10, RP33), `complete_eq_new` (RP23, RP28) and
`subscription_id_new` (RP23), moved unchanged to `formal/proofs/Proofs/Internal/Model.lean`; the
other six stay in `Specs`.

Effect on earlier statements (decision RPD5, 2026-12-04): Y01 `MetaObject::new` (`meta.rs`) is
called only by RP23 (`Rmcp/Funs.lean` with sha256 `06c978d7…`, line 10615) and became intermediate;
its restatement `Theorems.meta.MetaObject.new` moved unchanged from
`formal/specs/Specs/Model/Meta.lean` to `formal/proofs/Proofs/Internal/Model/Meta.lean` (top-level
and internal statements of `meta.rs`: 27 and 17, previously 28 and 16). No other earlier statement
moves: RP26 and RP27 call the private I16a `server_info_from_meta` and I17a
`set_server_info_on_meta` (lines 10691, 10701), already `Internal`; the placement paragraph of the
initialization section, which called `SubscriptionsListenResultMeta::server_info`/`set_server_info`
a non-target, now names them RP26 and RP27.

### What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). No target returns a Rust `Result`. Every
postcondition determines the result: a whole-structure equality (every constructor and setter
except below), the two fields of a `SubscriptionsListenResult` (RP29), the entries of a fresh map
(RP23: exactly one entry, whose value `NumberOrStringEncodes` determines), a map through
`Inserted` (RP25, RP27: determines the entries of a sorted map, every Rust `BTreeMap`; the entry
order of an unsorted map, which exists only in Lean, is not stated), an `Option` equal to a term
in the opaque decoder `ExtModel.decodeImplementationOwned` (RP26, unopened), or the
`NumberOrString` decoding relation `NumberOrStringDecodes` (RP24; it determines the result, its
float clause through the opaque `ExtModel.f64IntegralToI64`, float rule). The failures of the
Lean model are: the caller's `Into<String>` conversions (`_fail` companions); a non-UTF-8
`Arc<str>` inside a string id (RP23, RP25, RP29: `str::to_owned` in the encoding, `fail undef`,
Lean only); a `_meta` key over `usize::MAX` bytes borrowed by the lookup (RP24, RP26: `fail
maximumSizeExceeded`, Lean only); and a stored JSON string over `usize::MAX` bytes decoded by RP24
(`String::as_str`, `fail maximumSizeExceeded`, Lean only). For each function the premises and its
`_fail` companions cover every input.

### Premises (caller must ensure)

* **caller code** (RP04, RP13, RP16, RP20, RP21, RP22, RP36, RP40, RP43): the caller's `into()`
  returns the string the hypothesis names (as `tool.rs` L10, the tool-call API D08, D11); side
  effects not described. The `_fail` companions take the failing conversion instead (one
  conversion per function, so no order question). RP01 takes `Option<String>` directly (no
  `Into<Cursor>`), so it needs none.
* **(U)** (RP23, RP25, RP29; the compositions through them): if the id is `String(s)`, the bytes
  of the `Arc<str>` `s` are UTF-8 (`ExtModel.IsUtf8 s.data.val`; review rule (ii)(a) of
  `ExtModel.IsUtf8`, as Y26 `NotificationMetaObject::set_subscription_id`). Exact: the model of
  `str::to_owned` in `ExtModel.encodeNumberOrString` fails with `undef` on non-UTF-8 bytes. Every
  Rust `str` is UTF-8. **(Ū)** its negation, in the `_fail` companions.
* **(K) reached keys fit** (RP24 for `"io.modelcontextprotocol/subscriptionId"`, RP26 for
  `"io.modelcontextprotocol/serverInfo"`): every key that the lookup borrows before it reaches the
  first key equal to the literal (the entries of `self.entries.takeWhile (fun e => !decide (e.1 =
  literal))`) has at most `usize::MAX` UTF-8 bytes (`Defs.Skill.UsizeFits`). Why: the model of
  `Map::get` (`ExtModel.HashMap.find` with the `Borrow<str>` of `String`) borrows each key as
  `&str`, in entry order, until one has the bytes of the query; the `Borrow<str>` model of `String`
  fails (`maximumSizeExceeded`) above `Usize.max` bytes. Exactly the success condition of the
  lookup (the matching key has the bytes of the literal, the keys after it are never borrowed);
  precedent I16a (K). The `takeWhile` order is the entry-list order of the Lean model, with no
  meaning in Rust (where `Map::get` is a `BTreeMap` search); met by every Rust map. **(K̄)** its
  negation (some such key does not fit), in the `_fail`/`_fail_key` companions.
* **(V) stored string fits** (RP24): `Defs.Meta.StringAtFits self
  "io.modelcontextprotocol/subscriptionId"`: if the value found under the key is a JSON string,
  it has at most `usize::MAX` UTF-8 bytes (the `String::as_str` of `ExtModel.decodeNumberOrString`;
  as Y25 (V)). Met by every Rust `String`. **(V̄)** under (K): the value found is `String(s)` and
  `s` has more than `usize::MAX` bytes, in `subscription_id_fail_value` (Rust order: the lookup's
  key borrows come before the decoding, so (K̄) is checked first).
* **(KF) every key fits**: `Defs.Meta.KeysFit self`, which implies (K). The `_of_keys_fit`
  corollaries restate RP24 and RP26 under it, and the three round-trip compositions that read a
  written map (`subscription_id_set_subscription_id`, `server_info_set_server_info`,
  `server_info_set_server_info_of_decode_encode`) take it on the original map (the written map's
  entry order is not stated by `Inserted`). There it is sufficient, not exact: (K) on `self` for the
  key read would suffice, since `Map::insert` borrows no key and adds at most the literal key, which
  fits. Met by every Rust map. Writers (RP23, RP25, RP27) need no key premise (`Map::insert`
  compares keys through `ExtModel.utf8`, which never fails).
* **(RT) round trip of the given value** (`server_info_set_server_info_of_decode_encode` only):
  `ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) = some
  server_info` for the specific `server_info` stored; not assumed for every value
  (`formal/docs/TRUSTED_BASE.md`, "Serde outcomes", decision YD1; precedent I16 ∘ I18). Both sides
  are opaque constants; it is backed only by the Rust tests `i17_external_models`,
  `i17_discover_result_server_info` and `rp20_server_info`.
* No other premise: `Vec::default` (`Vec::new`), `MetaObject::new` (Y01), the `Deref`/`DerefMut`
  of `MetaObject` (translated, identities), `str::to_owned` of the UTF-8 literal key,
  `Map::insert`, `Option::and_then`, `prim::request_id_to_value` on a `Number`,
  `prim::implementation_to_value`/`implementation_from_value` never fail in their models; `F64`
  values are only moved (RP02, RP03; `F64` abstract, decision XD3).

### External models used

`formal/trusted/Rmcp/FunsExternal.lean`, section "`model.rs` request/notification parameter
builders" (patch 20, decision RPD1): `model.prim.request_id_to_value`
(`ExtModel.encodeNumberOrString subscription_id`; RP23, RP25, RP29) and
`model.prim.request_id_from_value` (`ExtModel.decodeNumberOrString value`; RP24), both the reviewed
`NumberOrString` codecs of patch 09 (decision YD1); the statements describe them through the
independent `Defs.Meta` relations `NumberOrStringEncodes`/`NumberOrStringDecodes` (as Y25, Y26), the
float clause through the opaque `ExtModel.f64IntegralToI64`, unopened. Patch-17 section:
`model.prim.implementation_from_value` (`ExtModel.decodeImplementationOwned`, opaque; RP26) and
`model.prim.implementation_to_value` (`ExtModel.encodeImplementation`, opaque; RP27), through
I16a/I17a. Earlier sections: `str::to_owned` (`ExtModel.strOfBytes?`), `String::as_str`/`as_bytes`
(`maximumSizeExceeded` over `usize::MAX` bytes), `Borrow<str> for String`, the `Eq` of `str`
(`Str.Insts.CoreCmpEq`, byte equality, the comparisons of the lookup), `Map::get` with `Q = str`
(`ExtModel.HashMap.find`), `Map::insert` (`ExtModel.mapInsert`), `Map::new`, `Vec::default`,
`Option::and_then`. From the Aeneas library: `Vec::new`. No statement opens
`ExtModel.decodeImplementationOwned`, `ExtModel.encodeImplementation` or
`ExtModel.f64IntegralToI64`.

### Not covered

Allocation failure; a stack overflow of `RequestId::deserialize` on a deeply nested value under the
subscription-id key, of the server-info decoding, or of dropping a replaced `Value` (RP25, RP27;
stated exceptions of the patch-20 and patch-17 models); drop glue of replaced fields; caller `Into`
side effects; what `ExtModel.decodeImplementationOwned`/`encodeImplementation` and
`ExtModel.f64IntegralToI64` return (opaque); the values of the `F64` fields (abstract, decision XD3:
`progress` and `total` are stated as moved, nothing about NaN, sign or range); the serde
(de)serialization of all these types (`camelCase`, `_meta`, `skip_serializing_if`, the
`ttlMs`/`cacheScope` normalisation of `deserialize_ttl_ms`/`deserialize_cache_scope`, the
`json_float` deserializers of `progress`/`total`); the custom `Deserialize` of
`SubscriptionsListenResultMeta` (lines 2518–2530: rejects a map without the subscription-id key or
whose value does not decode as a `RequestId`) and its `Deref`/`DerefMut` (lines 2532–2544, see
RPR11, bug H61) and `JsonSchema`; the six `RequestParamsMeta` impls (`meta()` is
`self.meta.as_ref()`, `meta_mut()` is `&mut self.meta`); the derived `Default` of
`PaginatedRequestParams` and `GetPromptRequestParams`; `ListToolsResult` and `ListSkillsResult`
(MH10–MH13 and MH23–MH26 of the second half of `model.rs`, below); the `#[deprecated]` attributes of
the logging types (SEP-2577) and the `#[non_exhaustive]` and `#[expect(clippy::exhaustive_structs)]`
attributes; the `serde_json` feature `preserve_order` (the `Inserted` sortedness clause; off in the
translated configuration).

### Bugs and recorded behaviours (decision RPS2)

Stated exactly by the statements named; signed off 2026-12-04 (decision RPS1). Classified on
2026-12-04 (decision RPS2): RPR4 is bug **H58**, RPR8 is bug **H59**, RPR10 is bug **H60** and
RPR11 is bug **H61**, all of low severity (`formal/docs/FINDINGS.md`, "Bugs found"; RPR11 has no
Lean statement); RPR1–RPR3, RPR5–RPR7, RPR9 and RPR12 are recorded behaviours, not bugs. (The
prefix `RPR` avoids a clash with R…, DR…, IR…, OR…, ZR….)

* **RPR1** (`with_cursor` takes an `Option` and replaces): `with_cursor(None)` clears a previous
  cursor and `with_cursor(Some(c))` replaces it (upstream lines 1770–1773, `self.cursor =
  cursor`), unlike the other `with_*` setters of this cycle, which take the bare value and store
  `Some`; the cursor text is not checked (any string, `""` included); `meta` is untouched.
  Statement `PaginatedRequestParams.with_cursor_spec`. Rust test `rp20_paginated_request_params`.
* **RPR2** (progress values are stored unchecked): `ProgressNotificationParam::new` and
  `with_total` store the `f64` arguments as given (lines 1818–1826, 1829–1832): no check that
  `progress` increases (the field doc, line 1799, "should increase every time progress is made"),
  that `total ≥ progress`, or that either is finite or non-negative (NaN, infinities, `-0.0` kept,
  Rust test only; the Lean statements only say the `F64` is moved, decision XD3). `new` sets
  `total`, `message` and `meta` to `None`. Statements RP02, RP03. Rust test
  `rp20_progress_notification_param`.
* **RPR3** (the `Default` of a paginated result is not all-`None`): the hand-written `impl
  Default` of `paginated_result!` (lines 1940–1944) is `with_all_items(Default::default())`,
  so `ListResourcesResult::default()`, `ListResourceTemplatesResult::default()` and
  `ListPromptsResult::default()` carry `result_type: Some(ResultType::COMPLETE)` and an empty item
  list, not the field-wise default `result_type: None` a `#[derive(Default)]` would give (which
  serializes without `resultType`); the `result_type` field doc says "Constructors default to
  `Some(ResultType::COMPLETE)`" (lines 1903–1910). Statements RP05, RP09, RP32 and the three
  `default_eq_with_all_items`. Rust test `rp20_paginated_results`.
* **RPR4** (bug H58, low severity; constructors leave the 2026-07-28 caching fields absent):
  `with_all_items` (the `paginated_result!` body, lines 1947–1956) and `ReadResourceResult::new`
  (lines 2099–2107) set `result_type` to `Some(ResultType::COMPLETE)`, as the `result_type` field
  docs announce ("Constructors default to `Some(ResultType::COMPLETE)`", lines 1903–1910 and
  2061–2068), but set `ttl_ms` and `cache_scope` (and `meta`; for the paginated results also
  `next_cursor`) to `None`, although their field docs (the `paginated_result!` body, lines 1919–1921
  and 1928–1930; `ReadResourceResult`, lines 2073–2075 and 2082–2084) call them "Required by spec
  version 2026-07-28, but optional here to maintain compatibility with older spec versions"; the
  `ServerHandler` dispatch fills missing hints (`ttlMs: 0`, `cacheScope: "private"`;
  `fill_missing_cache_hints`, lines 5085–5140, called only at `handler/server.rs` lines 315–321)
  before answering a peer on 2026-07-28 or later, so a result that does not pass through it omits
  `ttlMs`/`cacheScope` on the wire: one from a custom `Service<RoleServer>`, one serialized
  directly, and the `prompts/list` answer of the SDK's own `rmcp::handler::server::router::Router`,
  which answers that request itself with `ListPromptsResult { prompts, ..Default::default() }`
  (`handler/server/router.rs` lines 142–148; likewise `tools/list`, lines 119–124, MHR4 below)
  (decisions RPS3, RPS7). By default (`ClientCacheConfig` `default_ttl` zero,
  `service/client/cache.rs`) the rmcp client does not cache such a result. It treats an absent
  `cacheScope` as private (`service/client/cache.rs` lines 274–278); a client that applies the
  model's wire default for an absent `cacheScope` (`Public`, lines 1845–1847) and a positive default
  TTL may share such a result across users, while the compensated answer (`ttlMs: 0`, `private`,
  lines 5138–5139) is never shared. The items or contents are stored unchanged (empty allowed).
  Statements RP06, RP10, RP17, RP33 and the `Default`s. Rust tests `rp20_paginated_results`,
  `rp20_read_resource`.
* **RPR5** (setters replace without checks): each `with_*` setter replaces its one field and
  touches no other; a later call replaces an earlier value. `with_ttl_ms` stores any `u64` (`0`,
  `u64::MAX`); `with_cache_scope` either scope; `with_meta` (RP14, RP31, RP38) stores
  `Some(meta)`, replacing a previous meta as a whole (no merge of keys) and unable to clear it
  (the argument is not an `Option`, unlike `CallToolResult::with_meta`, D06);
  `with_input_responses` and `with_request_state` store any value independently of each other:
  the field docs (lines 2007–2011, 2660–2664) describe both as coming from a previous
  `InputRequiredResult`, and only the method docs (lines 2033, 2039, 2693, 2699) say "for an MRTR
  retry"; the builders require neither the other nor any earlier result;
  `with_arguments` stores any map (`Some({})` for an empty one). Statements RP03, RP04, RP07, RP08,
  RP11, RP12, RP14–RP16, RP18, RP19, RP31, RP34, RP35, RP37–RP40, RP43. Rust tests
  `rp20_read_resource`, `rp20_get_prompt`, `rp20_setters_on_full_values`.
* **RPR6** (URIs and names are not validated): `ReadResourceRequestParams::new`,
  `SubscribeRequestParams::new`, `UnsubscribeRequestParams::new`,
  `ResourceUpdatedNotificationParam::new` accept any string as `uri` (not checked to be a URI,
  `""` included) and `GetPromptRequestParams::new` any `name`; every other field is `None`.
  Statements RP13, RP20–RP22, RP36. Rust tests `rp20_read_resource`,
  `rp20_subscribe_unsubscribe_updated`, `rp20_get_prompt` (the derived `Default` of
  `GetPromptRequestParams` equals `new("")`, Rust only).
* **RPR7** (the subscription id is stored as its JSON value; set replaces that key only):
  `SubscriptionsListenResultMeta::new(id)` (lines 2483–2490) is the map with exactly one entry,
  `"io.modelcontextprotocol/subscriptionId"` ↦ `id.into_json_value()` (a number as
  `PosInt`/`NegInt`, a string as a JSON string); it carries no server information.
  `set_subscription_id` (lines 2500–2505) inserts the same entry, replacing an earlier value and
  keeping every other key. Statements RP23, RP25, RP29. Rust tests
  `rp20_subscriptions_listen_result_meta`, `rp20_external_models_request_id`.
* **RPR8** (bug H59, low severity; `subscription_id` decodes as `RequestId` and conflates absent and
  invalid): `subscription_id` (lines 2493–2497) returns `None` both when the key is absent and when
  the stored value does not decode (`RequestId::deserialize(value).ok()`): `null`, booleans, arrays,
  objects, a `PosInt` above `i64::MAX`, a non-integral float or one of magnitude `≥ 2^53` give
  `None`; an integral float below `2^53` gives `Number` (so `1.0` and `-2e2` decode, Rust test; in
  Lean only through `ExtModel.f64IntegralToI64`); a JSON string gives `String` (so `"7"` decodes to
  `String("7")`, distinct from `Number(7)`). The doc's condition "if the metadata remains valid"
  (line 2492) covers the `None`; both states arise only after mutation through `DerefMut` (RPR11,
  H61), and the rmcp client then fails closed. Statements RP24 and its companions. Rust test
  `rp20_subscriptions_listen_result_meta`.
* **RPR9** (`server_info` of the listen-result meta, as IR5 and IR8): `None` when the key is absent
  and when the stored value does not decode; `set_server_info` stores `serde_json::to_value(info)`
  and `server_info` reads it back through `from_value(..).ok()`, stated as
  `decodeImplementationOwned (encodeImplementation info)` unopened; `Some(info)` only under (RT)
  for the specific value. Statements RP26, RP27, `server_info_set_server_info`,
  `server_info_set_server_info_of_decode_encode`. Rust test `rp20_server_info`.
* **RPR10** (bug H60, low severity; `complete` omits the server information):
  `SubscriptionsListenResult::complete(id)` (lines 2591–2593) is
  `new(SubscriptionsListenResultMeta::new(id))`: result type `COMPLETE` and a meta holding only the
  subscription id, although the `JsonSchema` of the meta (lines 2558–2561, the text at line 2559)
  says of the server-info key "Identifies the server software producing the response. Servers SHOULD
  include this field on every response unless specifically configured not to do so.";
  `SubscriptionsListenResult::new` (lines 2583–2588) takes any meta unchanged (no check that it
  holds a decodable id). The SDK's server handler adds the server information right after `complete`
  (`handler/server.rs` lines 209–213), and the SDK's `Router` passes `subscriptions/listen` on to
  the handler (`handler/server/router.rs` line 149), so every SDK path adds it; only a custom
  `Service` returning `complete(id)` directly lacks it. Statements RP28, RP29, `complete_eq_new`,
  `subscription_id_meta_complete`. Rust test `rp20_subscriptions_listen_result`.
* **RPR11** (bug H61, low severity; the meta invariant is not kept by the type; not stated,
  `Deref`/`DerefMut` not targets, RPD2): the custom `Deserialize` (lines 2518–2530) accepts a map
  only if the subscription-id key is present and its value decodes as a `RequestId`, and `new`/
  `set_subscription_id` establish that; but the public `DerefMut` to `MetaObject` (lines 2540–2544)
  lets a caller remove the key or overwrite it with an undecodable value, after which
  `subscription_id()` is `None` and the value no longer deserializes back from its own
  serialization. No Lean statement covers it.
* **RPR12** (logging builders store as given): `SetLevelRequestParams::new` (lines 2770–2772) and
  `LoggingMessageNotificationParam::new` (lines 2815–2822) set `meta` (and `logger`) to `None` and
  store the level and the `data` value unchanged (any `Value`, `null` included); `with_logger`
  stores any name. The types are `#[deprecated]` (SEP-2577) but fully functional. Statements
  RP41–RP43. Rust test `rp20_logging`.

### Rust tests

Patch-02 module `reqparams_boundary_tests` (13 RP tests, expected values from the upstream source
at `7caec76` and `serde_json 1.0.154`; decisions RPD1–RPD3): `rp20_paginated_request_params`
(RP01), `rp20_progress_notification_param` (RP02–RP04), `rp20_paginated_results` (RP05–RP12,
RP32–RP35), `rp20_read_resource` (RP13–RP19), `rp20_subscribe_unsubscribe_updated` (RP20–RP22),
`rp20_subscriptions_listen_result_meta` (RP23–RP25, hunks S1, S2),
`rp20_external_models_request_id` (the two patch-20 models), `rp20_server_info` (RP26, RP27),
`rp20_subscriptions_listen_result` (RP28, RP29), `rp20_acknowledged` (RP30, RP31),
`rp20_get_prompt` (RP36–RP40), `rp20_setters_on_full_values` (every setter on a value with every
field set), `rp20_logging` (RP41–RP43).

### Source lines

Line numbers in the docstrings are upstream `7caec76` unless marked "patched". The patched copy is
`.llbc/work/crates/rmcp/src/model.rs` with patches 01–20 (`patch -p1 -F 0`); its lines are those
of the generated `Source:` comments of `Rmcp/Funs.lean`. A patched line is upstream + 18 for
upstream lines 1769–2246, + 41 for lines 2445–2484 (patch 16 adds lines in between), + 43 for
lines 2485–2492 (hunk S1 adds two comment lines after `let mut meta` in `new`), + 46 for lines
2493–2500 (hunk S2 adds three lines before `pub fn subscription_id`), + 47 from line 2501 on
(hunk S1 adds one comment line at the start of the body of `set_subscription_id`); measured on
the patched copy (`.llbc/work` of the scout clone) and consistent with the `Source:` lines of
`Rmcp/Funs.lean`. The targets generated by `paginated_result!` cite its body (one source for the
three expansions) and their invocation; a `Default` is cited by its `impl` block (lines
1940–1944, patched 1958–1962).

| ID | Function | Upstream lines | Patched lines |
|---|---|---|---|
| RP01 | `PaginatedRequestParams::with_cursor` | 1770–1773 | 1788–1791 |
| RP02 | `ProgressNotificationParam::new` | 1818–1826 | 1836–1844 |
| RP03 | `…::with_total` | 1829–1832 | 1847–1850 |
| RP04 | `…::with_message` | 1835–1838 | 1853–1856 |
| `paginated_result!` body | `Default` (`impl` block) / `with_all_items` / `with_ttl_ms` / `with_cache_scope` | 1940–1944 / 1947–1956 / 1959–1962 / 1965–1968 | 1958–1962 / 1965–1974 / 1977–1980 / 1983–1986 |
| RP05–RP08 | `ListResourcesResult` (invocation) | 1982–1984 | 2000–2002 |
| RP09–RP12 | `ListResourceTemplatesResult` (invocation) | 1991–1993 | 2009–2011 |
| RP13 | `ReadResourceRequestParams::new` | 2018–2025 | 2036–2043 |
| RP14 | `…::with_meta` | 2028–2031 | 2046–2049 |
| RP15 | `…::with_input_responses` | 2034–2037 | 2052–2055 |
| RP16 | `…::with_request_state` | 2040–2043 | 2058–2061 |
| RP17 | `ReadResourceResult::new` | 2099–2107 | 2117–2125 |
| RP18 | `…::with_ttl_ms` | 2110–2113 | 2128–2131 |
| RP19 | `…::with_cache_scope` | 2116–2119 | 2134–2137 |
| RP20 | `SubscribeRequestParams::new` | 2146–2151 | 2164–2169 |
| RP21 | `UnsubscribeRequestParams::new` | 2185–2190 | 2203–2208 |
| RP22 | `ResourceUpdatedNotificationParam::new` | 2223–2228 | 2241–2246 |
| key | `SUBSCRIPTION_ID_META_KEY` | 2473 | 2514 |
| RP23 | `SubscriptionsListenResultMeta::new` | 2483–2490 | 2524–2533 (hunk S1) |
| RP24 | `…::subscription_id` | 2493–2497 | 2539–2543 (hunk S2; comment and attribute 2536–2538) |
| RP25 | `…::set_subscription_id` | 2500–2505 | 2546–2552 (hunk S1) |
| RP26 | `…::server_info` | 2508–2510 | 2555–2557 |
| RP27 | `…::set_server_info` | 2513–2515 | 2560–2562 |
| RP28 | `SubscriptionsListenResult::new` | 2583–2588 | 2630–2635 |
| RP29 | `SubscriptionsListenResult::complete` | 2591–2593 | 2638–2640 |
| RP30 | `SubscriptionsAcknowledgedNotificationParams::new` | 2614–2619 | 2661–2666 |
| RP31 | `…::with_meta` | 2622–2625 | 2669–2672 |
| RP32–RP35 | `ListPromptsResult` (invocation) | 2643–2645 | 2690–2692 |
| RP36 | `GetPromptRequestParams::new` | 2671–2679 | 2718–2726 |
| RP37 | `…::with_arguments` | 2682–2685 | 2729–2732 |
| RP38 | `…::with_meta` | 2688–2691 | 2735–2738 |
| RP39 | `…::with_input_responses` | 2694–2697 | 2741–2744 |
| RP40 | `…::with_request_state` | 2700–2703 | 2747–2750 |
| RP41 | `SetLevelRequestParams::new` | 2770–2772 | 2817–2819 |
| RP42 | `LoggingMessageNotificationParam::new` | 2815–2822 | 2862–2869 |
| RP43 | `…::with_logger` | 2825–2828 | 2872–2875 |
| prim | `request_id_to_value` (model) | 2487, 2503 (`subscription_id.into_json_value()`) | 3793–3795 (patch 20) |
| prim | `request_id_from_value` (model) | 2496 (`RequestId::deserialize(value).ok()`) | 3797–3799 (patch 20) |

Definitions used (no new definition): `Defs.Meta.KeysFit`, `Defs.Meta.StringAtFits`,
`Defs.Meta.Inserted`, `Defs.Meta.NumberOrStringEncodes`, `Defs.Meta.NumberOrStringDecodes`,
`Defs.Skill.mapLookup`, `Defs.Skill.UsizeFits`; and the trusted `ExtModel.IsUtf8`,
`ExtModel.decodeImplementationOwned`, `ExtModel.encodeImplementation`.

## Second half of `model.rs` (MH01–MH39)

The 39 targets of the second half of `model.rs` (upstream lines 3833–5164; scope and decisions
MHD1–MHD7 of 2026-12-05), in Rust source order: `Root` (MH01 `new`, MH02 `with_name`, MH03
`with_meta`), `ListRootsResult` (MH04 `new`, MH05 `with_meta`), MH06
`TryFrom<ElicitRequestParamsWire> for ElicitRequestParams`, `ElicitResult` (MH07 `new`, MH08
`with_content`, MH09 `with_meta`), the `paginated_result!` expansion for `ListToolsResult`
(invocation lines 4398–4402: MH10 `Default`, MH11 `with_all_items`, MH12 `with_ttl_ms`, MH13
`with_cache_scope`), `GetPromptResult` (MH14 `Default`, MH15 `new`, MH16 `with_description`), MH17
`GetTaskParams::new`, MH18 `UpdateTaskParams::new`, MH19 `CancelTaskParams::new`,
`TaskStatusNotificationParams` (MH20 `new`, MH21 `with_meta`, MH22 `From<DetailedTask>`), the
`paginated_result!` expansion for `ListSkillsResult` (invocation lines 4753–4755: MH23–MH26, the
same four), `GetSkillRequestParams` (MH27 `new`, MH28 `with_meta`),
`ReadResourceDirectoryRequestParams` (MH29 `new`, MH30 `with_cursor`, MH31 `with_meta`), MH32
`ClientRequest::method`, MH33 `ClientResult::empty`, `ServerResult` (MH34 `empty`, MH35 `task_ack`,
MH36 `strip_result_type_for_legacy_peer`, MH37 `fill_missing_cache_hints`), MH38
`TryInto<CancelledNotification> for ServerNotification` and MH39 `TryInto<CancelledNotification> for
ClientNotification`.

Not targets (decisions MHD3, MHD4, MHD6): the `Deref`/`DerefMut` of `TaskStatusNotificationParams`
(lines 4728–4740; they translate unmodified, measured), the six `RequestParamsMeta` impls
(`ElicitRequestParams`, lines 4054–4067; `GetTaskParams`, 4610–4617; `UpdateTaskParams`,
4649–4656; `CancelTaskParams`, 4681–4688; `GetSkillRequestParams`, 4784–4791;
`ReadResourceDirectoryRequestParams`, 4831–4838), the `ts_union!` `From` impls (lines 4884–4899),
the serde, `schemars` and derived impls, the 13 `const_string!` marker types in range with their
impls, the `ConstString::as_str` default (line 80) and the `VALUE` constants MH32 reaches.

Linkage (decisions MHD1, MHD5): `patch-21` for MH36 (hunk T1: `result_type.take_if(|result_type|
result_type.is_complete())` becomes `if result_type.as_ref().is_some_and(|result_type|
result_type.is_complete()) { result_type.take(); }`); `patch-18` for MH33 (no hunk of its own; its
enum carries `CreateMessageResult`, whose field `model` hunk R1 of patch 18 renames); `ORIGINAL`
for the other 37 targets.

Signed off by the spec owner on 2026-12-05 (decision MHS1) and proved in
`formal/proofs/Proofs/Model/ModelRest.lean`; the theorem docstrings below are the signed-off text,
with the bug numbers of decision MHS2 added. 82 statements (see "Statements here"): the 72
top-level statements are restated below (in source order, the corollaries and compositions last),
the 10 about intermediate and private functions in `formal/proofs/Proofs/Internal/Model.lean`, each
as `Theorems.model.<Type>.<name>`, where `<name>` is the spec theorem's name without `_spec`
(`Insts.CoreDefaultDefault.default_spec` becomes `Insts.CoreDefaultDefault.default`). Line numbers
are upstream `7caec76` unless marked "patched" (see "Source lines"). Definitions used:
`Defs.ModelRest` (`clientRequestMethod`, `initializeMethod`, `stripComplete`, `resultTypeField`,
`legacyStripped`, `isCacheable`, `cacheHints`, `fillCacheHints`, `hintsFilled`;
`formal/specs/Defs/ModelRest.lean`, signed off with these statements), and the signed-off
`Defs.utf8Bytes`, `Defs.Skill.UsizeFits`, `Defs.Task.resultTypeBytes` and
`Defs.Task.resultTypeComplete`.

### Statements here

| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| MH01 | `Root::new` | `Root.new_spec`, `_fail` | `{uri.into(), None, None}` (MHR9) | caller code | Specs |
| MH02 | `Root::with_name` | `Root.with_name_spec`, `_fail` | `name := Some(name.into())` (MHR10) | caller code | Specs |
| MH03 | `Root::with_meta` | `Root.with_meta_spec` | `meta := Some(meta)` (MHR10) | none | Specs |
| MH04 | `ListRootsResult::new` | `ListRootsResult.new_spec` | `{roots, None}` | none | Specs |
| MH05 | `ListRootsResult::with_meta` | `ListRootsResult.with_meta_spec` | `meta := Some(meta)` (MHR10) | none | Specs |
| MH06 | `TryFrom<ElicitRequestParamsWire> for ElicitRequestParams` | `ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from_spec` | always `Ok`; `Form`, `LegacyForm` to `FormElicitationParams`, `Url` to `UrlElicitationParams`, fields moved (MHR6) | none | Internal |
| MH07 | `ElicitResult::new` | `ElicitResult.new_spec` | `{action, None, None}` | none | Specs |
| MH08 | `ElicitResult::with_content` | `ElicitResult.with_content_spec` | `content := Some(content)`, whatever the action (MHR7, bug H62) | none | Specs |
| MH09 | `ElicitResult::with_meta` | `ElicitResult.with_meta_spec` | `meta := Some(meta)` (MHR10) | none | Specs |
| MH10 | `Default for ListToolsResult` | `ListToolsResult.Insts.CoreDefaultDefault.default_spec` | `{Some(COMPLETE), None, None, None, None, []}` (MHR4, bug H58, MHR11) | none | Specs |
| MH11 | `ListToolsResult::with_all_items` | `ListToolsResult.with_all_items_spec` | `{Some(COMPLETE), None, None, None, None, items}` (MHR4, bug H58) | none | Internal |
| MH12 | `ListToolsResult::with_ttl_ms` | `ListToolsResult.with_ttl_ms_spec` | `ttl_ms := Some(t)` (MHR10) | none | Specs |
| MH13 | `ListToolsResult::with_cache_scope` | `ListToolsResult.with_cache_scope_spec` | `cache_scope := Some(s)` (MHR10) | none | Specs |
| MH14 | `Default for GetPromptResult` | `GetPromptResult.Insts.CoreDefaultDefault.default_spec` | `{Some(COMPLETE), None, [], None}` (MHR11) | none | Specs |
| MH15 | `GetPromptResult::new` | `GetPromptResult.new_spec` | `{Some(COMPLETE), None, messages, None}` | none | Internal |
| MH16 | `GetPromptResult::with_description` | `GetPromptResult.with_description_spec`, `_fail` | `description := Some(d.into())` (MHR10) | caller code | Specs |
| MH17 | `GetTaskParams::new` | `GetTaskParams.new_spec`, `_fail` | `{None, task_id.into()}` (MHR9) | caller code | Specs |
| MH18 | `UpdateTaskParams::new` | `UpdateTaskParams.new_spec`, `_fail` | `{None, task_id.into(), input_responses}` (MHR8, bug H64, MHR9) | caller code | Specs |
| MH19 | `CancelTaskParams::new` | `CancelTaskParams.new_spec`, `_fail` | `{None, task_id.into()}` (MHR9) | caller code | Specs |
| MH20 | `TaskStatusNotificationParams::new` | `TaskStatusNotificationParams.new_spec` | `{None, task}` | none | Internal |
| MH21 | `TaskStatusNotificationParams::with_meta` | `TaskStatusNotificationParams.with_meta_spec` | `meta := Some(meta)` (MHR10) | none | Specs |
| MH22 | `From<DetailedTask> for TaskStatusNotificationParams` | `TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask.from_spec` | `{None, task}` | none | Specs |
| MH23 | `Default for ListSkillsResult` | `ListSkillsResult.Insts.CoreDefaultDefault.default_spec` | as MH10 (MHR4, bug H58, MHR11) | none | Specs |
| MH24 | `ListSkillsResult::with_all_items` | `ListSkillsResult.with_all_items_spec` | as MH11 (MHR4, bug H58) | none | Internal |
| MH25 | `ListSkillsResult::with_ttl_ms` | `ListSkillsResult.with_ttl_ms_spec` | as MH12 | none | Specs |
| MH26 | `ListSkillsResult::with_cache_scope` | `ListSkillsResult.with_cache_scope_spec` | as MH13 | none | Specs |
| MH27 | `GetSkillRequestParams::new` | `GetSkillRequestParams.new_spec`, `_fail` | `{None, uri.into()}` (MHR9) | caller code | Specs |
| MH28 | `GetSkillRequestParams::with_meta` | `GetSkillRequestParams.with_meta_spec` | `meta := Some(meta)` (MHR10) | none | Specs |
| MH29 | `ReadResourceDirectoryRequestParams::new` | `ReadResourceDirectoryRequestParams.new_spec`, `_fail` | `{None, None, uri.into()}` (MHR9) | caller code | Specs |
| MH30 | `…::with_cursor` | `ReadResourceDirectoryRequestParams.with_cursor_spec`, `_fail` | `cursor := Some(c.into())` (MHR10) | caller code | Specs |
| MH31 | `…::with_meta` | `ReadResourceDirectoryRequestParams.with_meta_spec` | `meta := Some(meta)` (MHR10) | none | Specs |
| MH32 | `ClientRequest::method` | `ClientRequest.method_spec`, `_fail` | the bytes of `clientRequestMethod self`: the literal of a typed variant, the stored string of a custom one (MHR1, bug H63) | (M); `_fail`: (M̄) | Specs |
| MH33 | `ClientResult::empty` (patch 18) | `ClientResult.empty_spec` | `EmptyResult({})` (MHR12) | none | Specs |
| MH34 | `ServerResult::empty` | `ServerResult.empty_spec` | `EmptyResult({})` (MHR12) | none | Specs |
| MH35 | `ServerResult::task_ack` | `ServerResult.task_ack_spec` | `TaskAckResult({COMPLETE, None})` (MHR12) | none | Specs |
| MH36 | `ServerResult::strip_result_type_for_legacy_peer` (patch 21) | `ServerResult.strip_result_type_for_legacy_peer_spec` | `legacyStripped self` (MHR2, MHR14) | none | Specs |
| MH37 | `ServerResult::fill_missing_cache_hints` | `ServerResult.fill_missing_cache_hints_spec` | `hintsFilled self` (MHR3, MHR15) | none | Specs |
| MH38 | `TryInto<CancelledNotification> for ServerNotification` | `ServerNotification.Insts.CoreConvertTryInto…ServerNotification.try_into_spec` | `Ok(t)` for `CancelledNotification(t)`, else `Err(self)` (MHR5) | none | Specs |
| MH39 | `TryInto<CancelledNotification> for ClientNotification` | `ClientNotification.Insts.CoreConvertTryInto…ClientNotification.try_into_spec` | as MH38 (MHR5) | none | Specs |
| MH06 | `LegacyForm` = `Form` | `ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from_legacyForm` | the same computation (MHR6) | none | Internal |
| MH32 | custom request | `ClientRequest.method_customRequest` | the stored string, verbatim, standard names and `""` included (MHR1, bug H63) | (M) | Specs |
| MH36 | discriminator | `ServerResult.strip_result_type_for_legacy_peer_resultTypeField` | `resultTypeField` mapped by `stripComplete` | none | Specs |
| MH36 | other ten variants | `ServerResult.strip_result_type_for_legacy_peer_eq_self_of_resultTypeField_eq_none` | unchanged (MHR2) | none | Specs |
| MH37 | hints | `ServerResult.fill_missing_cache_hints_cacheHints` | `cacheHints` mapped by `fillCacheHints` | none | Specs |
| MH37 | other thirteen variants | `ServerResult.fill_missing_cache_hints_eq_self_of_cacheHints_eq_none` | unchanged | none | Specs |
| MH37 | hints set | `ServerResult.fill_missing_cache_hints_eq_self_of_hints_set` | unchanged, `Public` included (MHR3) | none | Specs |
| MH38 | custom notification | `ServerNotification.Insts.CoreConvertTryInto…ServerNotification.try_into_customNotification` | `Err(self)`, whatever its method (MHR5) | none | Specs |
| MH39 | custom notification | `ClientNotification.Insts.CoreConvertTryInto…ClientNotification.try_into_customNotification` | `Err(self)`, whatever its method (MHR5) | none | Specs |
| MH10 = MH11 | `ListToolsResult::default()` | `ListToolsResult.default_eq_with_all_items` | `= with_all_items(Vec::new())` (MHR11) | none | Internal |
| MH14 = MH15 | `GetPromptResult::default()` | `GetPromptResult.default_eq_new` | `= new(Vec::new())` (MHR11) | none | Internal |
| MH22 = MH20 | `TaskStatusNotificationParams::from(task)` | `TaskStatusNotificationParams.from_eq_new` | `= new(task)` | none | Internal |
| MH23 = MH24 | `ListSkillsResult::default()` | `ListSkillsResult.default_eq_with_all_items` | `= with_all_items(Vec::new())` (MHR11) | none | Internal |
| MH02 ∘ MH02 | `with_name(a).with_name(b)` | `Root.with_name_with_name` | `name := Some(b.into())` | caller code | Specs |
| MH03 ∘ MH03 | `with_meta(a).with_meta(b)` | `Root.with_meta_with_meta` | `meta := Some(b)` | none | Specs |
| MH05 ∘ MH05 | `with_meta(a).with_meta(b)` | `ListRootsResult.with_meta_with_meta` | `meta := Some(b)` | none | Specs |
| MH08 ∘ MH08 | `with_content(a).with_content(b)` | `ElicitResult.with_content_with_content` | `content := Some(b)` | none | Specs |
| MH09 ∘ MH09 | `with_meta(a).with_meta(b)` | `ElicitResult.with_meta_with_meta` | `meta := Some(b)` | none | Specs |
| MH12 ∘ MH12 | `with_ttl_ms(a).with_ttl_ms(b)` | `ListToolsResult.with_ttl_ms_with_ttl_ms` | `ttl_ms := Some(b)` | none | Specs |
| MH13 ∘ MH13 | `with_cache_scope(a).with_cache_scope(b)` | `ListToolsResult.with_cache_scope_with_cache_scope` | `cache_scope := Some(b)` | none | Specs |
| MH16 ∘ MH16 | `with_description(a).with_description(b)` | `GetPromptResult.with_description_with_description` | `description := Some(b.into())` | caller code | Specs |
| MH21 ∘ MH21 | `with_meta(a).with_meta(b)` | `TaskStatusNotificationParams.with_meta_with_meta` | `meta := Some(b)` | none | Specs |
| MH25 ∘ MH25 | `with_ttl_ms(a).with_ttl_ms(b)` | `ListSkillsResult.with_ttl_ms_with_ttl_ms` | `ttl_ms := Some(b)` | none | Specs |
| MH26 ∘ MH26 | `with_cache_scope(a).with_cache_scope(b)` | `ListSkillsResult.with_cache_scope_with_cache_scope` | `cache_scope := Some(b)` | none | Specs |
| MH28 ∘ MH28 | `with_meta(a).with_meta(b)` | `GetSkillRequestParams.with_meta_with_meta` | `meta := Some(b)` | none | Specs |
| MH30 ∘ MH30 | `with_cursor(a).with_cursor(b)` | `ReadResourceDirectoryRequestParams.with_cursor_with_cursor` | `cursor := Some(b.into())` | caller code | Specs |
| MH31 ∘ MH31 | `with_meta(a).with_meta(b)` | `ReadResourceDirectoryRequestParams.with_meta_with_meta` | `meta := Some(b)` | none | Specs |
| MH36 ∘ MH36 | strip twice | `ServerResult.strip_result_type_for_legacy_peer_idem` | `= legacyStripped self` | none | Specs |
| MH37 ∘ MH37 | fill twice | `ServerResult.fill_missing_cache_hints_idem` | `= hintsFilled self` | none | Specs |
| MH36 ∘ MH35 | `task_ack(())`, then strip | `ServerResult.strip_result_type_for_legacy_peer_task_ack` | `TaskAckResult({COMPLETE, None})`, kept (MHR2) | none | Specs |
| MH36 ∘ D02 | `CallToolResult(success(c))`, then strip (doc example, lines 5059–5067) | `ServerResult.strip_result_type_for_legacy_peer_callToolResult_success` | `result_type: None`, the rest as D02 | none | Specs |
| MH37 ∘ RP05 | `ListResourcesResult(default())`, then fill (doc example, lines 5100–5111) | `ServerResult.fill_missing_cache_hints_listResourcesResult_default` | `ttl_ms: Some(0)`, `cache_scope: Some(Private)` | none | Specs |
| MH37 ∘ MH10 | `ListToolsResult(default())`, then fill | `ServerResult.fill_missing_cache_hints_listToolsResult_default` | `ttl_ms: Some(0)`, `cache_scope: Some(Private)` (MHR4, bug H58) | none | Specs |

So 39 targets (39 function statements), 10 failure companions (caller code: MH01, MH02, MH16, MH17,
MH18, MH19, MH27, MH29, MH30, one each, the one conversion; Lean only: MH32, a custom method over
`usize::MAX` bytes), 9 corollaries (MH06 one, MH32 one, MH36 two, MH37 three, MH38 and MH39 one
each) and 24 compositions (4 `Default`/`From` identities, 14 setter replacements, 2
idempotences, 4 with another function): 82 statements, 72 for `Specs` and 10 for `Internal` (MH06
with its corollary, MH11, MH15, MH20, MH24 and the four identities that mention them).

### Placement (top-level rule, computed from the bodies in `Rmcp/Funs.lean`; decisions MHD1–MHD7)

`Rmcp/Funs.lean` with sha256 `06c978d7…` defines MH01–MH09 at lines 12375–12457, MH10–MH13 at
12629–12661, MH14–MH16 at 12804–12826, MH17–MH22 at 12870–12990, MH23–MH26 at 13033–13067, MH27–MH31
at 13110–13190, MH32 at 13200, MH33 at 13273, MH34–MH37 at 13419–13605, MH38 and MH39 at 13749
and 13781. The only calls of a target from another translated body are: MH11
`ListToolsResult::with_all_items` from MH10 (line 12647), MH15 `GetPromptResult::new` from MH14
(line 12821), MH20 `TaskStatusNotificationParams::new` from MH22 (line 12994) and MH24
`ListSkillsResult::with_all_items` from MH23 (line 13053). These four are intermediate:
`formal/proofs/Proofs/Internal/Model.lean`. MH06 is a trait impl whose source type
`ElicitRequestParamsWire` is a private enum (upstream line 3925, no `pub`); outside the module
`model` the impl is not callable (only the derived `Deserialize` of `ElicitRequestParams` reaches
it, `#[serde(try_from = "ElicitRequestParamsWire")]`, line 4016), so by the private-function rule
(precedent Q08/Q09 of `DetailedTaskWire`, lead decision 2026-11-29) MH06 and its corollary are
`Internal`. The other 34 are top-level, `formal/specs/Specs/Model.lean`. Compositions: placed by the
written rule of `formal/CONTRIBUTING.md` ("Spec files": the compositions that mention an
intermediate function are internal; decision MHD9, precedent DD6, the composition
`ContentBlock.as_text_image`), so the four identities `default_eq_with_all_items` (MH10, MH23),
`default_eq_new` (MH14) and `from_eq_new` (MH22) are `Internal`; the other 20 compositions mention
only top-level functions (MH02, MH03, MH05, MH08, MH09, MH12, MH13, MH16, MH21, MH25, MH26, MH28,
MH30, MH31, MH35–MH37, MH10, and the earlier D02 `CallToolResult::success` and RP05 `Default for
ListResourcesResult`, both top-level and called by no MH target) and are `Specs`.

Effect on earlier statements (decisions MHD8 and MHD9a, as OD8, DD6, RPD5): MH35 calls Q14
`TaskAckResult::new` (`Rmcp/Funs.lean` with sha256 `06c978d7…`, line 13426), and MH36 and MH37 call
Q15 `ResultType::is_complete` through their closures (`…strip_result_type_for_legacy_peer.closure…
call_once`, line 13437; `…fill_missing_cache_hints.closure…call_once`, line 13587; reached through
`Option::is_some_and`). Q14 and Q15 become intermediate: their restatements
`Theorems.task.TaskAckResult.new` and `Theorems.model.ResultType.is_complete` move unchanged from
`formal/specs/Specs/Model/Task.lean` to `formal/proofs/Proofs/Internal/Model/Task.lean`, with the
two compositions that mention Q15, `Theorems.task.TaskAckResult.is_complete_result_type_new`
(Q14+Q15) and `Theorems.task.GetTaskResult.is_complete_result_type_new` (Q12+Q15) (decision MHD8;
top-level and internal statements of the Tasks API: 15 and 13, previously 19 and 9). Q13 is already
internal; Q16 `is_task` and Q10+Q16 stay top-level (no MH target calls `is_task`). By the same rule
(decision MHD9a), six signed-off compositions of `formal/specs/Specs/Model.lean` that mention an
intermediate function move unchanged to `formal/proofs/Proofs/Internal/Model.lean`:
`Theorems.model.ListResourcesResult.default_eq_with_all_items`,
`Theorems.model.ListResourceTemplatesResult.default_eq_with_all_items` and
`Theorems.model.ListPromptsResult.default_eq_with_all_items` (they mention the intermediate RP06,
RP10, RP33), `Theorems.model.SubscriptionsListenResult.complete_eq_new` (RP23, RP28),
`Theorems.model.SubscriptionsListenResultMeta.subscription_id_new` (RP24 ∘ RP23; RP23) and
`Theorems.model.DiscoverResult.server_info_with_server_info_of_decode_encode` (I16 ∘ I18; I16). No
other earlier statement moves: a namespace-aware scan of every statement restated in
`formal/specs/Specs/` for a mention of a function whose statement is internal (the
`Proofs/Internal/` spec theorems, plus Q14, Q15, MH11, MH15, MH20, MH24) finds exactly these ten
(the four of MHD8 and the six of MHD9a); and the other functions the MH targets reach are external
models or library functions (`Option::{as_ref, is_some_and, take, get_or_insert}`, `String::as_str`,
the `Default` of `Vec`, `Vec::new`), the `ConstString::as_str` default with the `VALUE`s (not
targets, MHD6), or the caller's `Into` instances; RP05 and D02 appear only in compositions, not
called by MH targets.

Moves (location before the move, from the docstring to the `#print axioms` line; all unchanged
text, no new sign-off; each moved block was checked mechanically, by the statement-identity script,
before and after the move):

| Statement | From (file, lines) | To | Decision |
|---|---|---|---|
| `Theorems.task.TaskAckResult.new` (Q14) | `formal/specs/Specs/Model/Task.lean` 556–570 (row 76) | `formal/proofs/Proofs/Internal/Model/Task.lean` | MHD8 |
| `Theorems.model.ResultType.is_complete` (Q15) | `formal/specs/Specs/Model/Task.lean` 578–592 (row 77) | `formal/proofs/Proofs/Internal/Model/Task.lean` | MHD8 |
| `Theorems.task.GetTaskResult.is_complete_result_type_new` (Q12+Q15) | `formal/specs/Specs/Model/Task.lean` 646–659 (row 81) | `formal/proofs/Proofs/Internal/Model/Task.lean` | MHD8 |
| `Theorems.task.TaskAckResult.is_complete_result_type_new` (Q14+Q15) | `formal/specs/Specs/Model/Task.lean` 661–675 (row 82) | `formal/proofs/Proofs/Internal/Model/Task.lean` | MHD8 |
| `Theorems.model.DiscoverResult.server_info_with_server_info_of_decode_encode` (I16 ∘ I18) | `formal/specs/Specs/Model.lean` 7674–7702 (row 788) | `formal/proofs/Proofs/Internal/Model.lean` | MHD9a |
| `Theorems.model.ListResourcesResult.default_eq_with_all_items` (RP05 = RP06) | `formal/specs/Specs/Model.lean` 8560–8575 (row 1908) | `formal/proofs/Proofs/Internal/Model.lean` | MHD9a |
| `Theorems.model.ListResourceTemplatesResult.default_eq_with_all_items` (RP09 = RP10) | `formal/specs/Specs/Model.lean` 8581–8595 (row 1909) | `formal/proofs/Proofs/Internal/Model.lean` | MHD9a |
| `Theorems.model.ListPromptsResult.default_eq_with_all_items` (RP32 = RP33) | `formal/specs/Specs/Model.lean` 8601–8612 (row 1910) | `formal/proofs/Proofs/Internal/Model.lean` | MHD9a |
| `Theorems.model.SubscriptionsListenResult.complete_eq_new` (RP29 = RP28 ∘ RP23) | `formal/specs/Specs/Model.lean` 8618–8633 (row 1911) | `formal/proofs/Proofs/Internal/Model.lean` | MHD9a |
| `Theorems.model.SubscriptionsListenResultMeta.subscription_id_new` (RP24 ∘ RP23) | `formal/specs/Specs/Model.lean` 8660–8680 (row 1912) | `formal/proofs/Proofs/Internal/Model.lean` | MHD9a |

### What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). MH06, MH38 and MH39 return a Rust `Result`:
MH06 is always `Ok` (its `Err` type `serde_json::Error` is never built); MH38 and MH39 return
`Result<CancelledNotification, Self>`, and both arms are stated. Every postcondition of a function
statement determines the result: a whole-structure equality (constructors, setters, `Default`s,
`empty`, `task_ack`, MH06, MH38, MH39), the UTF-8 bytes of the returned `&str` (MH32, which
determine the `Str`), or the value of a `Defs.ModelRest` function (MH36 `legacyStripped`, MH37
`hintsFilled`). The setters are stated as `{ self with field := … }`, so each pins the stored
argument exactly (no trimming or normalisation), keeps every other field, `meta` included, and
replaces an earlier value of the field (the carry-forward of the translation reviews, MHD7, which
the boundary tests do not check); the fourteen `…_with_…` compositions state the replacement by a
later call explicitly. The failures of the Lean model are the caller's `Into<String>` conversions
(`_fail` companions; a diverging conversion is not stated) and a custom method over `usize::MAX`
UTF-8 bytes in MH32 (`String::as_str`, `fail maximumSizeExceeded`, Lean only). For each function
the premises and its `_fail` companion cover every input on which the caller's conversion
terminates.

### Premises (caller must ensure)

* **caller code** (MH01, MH02, MH16–MH19, MH27, MH29, MH30; the compositions through MH02, MH16,
  MH30): the caller's `into()` returns the string the hypothesis names (as RP04, D08); side
  effects not described. The `_fail` companions take the failing conversion instead (one
  conversion per function, so no order question).
* **(M) custom method fits** (MH32 and its corollary): if `self` is `CustomRequest(c)`, then
  `c.method` has at most `usize::MAX` UTF-8 bytes (`Defs.Skill.UsizeFits`). Exact: the model of
  `String::as_str` fails with `maximumSizeExceeded` exactly above that bound; the typed variants
  return a literal and need nothing. Met by every Rust `String`. **(M̄)** its negation for a
  custom request, in `method_fail`.
* No other premise: `Option::as_ref` (trusted model, `trusted/Rmcp/FunsExternal.lean` line 4469),
  `Option::is_some_and`, `Option::take` (library), the model of
  `Option::get_or_insert` (MHD3), `PartialEq<&str> for Cow<str>` (through Q15), the `Default` of
  `Vec` and `Vec::new`, the `ConstString::as_str` default (returns `VALUE`) never fail.

### External models used

`formal/trusted/Rmcp/FunsExternal.lean`, section "`model.rs` second half (MH01–MH39, translation
patch 21)": `core.option.Option.get_or_insert` (exact, decision MHD3: the payload on `some`, the
argument on `none`, written back as `some`; MH37). `formal/trusted/Rmcp/TypesExternal.lean`,
section "Types of the second half of `model.rs`": the abstract type `model.extension.Extensions`
over `opaque ExtModel.ExtensionsCarrier` (decision MHD2; MH32, MH38, MH39 only borrow or move an
envelope; the statements never inspect an `Extensions`, they compare whole envelopes by Lean
equality). Earlier sections: `Option::as_ref` (line 4469), `String::as_str`/`as_bytes`
(`maximumSizeExceeded` over `usize::MAX` bytes; MH32), `PartialEq<&str> for Cow<str>`
(`alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq`, byte equality; Q15, reached
by MH36, MH37), the `Default` of `Vec` (MH10, MH23). From the Aeneas library: `Option::take`,
`Option::is_some_and`, `Vec::new` (MH14), `toStr` (the `VALUE` literals, MH32). No `opaque`
constant is opened.

### Not covered

Allocation failure; drop glue: of the replaced `MetaObject`/`RequestMetaObject`/
`NotificationMetaObject` or `Value` fields in MH03, MH05, MH08, MH09, MH21, MH28 and MH31 (a deeply
nested `Value` recurses when dropped), of the unused argument of `get_or_insert` (MH37; `u64` and
`CacheScope` have none), and of `Extensions` (stated exception of MHD2; no target drops an
envelope); caller `Into` side effects; the serde (de)serialization of all these types, in particular
the untagged `Deserialize` of `ClientRequest`, `ClientNotification`, `ServerNotification` and
`ServerResult` (`ts_union!`, lines 4875–4876), the `try_from` path of `ElicitRequestParams` (line
4016) with the tagged wire enum and its untagged `LegacyForm` variant (lines 3921–3949), the
`#[serde(default)]` of `elicitation_id` (line 3939), the custom `Deserialize` of
`CustomRequest`/`CustomNotification` (`model/serde_impl.rs` lines 431–450 and 479–498),
`deserialize_ttl_ms`/`deserialize_cache_scope`; the `RequestParamsMeta` impls (MHD4), the
`ts_union!` `From` impls, the `Deref`/`DerefMut` of `TaskStatusNotificationParams` (MHD3); the
`const_string!` marker types, their impls, the `ConstString::as_str` default and the `VALUE`
constants (MHD6; MH32 states their bytes through `clientRequestMethod`); the call sites of MH36 and
MH37 in the server handler (`handler/server.rs` lines 315–321); for MH32, which `&str` is returned
(for a custom request a borrow of `self`'s `method`, for a typed variant a `&'static str`): only its
bytes are stated, not its pointer identity or lifetime; the `#[deprecated]` attributes (SEP-2577:
`Root`, `ListRootsResult`, `CreateMessageResult`) and the `#[non_exhaustive]` attributes.

### Bugs and recorded behaviours (decision MHS2)

Stated exactly by the statements named; signed off 2026-12-05 (decision MHS1). Classified on
2026-12-05 (decision MHS2): MHR7 is bug **H62**, MHR1 is bug **H63** and MHR8 is bug **H64**, all
of low severity, and MHR4 is part of bug **H58** (`formal/docs/FINDINGS.md`, "Bugs found"); MHR2,
MHR3, MHR5, MHR6, MHR9–MHR12, MHR14 and MHR15 are recorded behaviours, not bugs. (The prefix `MHR`
avoids a clash with R…, RPR…, DR…, IR…, OR…, ZR….)

* **MHR1** (bug H63, low severity; `ClientRequest::method` returns a custom request's
  method verbatim): for a typed variant MH32 returns the literal of its marker type, for
  `CustomRequest(c)` the stored `c.method` unchanged (line 4954): any UTF-8, `""`, surrounding
  whitespace, control characters, newlines and standard names (`"tools/call"`) included. As
  `ClientRequest` deserializes untagged (lines 4875–4876; not covered), a request named
  `"tools/call"` whose params do not deserialize as `CallToolRequestParams` becomes `CustomRequest`
  and `method()` still returns `"tools/call"`. Agent safety: a gateway or middleware that authorises
  or logs by `method()` cannot tell the typed request (dispatched to `call_tool`) from the custom
  one (dispatched to `on_custom_request`, `handler/server.rs` lines 254–257); a policy must match on
  the variant. A logger or policy keyed on `method()` is exposed to injection through a custom
  method's control characters and newlines. No SDK code calls `method()` (measured: no call outside
  `model.rs`). Statements MH32, `method_customRequest`. Rust test `mh21_client_request_method`.
* **MHR2** (strip only exactly `"complete"`, on ten variants): MH36 removes the
  discriminator only when its bytes are exactly `"complete"` (borrowed or owned; `"Complete"`,
  `"complete "`, `""`, `"incomplete"`, `"input_required"`, `"task"` and custom values are kept) and
  only on `CompleteResult`, `GetPromptResult`, `ListPromptsResult`, `ListResourcesResult`,
  `ListResourceTemplatesResult`, `ReadResourceResult`, `ListToolsResult`, `CallToolResult`,
  `ListSkillsResult` and `GetSkillResult`. `TaskAckResult`, `GetTaskResult`, `CreateTaskResult`,
  `DiscoverResult`, `SubscriptionsListenResult` and `InputRequiredResult` keep theirs (their
  `result_type` is not optional); a `CustomResult` keeps any `"resultType"` key of its JSON only
  because it falls into the `_ => return` arm (line 5080). (The doc's "custom extension values are
  preserved", lines 5054–5055, refers to custom discriminator values on the ten variants, which
  `stripComplete` keeps.) The doc's reason, "results whose discriminator carries meaning
  (`"input_required"`, `"task"`) are already gated to `2026-07-28`+ sessions" (lines 5052–5054),
  holds in the server handler only for `InputRequiredResult` (version-gated, `handler/server.rs`
  lines 308–313): `CreateTaskResult` (`"task"`, from `tools/call`, lines 235–247) and
  `GetTaskResult`/`TaskAckResult` (`"complete"`, from `tasks/get`, `tasks/update`, `tasks/cancel`,
  lines 258–275) are gated by the tasks capability, not by the protocol version
  (`validate_tasks_capability`, lines 33–50). Agent safety: low, interoperability: a strict legacy
  peer may report a completed `tasks/update` or `tasks/cancel` as failed; no error is read as a
  success. Statements MH36, its two corollaries, `strip_result_type_for_legacy_peer_task_ack`. Rust
  test `mh21_strip_result_type`.
* **MHR3** (fill on seven variants, keep set hints, fill `Private`): MH37 fills
  `ListToolsResult`, `ListPromptsResult`, `ListResourcesResult`, `ListResourceTemplatesResult`,
  `ReadResourceResult`, `ListSkillsResult` and `GetSkillResult` (the doc, lines 5087–5089, names the
  first five), only when the discriminator is absent or exactly `"complete"`; a hint the handler set
  is kept whatever its value (`ttl_ms` `u64::MAX`, `cache_scope` `Public`); a missing scope becomes
  `Private`, although `CacheScope`'s doc (line 1847) says an absent scope means `Public` on the
  wire, so filling changes the meaning of the absent field towards the more conservative value (the
  doc of MH37, lines 5094–5096, says so). Agent safety: favourable (no cross-user sharing is
  introduced); a handler that sets `Public` is trusted. Statements MH37 and its corollaries. Rust
  test `mh21_fill_missing_cache_hints`.
* **MHR4** (bug H58, low severity; the `ListToolsResult`/`ListSkillsResult` constructors
  leave the caching fields absent): MH10, MH11, MH23, MH24 set `ttl_ms` and `cache_scope` (and
  `meta`, `next_cursor`) to `None` and `result_type` to `Some(COMPLETE)`, as RP06 (RPR4, H58),
  although the field docs (`paginated_result!` body, lines 1919–1921, 1928–1930) call them required
  by `2026-07-28`. The server handler compensates through MH37 (lines 315–321), but the SDK's
  `Router` answers `tools/list` itself with `ListToolsResult { tools, ..Default::default() }`
  (`handler/server/router.rs` lines 119–124) and does not call MH37, so a `2026-07-28` peer gets a
  `tools/list` result without `ttlMs`/`cacheScope`, as H58 announces for `tools/list` (decisions
  RPS3, RPS7). Agent safety: as H58 (a client applying the wire default `Public` with a positive
  default TTL may share a per-user tool list across users). Statements MH10, MH11, MH23, MH24,
  `fill_missing_cache_hints_listToolsResult_default`. Rust test `mh21_paginated_results`.
* **MHR5** (only the typed variant converts): MH38 and MH39 return `Ok(t)`
  exactly for `CancelledNotification(t)`, whatever `t` holds (`request_id: None` included), and
  `Err(self)` for every other variant, including a `CustomNotification` whose method is
  `"notifications/cancelled"` (the untagged deserialization puts a cancellation with malformed
  params there; not covered). The SDK uses the conversion only on notifications it sends itself, to
  remember the cancellation (`service.rs` lines 1566–1573); incoming cancellations are read by
  `peer_cancelled_params` (`service/server.rs` lines 47–49), not a target. Agent safety: low (a
  locally built custom cancellation is not recorded as one). Statements MH38, MH39 and their
  corollaries. Rust test `mh21_try_into_cancelled`.
* **MHR6** (the elicitation wire conversion never fails and checks nothing):
  MH06 returns `Ok` for every wire value; `Form` and the mode-less `LegacyForm` both become
  `FormElicitationParams`; `Url` becomes `UrlElicitationParams` with `url` and `elicitation_id`
  moved unchecked (any string; `elicitation_id` is `""` when absent on the wire, line 3939, serde,
  not covered). Agent safety: the SDK does not validate the URL a server asks the user to open
  (scheme, host, `javascript:`); a client host must check it before showing or opening it.
  Statements MH06, `try_from_legacyForm`. Rust test `mh21_elicit_request_params_try_from`.
* **MHR7** (bug H62, low severity; `with_content` ignores the action): MH08 stores `Some(content)`
  for every action, so `ElicitResult::new(Decline).with_content(v)` carries content, against the
  field doc (lines 4081–4083: "The actual data provided by the user, if they accepted the request. …
  Only present when action is Accept."); the type does not keep its documented invariant (compare
  H61). Agent safety: a server or agent that reads `content` without checking `action` could act on
  data from a declined or cancelled elicitation, and a client host that attaches content
  unconditionally sends data the user declined. The SDK's typed `Peer::elicit` checks the action
  before reading content (through `elicit_with_timeout`, `service/server.rs` lines 1179, 1282–1295),
  so declined content reaches only code that reads `ElicitResult` directly; it still crosses the
  wire if a client host attaches it. Statements MH07, MH08, `with_content_with_content`. Rust test
  `mh21_elicit_result`.
* **MHR8** (bug H64, low severity; `UpdateTaskParams::new` does not check the response keys): MH18
  stores `input_responses` unchanged (any map, `{}` included), although the field doc (lines
  4633–4635) says each key MUST correspond to an outstanding `inputRequests` key; the constructor
  has no access to the outstanding requests. Agent safety: the receiving server must reject
  responses to requests it did not make (not covered here). Statement MH18. Rust test
  `mh21_task_params`.
* **MHR9** (identifiers stored unchecked): `Root::new` (MH01), `GetSkillRequestParams::new` (MH27)
  and `ReadResourceDirectoryRequestParams::new` (MH29) accept any string as `uri` (not checked to be
  a URI, `""` included; no `SKILL.md` check in MH27, unlike the server's `get_skill` gate,
  `handler/server.rs` lines 283–289), and MH17–MH19 any task id; each is stored exactly (no
  trimming), every other field `None` (as RPR6; `UpdateTaskParams::new` also stores
  `input_responses` as given, H64). Statements MH01, MH17–MH19, MH27, MH29. Rust tests `mh21_roots`,
  `mh21_task_params`, `mh21_skill_and_directory_params`.
* **MHR10** (setters replace without checks or merge): each `with_*` setter
  replaces its one field with `Some(argument)` and touches no other, a later call replacing an
  earlier value; `with_meta` (MH03, MH05, MH09, MH21, MH28, MH31) replaces a previous meta as a
  whole (no merge of keys), so keys a host set earlier (e.g. `progressToken`) are silently dropped
  (low), and cannot clear it; `with_cursor` (MH30) takes the bare value (`impl Into<Cursor>`),
  unlike RP01 `PaginatedRequestParams::with_cursor` (an `Option`, RPR1); `with_ttl_ms` any `u64`,
  `with_cache_scope` either scope (as RPR5). Statements MH02, MH03, MH05, MH08, MH09, MH12, MH13,
  MH16, MH21, MH25, MH26, MH28, MH30, MH31 and the fourteen `…_with_…` compositions. Rust tests
  `mh21_roots`, `mh21_elicit_result`, `mh21_paginated_results`, `mh21_get_prompt_result`,
  `mh21_task_status_notification_params`, `mh21_skill_and_directory_params`.
* **MHR11** (the `Default`s are not all-`None`): `ListToolsResult::default()`
  and `ListSkillsResult::default()` are `with_all_items(Vec::new())` (`paginated_result!`, lines
  1940–1944) and `GetPromptResult::default()` is `new(Vec::new())` (lines 4559–4563): each carries
  `result_type: Some(COMPLETE)`, not the `None` a derived `Default` would give (as RPR3). Statements
  MH10, MH14, MH23 and the identities. Rust tests `mh21_paginated_results`,
  `mh21_get_prompt_result`.
* **MHR12** (the empty results): `ClientResult::empty(())` and
  `ServerResult::empty(())` are `EmptyResult({})` (the argument is ignored; they serve as
  `.map(ServerResult::empty)` adapters, `handler/server.rs` lines 147, 157); `task_ack(())` is
  `TaskAckResult(TaskAckResult::new())`, with the documented `result_type` `COMPLETE` and no meta
  (Q14; `task.rs` lines 417–429). Bug H25 (the public field accepts other values) is about the type,
  not about this constructor. Statements MH33–MH35. Rust test `mh21_empty_results`.
* **MHR14** (MH36 is idempotent and changes nothing else): applying MH36 twice
  equals applying it once; only the discriminator of the ten variants changes. Statements
  `strip_result_type_for_legacy_peer_idem`, `strip_…_eq_self_of_resultTypeField_eq_none`. Rust test
  `mh21_strip_result_type` (applied twice).
* **MHR15** (non-complete results get no hints): on the seven cacheable variants
  a discriminator other than absent or exactly `"complete"` (e.g. a custom value) leaves missing
  hints missing (lines 5133–5137: "Only complete results are cacheable"); MH37 is idempotent (stated
  in Lean only; `mh21_fill_missing_cache_hints` fills once). Statements MH37,
  `fill_missing_cache_hints_idem`. Rust test `mh21_fill_missing_cache_hints`.

### Rust tests

Patch-02 module `modelrest_boundary_tests` (14 MH tests, expected values from the upstream source at
`7caec76`; decisions MHD1–MHD3, MHD7): `mh21_roots` (MH01–MH05),
`mh21_elicit_request_params_try_from` (MH06), `mh21_elicit_result` (MH07–MH09),
`mh21_paginated_results` (MH10–MH13, MH23–MH26), `mh21_get_prompt_result` (MH14–MH16),
`mh21_task_params` (MH17–MH19), `mh21_task_status_notification_params` (MH20–MH22),
`mh21_skill_and_directory_params` (MH27–MH31), `mh21_client_request_method` (MH32),
`mh21_empty_results` (MH33–MH35), `mh21_strip_result_type` (MH36, hunk T1),
`mh21_fill_missing_cache_hints` (MH37), `mh21_try_into_cancelled` (MH38, MH39),
`mh21_external_models_option` (the model of `Option::get_or_insert`). What they do not check (MHD7):
trimming of string arguments, a setter's effect on fields a later call sets or that are `None`
before and after, and the replacement by a later `with_meta` for MH05, MH09, MH31; the statements
fix all of these. Upstream integration tests `crates/rmcp/tests/test_result_type_wire.rs` (three
call MH36).

### Source lines

Line numbers in the docstrings are upstream `7caec76` unless marked "patched". The patched copy is
`.llbc/work/crates/rmcp/src/model.rs` with patches 01–21 (`patch -p1 -F 0`); its lines are those of
the generated `Source:` comments of `Rmcp/Funs.lean`. A patched line is upstream + 137 for upstream
lines 3833–4324 and 4391–4489 (lines 4325–4390 and 4490–4528 have other offsets, through hunks of
patches 19 and 18; no MH citation falls there), + 145 for lines 4529–5081 (patch 18 adds lines in
`CreateMessageResult`), and + 152 from line 5083 on (hunk T1 replaces line 5082 by eight lines,
patched 5227–5234); measured with `git diff --no-index -U0` of the upstream and the patched copy and
consistent with the `Source:` lines. The targets generated by `paginated_result!` cite its body
(lines 1940–1944 `Default`, 1947–1956 `with_all_items`, 1959–1962 `with_ttl_ms`, 1965–1968
`with_cache_scope`; patched 1958–1962, 1965–1974, 1977–1980, 1983–1986) and their invocation.

| ID | Function | Upstream lines | Patched lines |
|---|---|---|---|
| MH01 | `Root::new` | 3835–3841 | 3972–3978 |
| MH02 | `Root::with_name` | 3844–3847 | 3981–3984 |
| MH03 | `Root::with_meta` | 3850–3853 | 3987–3990 |
| MH04 | `ListRootsResult::new` | 3879–3881 | 4016–4018 |
| MH05 | `ListRootsResult::with_meta` | 3884–3887 | 4021–4024 |
| MH06 | `TryFrom<ElicitRequestParamsWire>::try_from` | 3954–3982 | 4091–4119 |
| MH07 | `ElicitResult::new` | 4094–4100 | 4231–4237 |
| MH08 | `ElicitResult::with_content` | 4103–4106 | 4240–4243 |
| MH09 | `ElicitResult::with_meta` | 4109–4112 | 4246–4249 |
| MH10–MH13 | `ListToolsResult` (invocation) | 4398–4402 | 4535–4539 |
| MH14 | `Default for GetPromptResult` | 4559–4563 | 4704–4708 |
| MH15 | `GetPromptResult::new` | 4567–4574 | 4712–4719 |
| MH16 | `GetPromptResult::with_description` | 4577–4580 | 4722–4725 |
| MH17 | `GetTaskParams::new` | 4602–4607 | 4747–4752 |
| MH18 | `UpdateTaskParams::new` | 4640–4646 | 4785–4791 |
| MH19 | `CancelTaskParams::new` | 4673–4678 | 4818–4823 |
| MH20 | `TaskStatusNotificationParams::new` | 4712–4714 | 4857–4859 |
| MH21 | `TaskStatusNotificationParams::with_meta` | 4716–4719 | 4861–4864 |
| MH22 | `From<DetailedTask> for TaskStatusNotificationParams` | 4722–4726 | 4867–4871 |
| MH23–MH26 | `ListSkillsResult` (invocation) | 4753–4755 | 4898–4900 |
| MH27 | `GetSkillRequestParams::new` | 4771–4776 | 4916–4921 |
| MH28 | `GetSkillRequestParams::with_meta` | 4778–4781 | 4923–4926 |
| MH29 | `ReadResourceDirectoryRequestParams::new` | 4812–4818 | 4957–4963 |
| MH30 | `…::with_cursor` | 4820–4823 | 4965–4968 |
| MH31 | `…::with_meta` | 4825–4828 | 4970–4973 |
| MH32 | `ClientRequest::method` | 4931–4956 | 5076–5101 |
| MH33 | `ClientResult::empty` | 4978–4980 | 5123–5125 |
| MH34 | `ServerResult::empty` | 5037–5039 | 5182–5184 |
| MH35 | `ServerResult::task_ack` | 5043–5045 | 5188–5190 |
| MH36 | `ServerResult::strip_result_type_for_legacy_peer` | 5068–5083 | 5213–5235 (hunk T1: 5227–5234) |
| MH37 | `ServerResult::fill_missing_cache_hints` | 5112–5140 | 5264–5292 |
| MH38 | `TryInto<CancelledNotification> for ServerNotification` | 5145–5154 | 5297–5306 |
| MH39 | `TryInto<CancelledNotification> for ClientNotification` | 5156–5165 | 5308–5317 |
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs.JsonRpc
open Defs.CodecState (IterYields)
open Defs (utf8Bytes)
open Defs.Skill (mapLookup UsizeFits)
open Defs.Meta (versionBytes VersionFits KeysFit Inserted StringAtFits NumberOrStringEncodes
  NumberOrStringDecodes)
open Defs.Sampling
open Defs.ToolCall
open Defs.Task (resultTypeBytes resultTypeComplete)
open Defs.ModelRest (clientRequestMethod stripComplete resultTypeField legacyStripped cacheHints
  fillCacheHints hintsFilled)

/-! ## Initialization and discovery API (I01–I35): `ProtocolVersion` (I03, I04), in source order -/

namespace rmcp.model.ProtocolVersion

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

/-- **Spec theorem for `rmcp::model::ProtocolVersion::known_up_to`** (I04)

The known versions up to `max`, oldest first, as a prefix of `KNOWN_VERSIONS` (the same constants,
borrowed from the static list): the result is the first `n` entries of `KNOWN_VERSIONS`, and their
texts are exactly the known texts `"2024-11-05"`, `"2025-03-26"`, `"2025-06-18"`, `"2025-11-25"`,
`"2026-07-28"` (lines 204–210, oldest first) whose UTF-8 bytes are lexicographically `≤` the bytes
of `max` (upstream lines 263–269: `take_while(version.as_str() <= max.as_str()).count()`, then
`&KNOWN_VERSIONS[..count]`; patched lines 265–284, hunk K1, the same count by a loop). As the list
is strictly ascending in byte order, the `take_while` prefix is this filter. `max` need not be
known; the comparison is of bytes, not dates (`"10000-01-01"` gives `[]`, `"9"` and `"draft"` give
all five; recorded behaviour IR2). Premise: `VersionFits max` (as `as_str`). Placement: top-level,
`Specs` (patch-17, hunk K1). -/
theorem _root_.Theorems.model.ProtocolVersion.known_up_to
    (max : model.ProtocolVersion) (h_fits : VersionFits max) :
    known_up_to max ⦃ (result : Slice model.ProtocolVersion) =>
      result.val = KNOWN_VERSIONS.val.take result.val.length ∧
      result.val.map versionBytes =
        (["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25", "2026-07-28"].filter
          (fun t => decide (utf8Bytes t ≤ versionBytes max))).map utf8Bytes ⦄ :=
  rmcp.model.ProtocolVersion.known_up_to_spec max h_fits

/--
info: 'Theorems.model.ProtocolVersion.known_up_to' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.known_up_to

/-- **I04 failure companion (Lean only)**: an owned `max` of more than `usize::MAX` UTF-8 bytes
makes `known_up_to` fail with `maximumSizeExceeded` (`max.as_str()`, patched line 266, before
any comparison; upstream line 266 evaluates `max.as_str()` inside each comparison, after the
`version.as_str()` of a borrowed constant, which never fails, so the outcome is the same; no Rust
`String` reaches the bound). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ProtocolVersion.known_up_to_fail
    (max : model.ProtocolVersion) (h_fits : ¬ VersionFits max) :
    known_up_to max = fail .maximumSizeExceeded :=
  rmcp.model.ProtocolVersion.known_up_to_fail max h_fits

/--
info: 'Theorems.model.ProtocolVersion.known_up_to_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.known_up_to_fail

end rmcp.model.ProtocolVersion

/-- M01 `into_request`: `Some (request, id)` exactly for the request with that payload and id. -/
theorem Theorems.model.JsonRpcMessage.into_request
    {Req Resp Noti : Type} (self : model.JsonRpcMessage Req Resp Noti) :
    rmcp.model.JsonRpcMessage.into_request self ⦃
      (result : Option (Req × model.NumberOrString)) =>
      match result with
      | some (request, id) => self = Defs.JsonRpc.request request id
      | none => kind self ≠ .request ⦄ :=
  rmcp.model.JsonRpcMessage.into_request_spec self

/--
info: 'Theorems.model.JsonRpcMessage.into_request' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.JsonRpcMessage.into_request

/-- M02 `into_response`: `Some (result, id)` exactly for the response with that result and id. -/
theorem Theorems.model.JsonRpcMessage.into_response
    {Req Resp Noti : Type} (self : model.JsonRpcMessage Req Resp Noti) :
    rmcp.model.JsonRpcMessage.into_response self ⦃
      (result : Option (Resp × model.NumberOrString)) =>
      match result with
      | some (response, id) => self = Defs.JsonRpc.response response id
      | none => kind self ≠ .response ⦄ :=
  rmcp.model.JsonRpcMessage.into_response_spec self

/--
info: 'Theorems.model.JsonRpcMessage.into_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.JsonRpcMessage.into_response

/-- M03 `into_notification`: `Some notification` exactly for the notification with that payload. -/
theorem Theorems.model.JsonRpcMessage.into_notification {Req Resp Noti : Type}
    (self : model.JsonRpcMessage Req Resp Noti) :
    rmcp.model.JsonRpcMessage.into_notification self ⦃ (result : Option Noti) =>
      match result with
      | some notification => self = Defs.JsonRpc.notification notification
      | none => kind self ≠ .notification ⦄ :=
  rmcp.model.JsonRpcMessage.into_notification_spec self

/--
info: 'Theorems.model.JsonRpcMessage.into_notification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.JsonRpcMessage.into_notification

/-- M04 `into_error`: `Some (error, id)` exactly for the error with that data and optional id. -/
theorem Theorems.model.JsonRpcMessage.into_error
    {Req Resp Noti : Type} (self : model.JsonRpcMessage Req Resp Noti) :
    rmcp.model.JsonRpcMessage.into_error self ⦃
      (result : Option (model.ErrorData × Option model.NumberOrString)) =>
      match result with
      | some (error, id) => self = Defs.JsonRpc.error error id
      | none => kind self ≠ .error ⦄ :=
  rmcp.model.JsonRpcMessage.into_error_spec self

/--
info: 'Theorems.model.JsonRpcMessage.into_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.JsonRpcMessage.into_error

/-- M05 `into_result`: `Some (Ok r, Some i)` for a response, `Some (Err e, i)` for an error, `None`
for a request or a notification. -/
theorem Theorems.model.JsonRpcMessage.into_result
    {Req Resp Noti : Type} (self : model.JsonRpcMessage Req Resp Noti) :
    rmcp.model.JsonRpcMessage.into_result self ⦃
      (result : Option (core.result.Result Resp model.ErrorData ×
        Option model.NumberOrString)) =>
      match result with
      | some (.Ok response, some id) => self = Defs.JsonRpc.response response id
      | some (.Ok _, none) => False
      | some (.Err error, id) => self = Defs.JsonRpc.error error id
      | none => kind self = .request ∨ kind self = .notification ⦄ :=
  rmcp.model.JsonRpcMessage.into_result_spec self

/--
info: 'Theorems.model.JsonRpcMessage.into_result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.JsonRpcMessage.into_result

/-! ## Initialization and discovery API (I01–I35): I05–I35, in source order -/

namespace rmcp.model.InitializeRequestParams

/-- **Spec theorem for `rmcp::model::InitializeRequestParams::new`** (I05)

Exactly the struct of upstream lines 1250–1257: `meta` is `None`, `protocol_version` is
`ProtocolVersion::default()`, i.e. `V_2026_07_28` (lines 156–160, 176; a version without the
handshake, IR4, bug H49), and `capabilities` and `client_info` are the
arguments, unchanged. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.InitializeRequestParams.new
    (capabilities : model.capabilities.ClientCapabilities)
    (client_info : model.Implementation) :
    new capabilities client_info ⦃ (result : model.InitializeRequestParams) =>
      result =
        { «meta» := none, protocol_version := model.ProtocolVersion.V_2026_07_28, capabilities,
          client_info } ⦄ :=
  rmcp.model.InitializeRequestParams.new_spec capabilities client_info

/--
info: 'Theorems.model.InitializeRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeRequestParams.new

/-- **Spec theorem for `rmcp::model::InitializeRequestParams::with_protocol_version`** (I06)

`self` with `protocol_version` replaced by the argument, every other field unchanged (upstream
lines 1259–1262). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.InitializeRequestParams.with_protocol_version
    (self : model.InitializeRequestParams)
    (protocol_version : model.ProtocolVersion) :
    with_protocol_version self protocol_version ⦃ (result : model.InitializeRequestParams) =>
      result = { self with protocol_version := protocol_version } ⦄ :=
  rmcp.model.InitializeRequestParams.with_protocol_version_spec self protocol_version

/--
info: 'Theorems.model.InitializeRequestParams.with_protocol_version' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeRequestParams.with_protocol_version

end rmcp.model.InitializeRequestParams

namespace rmcp.model.InitializeResult

/-- **Spec theorem for `rmcp::model::InitializeResult::new`** (I07)

Exactly the struct of upstream lines 1298–1306: `protocol_version` is `ProtocolVersion::default()`,
i.e. `V_2026_07_28` (lines 156–160, 176; IR4, bug H49), `capabilities` the argument,
`server_info` is `Implementation::from_build_env()` (lines 1721–1730), i.e. name `"rmcp"` and
version `"3.10.0"` (the crate name and version of rmcp itself at `7caec76`, not the application's,
IR3, bug H48) with every optional field `None`, and `instructions` and `meta` are
`None`. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.InitializeResult.new
    (capabilities : model.capabilities.ServerCapabilities) :
    new capabilities ⦃ (result : model.InitializeResult) =>
      result =
        { protocol_version := model.ProtocolVersion.V_2026_07_28, capabilities,
          server_info :=
            { «name» := "rmcp", title := none, version := "3.10.0", description := none,
              icons := none, website_url := none },
          instructions := none, «meta» := none } ⦄ :=
  rmcp.model.InitializeResult.new_spec capabilities

/--
info: 'Theorems.model.InitializeResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeResult.new

/-- **Spec theorem for `rmcp::model::InitializeResult::with_instructions`** (I08)

`self` with `instructions := Some(instructions.into())`, every other field unchanged (upstream
lines 1309–1312); an empty string gives `Some("")` (recorded behaviour IR9). Premise: the caller's
conversion returns `instructions_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.InitializeResult.with_instructions {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.InitializeResult) (instructions : T0) (instructions_string : String)
    (h_instructions_into : coreconvertIntoT0StringInst.into instructions = ok instructions_string) :
    with_instructions coreconvertIntoT0StringInst self instructions ⦃
      (result : model.InitializeResult) =>
      result = { self with instructions := some instructions_string } ⦄ :=
  rmcp.model.InitializeResult.with_instructions_spec coreconvertIntoT0StringInst self instructions
    instructions_string h_instructions_into

/--
info: 'Theorems.model.InitializeResult.with_instructions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeResult.with_instructions

/-- **I08 failure companion**: if the caller's conversion fails with `e`, `with_instructions`
fails with `e` (line 1310, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.InitializeResult.with_instructions_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.InitializeResult) (instructions : T0) (e : Error)
    (h_instructions_into : coreconvertIntoT0StringInst.into instructions = fail e) :
    with_instructions coreconvertIntoT0StringInst self instructions = fail e :=
  rmcp.model.InitializeResult.with_instructions_fail coreconvertIntoT0StringInst self instructions e
    h_instructions_into

/--
info: 'Theorems.model.InitializeResult.with_instructions_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeResult.with_instructions_fail

/-- **Spec theorem for `rmcp::model::InitializeResult::with_server_info`** (I09)

`self` with `server_info` replaced by the argument, every other field unchanged (upstream lines
1315–1318). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.InitializeResult.with_server_info (self : model.InitializeResult)
    (server_info : model.Implementation) :
    with_server_info self server_info ⦃ (result : model.InitializeResult) =>
      result = { self with server_info } ⦄ :=
  rmcp.model.InitializeResult.with_server_info_spec self server_info

/--
info: 'Theorems.model.InitializeResult.with_server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeResult.with_server_info

/-- **Spec theorem for `rmcp::model::InitializeResult::with_protocol_version`** (I10)

`self` with `protocol_version` replaced by the argument, every other field unchanged (upstream
lines 1321–1324). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.InitializeResult.with_protocol_version (self : model.InitializeResult)
    (protocol_version : model.ProtocolVersion) :
    with_protocol_version self protocol_version ⦃ (result : model.InitializeResult) =>
      result = { self with protocol_version := protocol_version } ⦄ :=
  rmcp.model.InitializeResult.with_protocol_version_spec self protocol_version

/--
info: 'Theorems.model.InitializeResult.with_protocol_version' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeResult.with_protocol_version

end rmcp.model.InitializeResult

namespace rmcp.model.ServerPeerInfo

/-- **Spec theorem for `rmcp::model::ServerPeerInfo::new`** (I11)

Exactly the struct of upstream lines 1406–1414: `protocol_version` and `capabilities` are the
arguments; `server_info`, `instructions` and `meta` are `None`. No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.ServerPeerInfo.new (protocol_version : model.ProtocolVersion)
    (capabilities : model.capabilities.ServerCapabilities) :
    new protocol_version capabilities ⦃ (result : model.ServerPeerInfo) =>
      result =
        { protocol_version := protocol_version, capabilities, server_info := none,
          instructions := none, «meta» := none } ⦄ :=
  rmcp.model.ServerPeerInfo.new_spec protocol_version capabilities

/--
info: 'Theorems.model.ServerPeerInfo.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerPeerInfo.new

/-- **Spec theorem for `rmcp::model::ServerPeerInfo::with_server_info`** (I12)

`self` with `server_info := Some(server_info)`, every other field unchanged (upstream lines
1417–1420). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerPeerInfo.with_server_info (self : model.ServerPeerInfo)
    (server_info : model.Implementation) :
    with_server_info self server_info ⦃ (result : model.ServerPeerInfo) =>
      result = { self with server_info := some server_info } ⦄ :=
  rmcp.model.ServerPeerInfo.with_server_info_spec self server_info

/--
info: 'Theorems.model.ServerPeerInfo.with_server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerPeerInfo.with_server_info

/-- **Spec theorem for `rmcp::model::ServerPeerInfo::with_instructions`** (I13)

`self` with `instructions := Some(instructions.into())`, every other field unchanged (upstream
lines 1423–1426); an empty string gives `Some("")` (recorded behaviour IR9). Premise: the caller's
conversion returns `instructions_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerPeerInfo.with_instructions {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ServerPeerInfo) (instructions : T0) (instructions_string : String)
    (h_instructions_into : coreconvertIntoT0StringInst.into instructions = ok instructions_string) :
    with_instructions coreconvertIntoT0StringInst self instructions ⦃
      (result : model.ServerPeerInfo) =>
      result = { self with instructions := some instructions_string } ⦄ :=
  rmcp.model.ServerPeerInfo.with_instructions_spec coreconvertIntoT0StringInst self instructions
    instructions_string h_instructions_into

/--
info: 'Theorems.model.ServerPeerInfo.with_instructions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerPeerInfo.with_instructions

/-- **I13 failure companion**: if the caller's conversion fails with `e`, `with_instructions`
fails with `e` (line 1424, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerPeerInfo.with_instructions_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ServerPeerInfo) (instructions : T0) (e : Error)
    (h_instructions_into : coreconvertIntoT0StringInst.into instructions = fail e) :
    with_instructions coreconvertIntoT0StringInst self instructions = fail e :=
  rmcp.model.ServerPeerInfo.with_instructions_fail coreconvertIntoT0StringInst self instructions e
    h_instructions_into

/--
info: 'Theorems.model.ServerPeerInfo.with_instructions_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerPeerInfo.with_instructions_fail

/-- **Spec theorem for `rmcp::model::ServerPeerInfo::from`** (I14, `From<InitializeResult>`)

Every field of the `InitializeResult` moved to the field of the same name, the server info
wrapped in `Some` (upstream lines 1429–1439): `protocol_version`, `capabilities`, `instructions`
and `meta` unchanged, `server_info := Some(result.server_info)`. The Rust parameter is named
`result`; the postcondition's binder is `peer_info`. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerPeerInfo.Insts.CoreConvertFromInitializeResult.from
    (result : model.InitializeResult) :
    Insts.CoreConvertFromInitializeResult.from result ⦃ (peer_info : model.ServerPeerInfo) =>
      peer_info =
        { protocol_version := result.protocol_version, capabilities := result.capabilities,
          server_info := some result.server_info, instructions := result.instructions,
          «meta» := result.meta } ⦄ :=
  rmcp.model.ServerPeerInfo.Insts.CoreConvertFromInitializeResult.from_spec result

/--
info: 'Theorems.model.ServerPeerInfo.Insts.CoreConvertFromInitializeResult.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerPeerInfo.Insts.CoreConvertFromInitializeResult.from

end rmcp.model.ServerPeerInfo

namespace rmcp.model.DiscoverResult

/-- **Spec theorem for `rmcp::model::DiscoverResult::new`** (I15)

Exactly the struct of upstream lines 1510–1520 ("a non-cacheable private discovery result"):
`result_type` is `ResultType::COMPLETE` (the borrowed text `"complete"`), `supported_versions` and
`capabilities` are the arguments, unchanged (duplicates and order kept), `instructions` is `None`,
`ttl_ms` is 0, `cache_scope` is `Private`, `meta` is `None`. No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.DiscoverResult.new
    (supported_versions : alloc.vec.Vec model.ProtocolVersion)
    (capabilities : model.capabilities.ServerCapabilities) :
    new supported_versions capabilities ⦃ (result : model.DiscoverResult) =>
      result =
        { result_type := model.ResultType.COMPLETE, supported_versions, capabilities,
          instructions := none, ttl_ms := 0#u64, cache_scope := .Private, «meta» := none } ⦄ :=
  rmcp.model.DiscoverResult.new_spec supported_versions capabilities

/--
info: 'Theorems.model.DiscoverResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.new

/-- **Spec theorem for `rmcp::model::DiscoverResult::with_server_info`** (I18)

As `set_server_info` on the moved `self` (upstream lines 1533–1536): `self` with `meta := Some(m)`,
every other field unchanged, where `m` is the one-entry map `"io.modelcontextprotocol/serverInfo"` ↦
`ExtModel.encodeImplementation server_info` if `self.meta` is `None`, and otherwise the old map with
that key set to that value (an earlier value replaced, every other key unchanged, sorted if the old
map was; `Inserted`). The encoding is the opaque outcome of `serde_json::to_value` (lines
1502–1506), unopened. `Inserted` determines the entries for a sorted map (every Rust `BTreeMap`);
the entry order of an unsorted map, which exists only in Lean, is not stated. No premise. Placement:
top-level, `Specs` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.with_server_info
    (self : model.DiscoverResult) (server_info : model.Implementation) :
    with_server_info self server_info ⦃ (result : model.DiscoverResult) =>
      ∃ m : model.meta.MetaObject, result = { self with «meta» := some m } ∧
        match self.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo", ExtModel.encodeImplementation server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_info) m ⦄ :=
  rmcp.model.DiscoverResult.with_server_info_spec self server_info

/--
info: 'Theorems.model.DiscoverResult.with_server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.with_server_info

/-- **Spec theorem for `rmcp::model::DiscoverResult::from_server_info`** (I19)

The discovery result built from a server configuration (upstream lines 1539–1561): `result_type`
`COMPLETE`, `supported_versions` the argument, `capabilities` and `instructions` those of
`server_config`, `ttl_ms` 0, `cache_scope` `Private`, and `meta := Some(m)`, where `m` is the
configuration's `meta` with the key `"io.modelcontextprotocol/serverInfo"` set to
`ExtModel.encodeImplementation server_config.server_info` (the one-entry map if the configuration
has no meta; otherwise an earlier value under the key replaced, every other key unchanged, sorted if
the old map was; `Inserted`), through `set_server_info` (lines 1528–1530, 1502–1506; patched through
hunk D2). `server_config.protocol_version` is dropped (the `..` of line 1548; recorded behaviour
IR6). The encoding is the opaque outcome of `serde_json::to_value`, unopened. `Inserted` determines
the entries for a sorted map (every Rust `BTreeMap`); the entry order of an unsorted map, which
exists only in Lean, is not stated. No premise. Placement: top-level, `Specs` (patch-17). -/
theorem _root_.Theorems.model.DiscoverResult.from_server_info
    (supported_versions : alloc.vec.Vec model.ProtocolVersion)
    (server_config : model.InitializeResult) :
    from_server_info supported_versions server_config ⦃ (result : model.DiscoverResult) =>
      ∃ m : model.meta.MetaObject,
        result =
          { result_type := model.ResultType.COMPLETE, supported_versions,
            capabilities := server_config.capabilities,
            instructions := server_config.instructions, ttl_ms := 0#u64,
            cache_scope := .Private, «meta» := some m } ∧
        match server_config.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo",
              ExtModel.encodeImplementation server_config.server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_config.server_info) m ⦄ :=
  rmcp.model.DiscoverResult.from_server_info_spec supported_versions server_config

/--
info: 'Theorems.model.DiscoverResult.from_server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.from_server_info

/-- **Spec theorem for `rmcp::model::DiscoverResult::with_ttl_ms`** (I20)

`self` with `ttl_ms` replaced by the argument (any `u64`, also `u64::MAX`), every other field
unchanged (upstream lines 1564–1567). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.DiscoverResult.with_ttl_ms
    (self : model.DiscoverResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.DiscoverResult) =>
      result = { self with ttl_ms } ⦄ :=
  rmcp.model.DiscoverResult.with_ttl_ms_spec self ttl_ms

/--
info: 'Theorems.model.DiscoverResult.with_ttl_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.with_ttl_ms

/-- **Spec theorem for `rmcp::model::DiscoverResult::with_cache_scope`** (I21)

`self` with `cache_scope` replaced by the argument, every other field unchanged (upstream lines
1570–1573). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.DiscoverResult.with_cache_scope
    (self : model.DiscoverResult) (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.DiscoverResult) =>
      result = { self with cache_scope } ⦄ :=
  rmcp.model.DiscoverResult.with_cache_scope_spec self cache_scope

/--
info: 'Theorems.model.DiscoverResult.with_cache_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.DiscoverResult.with_cache_scope

end rmcp.model.DiscoverResult

namespace rmcp.model.ServerPeerInfo

/-- **Spec theorem for `rmcp::model::ServerPeerInfo::from_discover_result`** (I22)

The peer information of a discovery result (upstream lines 1576–1588): `protocol_version` is the
argument, unchecked against `result.supported_versions` (recorded behaviour IR7); `capabilities`,
`instructions` and `meta` are those of `result` (the whole meta, also the server-information key);
`server_info` is `result.server_info()`: `None` if `result.meta` is `None` or has no key
`"io.modelcontextprotocol/serverInfo"`, else the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (lines 1523–1525,
1497–1500; patched through hunk D1; an undecodable value also gives `None`, IR5).
`supported_versions`, `ttl_ms`, `cache_scope` and `result_type` are dropped. The Rust parameter is
named `result`; the postcondition's binder is `peer_info`. Premise (K), reached keys fit, on
`result.meta = Some(m)` only: every key of `m` that the lookup borrows before the first key equal to
`"io.modelcontextprotocol/serverInfo"` has at most `usize::MAX` UTF-8 bytes (the model of
`Map::get`, `ExtModel.HashMap.find`, borrows each key as `&str` in entry order until one has the
bytes of the literal; the `Borrow<str>` model of `String` fails above `Usize.max` bytes). It is
exactly the success condition; `from_discover_result_fail` is the other case, and
`from_discover_result_spec_of_keys_fit` restates this under "every key fits". The `takeWhile` order
is the entry-list order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where
`Map::get` is a `BTreeMap` search); the premise is a Lean-only size condition, met by every Rust map
(no Rust `String` exceeds `usize::MAX` bytes). Placement: top-level, `Specs` (patch-17). -/
theorem _root_.Theorems.model.ServerPeerInfo.from_discover_result
    (protocol_version : model.ProtocolVersion)
    (result : model.DiscoverResult)
    (h_keys : ∀ m, result.meta = some m →
      ∀ e ∈ m.entries.takeWhile
        (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), UsizeFits e.1) :
    from_discover_result protocol_version result ⦃ (peer_info : model.ServerPeerInfo) =>
      peer_info =
        { protocol_version := protocol_version, capabilities := result.capabilities,
          server_info :=
            (result.meta.bind fun m => mapLookup m "io.modelcontextprotocol/serverInfo").bind
              ExtModel.decodeImplementationOwned,
          instructions := result.instructions, «meta» := result.meta } ⦄ :=
  rmcp.model.ServerPeerInfo.from_discover_result_spec protocol_version result h_keys

/--
info: 'Theorems.model.ServerPeerInfo.from_discover_result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerPeerInfo.from_discover_result

/-- **I22 failure companion (Lean only)**: if `result.meta` is `Some(m)` and a key of `m` that the
lookup borrows before the first key equal to `"io.modelcontextprotocol/serverInfo"` has more than
`usize::MAX` UTF-8 bytes, `from_discover_result` fails with `maximumSizeExceeded` (in
`result.server_info()`, upstream line 1579, the only fallible step; lines 1523–1525, 1497–1500).
With `from_discover_result_spec` this covers every input. The `takeWhile` order is the entry-list
order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where `Map::get` is a
`BTreeMap` search); the premise is a Lean-only size condition, met by every Rust map (no Rust
`String` exceeds `usize::MAX` bytes). Placement: top-level, `Specs` (patch-17). -/
theorem _root_.Theorems.model.ServerPeerInfo.from_discover_result_fail
    (protocol_version : model.ProtocolVersion)
    (result : model.DiscoverResult) (m : model.meta.MetaObject) (h_meta : result.meta = some m)
    (h_big : ∃ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), ¬ UsizeFits e.1) :
    from_discover_result protocol_version result = fail .maximumSizeExceeded :=
  rmcp.model.ServerPeerInfo.from_discover_result_fail protocol_version result m h_meta h_big

/--
info: 'Theorems.model.ServerPeerInfo.from_discover_result_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerPeerInfo.from_discover_result_fail

/-- **I22 under "every key fits"**: when the meta of `result`, if present, has every key of at
most `usize::MAX` UTF-8 bytes (`KeysFit`, met by every Rust map), `from_discover_result` returns
the struct with `protocol_version` the argument (unchecked against `result.supported_versions`,
recorded behaviour IR7), `capabilities`, `instructions` and `meta` those of `result` (the whole
meta, also the server-information key), and `server_info` equal to `None` if `result.meta` is
`None` or has no key `"io.modelcontextprotocol/serverInfo"`, else the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (an undecodable value
also gives `None`, IR5); `supported_versions`, `ttl_ms`, `cache_scope` and `result_type` are
dropped (upstream lines 1576–1588, 1523–1525, 1497–1500; patched through hunk D1). The Rust
parameter is named `result`; the postcondition's binder is `peer_info`. A corollary of
`from_discover_result_spec`: the premise implies its premise (the `takeWhile` entries are entries
of the map). Placement: top-level, `Specs` (patch-17). -/
theorem _root_.Theorems.model.ServerPeerInfo.from_discover_result_of_keys_fit
    (protocol_version : model.ProtocolVersion)
    (result : model.DiscoverResult) (h_keys : ∀ m, result.meta = some m → KeysFit m) :
    from_discover_result protocol_version result ⦃ (peer_info : model.ServerPeerInfo) =>
      peer_info =
        { protocol_version := protocol_version, capabilities := result.capabilities,
          server_info :=
            (result.meta.bind fun m => mapLookup m "io.modelcontextprotocol/serverInfo").bind
              ExtModel.decodeImplementationOwned,
          instructions := result.instructions, «meta» := result.meta } ⦄ :=
  rmcp.model.ServerPeerInfo.from_discover_result_spec_of_keys_fit protocol_version result h_keys

/--
info: 'Theorems.model.ServerPeerInfo.from_discover_result_of_keys_fit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerPeerInfo.from_discover_result_of_keys_fit

end rmcp.model.ServerPeerInfo

namespace rmcp.model.InitializeResult

/-- **Spec theorem for `rmcp::model::InitializeResult::default`** (I23, `Default`)

Exactly the struct of upstream lines 1592–1600: `protocol_version` `V_2026_07_28`
(`ProtocolVersion::default()`, IR4, bug H49), `capabilities` the derived
`ServerCapabilities::default()` (every field `None`; `capabilities.rs`), `server_info`
`Implementation::from_build_env()`, i.e. name `"rmcp"`, version `"3.10.0"`, every optional field
`None` (IR3, bug H48), `instructions` and `meta` `None`. No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.InitializeResult.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.InitializeResult) =>
      result =
        { protocol_version := model.ProtocolVersion.V_2026_07_28,
          capabilities :=
            { experimental := none, extensions := none, logging := none, completions := none,
              prompts := none, resources := none, tools := none },
          server_info :=
            { «name» := "rmcp", title := none, version := "3.10.0", description := none,
              icons := none, website_url := none },
          instructions := none, «meta» := none } ⦄ :=
  rmcp.model.InitializeResult.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.InitializeResult.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeResult.Insts.CoreDefaultDefault.default

end rmcp.model.InitializeResult

namespace rmcp.model.InitializeRequestParams

/-- **Spec theorem for `rmcp::model::InitializeRequestParams::default`** (I24, `Default`)

Exactly the struct of upstream lines 1605–1612: `meta` `None`, `protocol_version` `V_2026_07_28`
(`ProtocolVersion::default()`, IR4, bug H49), `capabilities` the derived
`ClientCapabilities::default()` (every field `None`; `capabilities.rs`), `client_info`
`Implementation::from_build_env()`, i.e. name `"rmcp"`, version `"3.10.0"`, every optional field
`None` (IR3, bug H48). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.InitializeRequestParams.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.InitializeRequestParams) =>
      result =
        { «meta» := none, protocol_version := model.ProtocolVersion.V_2026_07_28,
          capabilities :=
            { experimental := none, extensions := none, roots := none, sampling := none,
              elicitation := none },
          client_info :=
            { «name» := "rmcp", title := none, version := "3.10.0", description := none,
              icons := none, website_url := none } } ⦄ :=
  rmcp.model.InitializeRequestParams.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.InitializeRequestParams.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeRequestParams.Insts.CoreDefaultDefault.default

end rmcp.model.InitializeRequestParams

namespace rmcp.model.Icon

/-- **Spec theorem for `rmcp::model::Icon::new`** (I25)

Exactly the struct of upstream lines 1657–1664: `src` is the result of the caller's conversion
(not checked to be a URI, recorded behaviour IR9); `mime_type`, `sizes` and `theme` are `None`.
Premise: the caller's conversion returns `src_string` (caller code). Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.Icon.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (src : T0) (src_string : String)
    (h_src_into : coreconvertIntoT0StringInst.into src = ok src_string) :
    new coreconvertIntoT0StringInst src ⦃ (result : model.Icon) =>
      result = { src := src_string, mime_type := none, sizes := none, theme := none } ⦄ :=
  rmcp.model.Icon.new_spec coreconvertIntoT0StringInst src src_string h_src_into

/--
info: 'Theorems.model.Icon.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Icon.new

/-- **I25 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 1659, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Icon.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (src : T0) (e : Error) (h_src_into : coreconvertIntoT0StringInst.into src = fail e) :
    new coreconvertIntoT0StringInst src = fail e :=
  rmcp.model.Icon.new_fail coreconvertIntoT0StringInst src e h_src_into

/--
info: 'Theorems.model.Icon.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Icon.new_fail

/-- **Spec theorem for `rmcp::model::Icon::with_mime_type`** (I26)

`self` with `mime_type := Some(mime_type.into())`, every other field unchanged (upstream lines
1667–1670; not checked to be a MIME type, IR9). Premise: the caller's conversion returns
`mime_type_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Icon.with_mime_type {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Icon) (mime_type : T0) (mime_type_string : String)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = ok mime_type_string) :
    with_mime_type coreconvertIntoT0StringInst self mime_type ⦃ (result : model.Icon) =>
      result = { self with mime_type := some mime_type_string } ⦄ :=
  rmcp.model.Icon.with_mime_type_spec coreconvertIntoT0StringInst self mime_type mime_type_string
    h_mime_type_into

/--
info: 'Theorems.model.Icon.with_mime_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Icon.with_mime_type

/-- **I26 failure companion**: if the caller's conversion fails with `e`, `with_mime_type` fails
with `e` (line 1668, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Icon.with_mime_type_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Icon) (mime_type : T0) (e : Error)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = fail e) :
    with_mime_type coreconvertIntoT0StringInst self mime_type = fail e :=
  rmcp.model.Icon.with_mime_type_fail coreconvertIntoT0StringInst self mime_type e h_mime_type_into

/--
info: 'Theorems.model.Icon.with_mime_type_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Icon.with_mime_type_fail

/-- **Spec theorem for `rmcp::model::Icon::with_sizes`** (I27)

`self` with `sizes := Some(sizes)`, every other field unchanged (upstream lines 1673–1676); an
empty vector gives `Some(vec![])`, and the strings are not checked against the `WxH`/`"any"` form
of the field doc (line 1646; recorded behaviour IR9). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Icon.with_sizes (self : model.Icon) (sizes : alloc.vec.Vec String) :
    with_sizes self sizes ⦃ (result : model.Icon) =>
      result = { self with sizes := some sizes } ⦄ :=
  rmcp.model.Icon.with_sizes_spec self sizes

/--
info: 'Theorems.model.Icon.with_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Icon.with_sizes

/-- **Spec theorem for `rmcp::model::Icon::with_theme`** (I28)

`self` with `theme := Some(theme)`, every other field unchanged (upstream lines 1679–1682). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Icon.with_theme (self : model.Icon) (theme : model.IconTheme) :
    with_theme self theme ⦃ (result : model.Icon) =>
      result = { self with theme := some theme } ⦄ :=
  rmcp.model.Icon.with_theme_spec self theme

/--
info: 'Theorems.model.Icon.with_theme' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Icon.with_theme

end rmcp.model.Icon

namespace rmcp.model.Implementation

/-- **Spec theorem for `rmcp::model::Implementation::default`** (I29, `Default`)

`Self::from_build_env()` (upstream lines 1702–1706; lines 1721–1730): name `"rmcp"` and version
`"3.10.0"`, the crate name and version of rmcp itself at `7caec76` (`env!("CARGO_CRATE_NAME")`,
`env!("CARGO_PKG_VERSION")`, expanded when rmcp is compiled, not the application's; IR3,
bug H48), every optional field `None`. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Implementation.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.Implementation) =>
      result =
        { «name» := "rmcp", title := none, version := "3.10.0", description := none,
          icons := none, website_url := none } ⦄ :=
  rmcp.model.Implementation.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.Implementation.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::Implementation::new`** (I30)

Exactly the struct of upstream lines 1710–1719: `name` and `version` are the results of the
caller's two conversions (evaluated in this order, lines 1712, 1714); `title`, `description`,
`icons` and `website_url` are `None`. Premise: the caller's conversions return `name_string` and
`version_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Implementation.new
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (version : T1)
    (name_string version_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_version_into : coreconvertIntoT1StringInst.into version = ok version_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» version ⦃
      (result : model.Implementation) =>
      result =
        { «name» := name_string, title := none, version := version_string, description := none,
          icons := none, website_url := none } ⦄ :=
  rmcp.model.Implementation.new_spec coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name»
    version name_string version_string h_name_into h_version_into

/--
info: 'Theorems.model.Implementation.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.new

/-- **I30 failure companion (`name`)**: if the conversion of `name` fails with `e`, `new` fails
with `e` (line 1712 is evaluated first; `version` is not converted). Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.Implementation.new_fail_name
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (version : T1)
    (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» version = fail e :=
  rmcp.model.Implementation.new_fail_name coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    «name» version e h_name_into

/--
info: 'Theorems.model.Implementation.new_fail_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.new_fail_name

/-- **I30 failure companion (`version`)**: if `name` converts and the conversion of `version`
fails with `e`, `new` fails with `e` (line 1714 after line 1712). Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.Implementation.new_fail_version {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (version : T1)
    (name_string : String) (e : Error)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_version_into : coreconvertIntoT1StringInst.into version = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» version = fail e :=
  rmcp.model.Implementation.new_fail_version coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    «name» version name_string e h_name_into h_version_into

/--
info: 'Theorems.model.Implementation.new_fail_version' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.new_fail_version

/-- **Spec theorem for `rmcp::model::Implementation::with_title`** (I32)

`self` with `title := Some(title.into())`, every other field unchanged (upstream lines
1733–1736). Premise: the caller's conversion returns `title_string` (caller code). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.Implementation.with_title
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃ (result : model.Implementation) =>
      result = { self with title := some title_string } ⦄ :=
  rmcp.model.Implementation.with_title_spec coreconvertIntoT0StringInst self title title_string
    h_title_into

/--
info: 'Theorems.model.Implementation.with_title' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.with_title

/-- **I32 failure companion**: if the caller's conversion fails with `e`, `with_title` fails with
`e` (line 1734, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Implementation.with_title_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e :=
  rmcp.model.Implementation.with_title_fail coreconvertIntoT0StringInst self title e h_title_into

/--
info: 'Theorems.model.Implementation.with_title_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.with_title_fail

/-- **Spec theorem for `rmcp::model::Implementation::with_description`** (I33)

`self` with `description := Some(description.into())`, every other field unchanged (upstream
lines 1739–1742). Premise: the caller's conversion returns `description_string` (caller code).
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Implementation.with_description {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (description : T0) (description_string : String)
    (h_description_into : coreconvertIntoT0StringInst.into description = ok description_string) :
    with_description coreconvertIntoT0StringInst self description ⦃
      (result : model.Implementation) =>
      result = { self with description := some description_string } ⦄ :=
  rmcp.model.Implementation.with_description_spec coreconvertIntoT0StringInst self description
    description_string h_description_into

/--
info: 'Theorems.model.Implementation.with_description' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.with_description

/-- **I33 failure companion**: if the caller's conversion fails with `e`, `with_description`
fails with `e` (line 1740, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Implementation.with_description_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (description : T0) (e : Error)
    (h_description_into : coreconvertIntoT0StringInst.into description = fail e) :
    with_description coreconvertIntoT0StringInst self description = fail e :=
  rmcp.model.Implementation.with_description_fail coreconvertIntoT0StringInst self description e
    h_description_into

/--
info: 'Theorems.model.Implementation.with_description_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.with_description_fail

/-- **Spec theorem for `rmcp::model::Implementation::with_icons`** (I34)

`self` with `icons := Some(icons)`, every other field unchanged (upstream lines 1745–1748); an
empty vector gives `Some(vec![])`. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Implementation.with_icons
    (self : model.Implementation) (icons : alloc.vec.Vec model.Icon) :
    with_icons self icons ⦃ (result : model.Implementation) =>
      result = { self with icons := some icons } ⦄ :=
  rmcp.model.Implementation.with_icons_spec self icons

/--
info: 'Theorems.model.Implementation.with_icons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.with_icons

/-- **Spec theorem for `rmcp::model::Implementation::with_website_url`** (I35)

`self` with `website_url := Some(website_url.into())`, every other field unchanged (upstream lines
1751–1754; not checked to be a URL, recorded behaviour IR9). Premise: the caller's conversion
returns `website_url_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Implementation.with_website_url {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (website_url : T0) (website_url_string : String)
    (h_website_url_into : coreconvertIntoT0StringInst.into website_url = ok website_url_string) :
    with_website_url coreconvertIntoT0StringInst self website_url ⦃
      (result : model.Implementation) =>
      result = { self with website_url := some website_url_string } ⦄ :=
  rmcp.model.Implementation.with_website_url_spec coreconvertIntoT0StringInst self website_url
    website_url_string h_website_url_into

/--
info: 'Theorems.model.Implementation.with_website_url' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.with_website_url

/-- **I35 failure companion**: if the caller's conversion fails with `e`, `with_website_url`
fails with `e` (line 1752, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Implementation.with_website_url_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (website_url : T0) (e : Error)
    (h_website_url_into : coreconvertIntoT0StringInst.into website_url = fail e) :
    with_website_url coreconvertIntoT0StringInst self website_url = fail e :=
  rmcp.model.Implementation.with_website_url_fail coreconvertIntoT0StringInst self website_url e
    h_website_url_into

/--
info: 'Theorems.model.Implementation.with_website_url_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Implementation.with_website_url_fail

end rmcp.model.Implementation

/-! ## Request/notification parameter builders (RP01–RP43): RP01–RP22, in source order -/

namespace rmcp.model.PaginatedRequestParams

/-- **Spec theorem for `rmcp::model::PaginatedRequestParams::with_cursor`** (RP01)

`self` with `cursor := cursor`, `meta` unchanged (upstream lines 1770–1773; patched 1788–1791):
`None` clears a previous cursor, `Some(c)` replaces it, any text (RPR1). No premise (the argument
is an `Option<String>`, no conversion). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.PaginatedRequestParams.with_cursor
    (self : model.PaginatedRequestParams) (cursor : Option String) :
    with_cursor self cursor ⦃ (result : model.PaginatedRequestParams) =>
      result = { self with cursor } ⦄ :=
  rmcp.model.PaginatedRequestParams.with_cursor_spec self cursor

/--
info: 'Theorems.model.PaginatedRequestParams.with_cursor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.PaginatedRequestParams.with_cursor

end rmcp.model.PaginatedRequestParams

namespace rmcp.model.ProgressNotificationParam

/-- **Spec theorem for `rmcp::model::ProgressNotificationParam::new`** (RP02)

Exactly the struct of upstream lines 1818–1826 (patched 1836–1844): `progress_token` and
`progress` the arguments (the `f64` moved, not inspected: `F64` is abstract, decision XD3; no
check of sign, finiteness or monotonicity, RPR2), `total`, `message` and `meta` `None`. No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ProgressNotificationParam.new (progress_token : model.ProgressToken)
    (progress : F64) :
    new progress_token progress ⦃ (result : model.ProgressNotificationParam) =>
      result =
        { progress_token, progress, total := none, message := none, «meta» := none } ⦄ :=
  rmcp.model.ProgressNotificationParam.new_spec progress_token progress

/--
info: 'Theorems.model.ProgressNotificationParam.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProgressNotificationParam.new

/-- **Spec theorem for `rmcp::model::ProgressNotificationParam::with_total`** (RP03)

`self` with `total := Some(total)`, every other field unchanged (upstream lines 1829–1832; patched
1847–1850; the `f64` moved, not inspected, decision XD3; not compared with `progress`, RPR2;
replaces a previous total, RPR5). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ProgressNotificationParam.with_total
    (self : model.ProgressNotificationParam) (total : F64) :
    with_total self total ⦃ (result : model.ProgressNotificationParam) =>
      result = { self with total := some total } ⦄ :=
  rmcp.model.ProgressNotificationParam.with_total_spec self total

/--
info: 'Theorems.model.ProgressNotificationParam.with_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProgressNotificationParam.with_total

/-- **Spec theorem for `rmcp::model::ProgressNotificationParam::with_message`** (RP04)

`self` with `message := Some(message.into())`, every other field unchanged (upstream lines
1835–1838; patched 1853–1856; any text, replaces a previous message, RPR5). Premise: the caller's
conversion returns `message_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ProgressNotificationParam.with_message {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ProgressNotificationParam) (message : T0) (message_string : String)
    (h_message_into : coreconvertIntoT0StringInst.into message = ok message_string) :
    with_message coreconvertIntoT0StringInst self message ⦃
      (result : model.ProgressNotificationParam) =>
      result = { self with message := some message_string } ⦄ :=
  rmcp.model.ProgressNotificationParam.with_message_spec coreconvertIntoT0StringInst self message
    message_string h_message_into

/--
info: 'Theorems.model.ProgressNotificationParam.with_message' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProgressNotificationParam.with_message

/-- **RP04 failure companion**: if the caller's conversion fails with `e`, `with_message` fails
with `e` (line 1836, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ProgressNotificationParam.with_message_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ProgressNotificationParam) (message : T0) (e : Error)
    (h_message_into : coreconvertIntoT0StringInst.into message = fail e) :
    with_message coreconvertIntoT0StringInst self message = fail e :=
  rmcp.model.ProgressNotificationParam.with_message_fail coreconvertIntoT0StringInst self message e
    h_message_into

/--
info: 'Theorems.model.ProgressNotificationParam.with_message_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProgressNotificationParam.with_message_fail

end rmcp.model.ProgressNotificationParam

namespace rmcp.model.ListResourcesResult

/-- **Spec theorem for `rmcp::model::ListResourcesResult::default`** (RP05, `Default`)

The hand-written `Default` of the `paginated_result!` body, upstream lines 1940–1944
(`Self::with_all_items(Default::default())`; expansion at lines 1982–1984; patched 1958–1962):
`result_type` `Some(ResultType::COMPLETE)` (not `None`, RPR3), `meta`, `next_cursor`, `ttl_ms`
and `cache_scope` `None` (RPR4, bug H58), `resources` empty (`Vec::new()`). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.ListResourcesResult.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ListResourcesResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none,
          resources := alloc.vec.Vec.new model.resource.Resource } ⦄ :=
  rmcp.model.ListResourcesResult.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.ListResourcesResult.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListResourcesResult.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::ListResourcesResult::with_ttl_ms`** (RP07)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (`paginated_result!` body,
upstream lines 1959–1962; expansion at lines 1982–1984; patched 1977–1980; any `u64`, `0` included;
replaces a previous value, RPR5). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListResourcesResult.with_ttl_ms (self : model.ListResourcesResult)
    (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ListResourcesResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ :=
  rmcp.model.ListResourcesResult.with_ttl_ms_spec self ttl_ms

/--
info: 'Theorems.model.ListResourcesResult.with_ttl_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListResourcesResult.with_ttl_ms

/-- **Spec theorem for `rmcp::model::ListResourcesResult::with_cache_scope`** (RP08)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (`paginated_result!`
body, upstream lines 1965–1968; expansion at lines 1982–1984; patched 1983–1986; replaces a previous
value, RPR5). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListResourcesResult.with_cache_scope
    (self : model.ListResourcesResult) (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ListResourcesResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ :=
  rmcp.model.ListResourcesResult.with_cache_scope_spec self cache_scope

/--
info: 'Theorems.model.ListResourcesResult.with_cache_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListResourcesResult.with_cache_scope

end rmcp.model.ListResourcesResult

namespace rmcp.model.ListResourceTemplatesResult

/-- **Spec theorem for `rmcp::model::ListResourceTemplatesResult::default`** (RP09, `Default`)

The hand-written `Default` of the `paginated_result!` body, upstream lines 1940–1944
(`Self::with_all_items(Default::default())`; expansion at lines 1991–1993; patched 1958–1962):
`result_type` `Some(ResultType::COMPLETE)` (not `None`, RPR3), `meta`, `next_cursor`, `ttl_ms`
and `cache_scope` `None` (RPR4, bug H58), `resource_templates` empty (`Vec::new()`). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListResourceTemplatesResult.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ListResourceTemplatesResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none,
          resource_templates := alloc.vec.Vec.new model.resource.ResourceTemplate } ⦄ :=
  rmcp.model.ListResourceTemplatesResult.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.ListResourceTemplatesResult.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListResourceTemplatesResult.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::ListResourceTemplatesResult::with_ttl_ms`** (RP11)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (`paginated_result!` body,
upstream lines 1959–1962; expansion at lines 1991–1993; patched 1977–1980; RPR5). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListResourceTemplatesResult.with_ttl_ms
    (self : model.ListResourceTemplatesResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ListResourceTemplatesResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ :=
  rmcp.model.ListResourceTemplatesResult.with_ttl_ms_spec self ttl_ms

/--
info: 'Theorems.model.ListResourceTemplatesResult.with_ttl_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListResourceTemplatesResult.with_ttl_ms

/-- **Spec theorem for `rmcp::model::ListResourceTemplatesResult::with_cache_scope`** (RP12)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (`paginated_result!`
body, upstream lines 1965–1968; expansion at lines 1991–1993; patched 1983–1986; RPR5). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListResourceTemplatesResult.with_cache_scope
    (self : model.ListResourceTemplatesResult)
    (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ListResourceTemplatesResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ :=
  rmcp.model.ListResourceTemplatesResult.with_cache_scope_spec self cache_scope

/--
info: 'Theorems.model.ListResourceTemplatesResult.with_cache_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListResourceTemplatesResult.with_cache_scope

end rmcp.model.ListResourceTemplatesResult

namespace rmcp.model.ReadResourceRequestParams

/-- **Spec theorem for `rmcp::model::ReadResourceRequestParams::new`** (RP13)

Exactly the struct of upstream lines 2018–2025 (patched 2036–2043): `uri` the result of the
caller's `Into<String>` conversion (line 2021; any text, not checked to be a URI, RPR6), `meta`,
`input_responses` and `request_state` `None`. Premise: the caller's conversion returns
`uri_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceRequestParams.new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.ReadResourceRequestParams) =>
      result =
        { «meta» := none, uri := uri_string, input_responses := none,
          request_state := none } ⦄ :=
  rmcp.model.ReadResourceRequestParams.new_spec coreconvertIntoT0StringInst uri uri_string
    h_uri_into

/--
info: 'Theorems.model.ReadResourceRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceRequestParams.new

/-- **RP13 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 2021, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceRequestParams.new_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e :=
  rmcp.model.ReadResourceRequestParams.new_fail coreconvertIntoT0StringInst uri e h_uri_into

/--
info: 'Theorems.model.ReadResourceRequestParams.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceRequestParams.new_fail

/-- **Spec theorem for `rmcp::model::ReadResourceRequestParams::with_meta`** (RP14)

`self` with `meta := Some(meta)`, every other field unchanged (upstream lines 2028–2031; patched
2046–2049): a previous meta is replaced as a whole, not merged; the setter cannot clear it
(RPR5). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceRequestParams.with_meta
    (self : model.ReadResourceRequestParams)
    («meta» : model.meta.RequestMetaObject) :
    with_meta self «meta» ⦃ (result : model.ReadResourceRequestParams) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.ReadResourceRequestParams.with_meta_spec self «meta»

/--
info: 'Theorems.model.ReadResourceRequestParams.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceRequestParams.with_meta

/-- **Spec theorem for `rmcp::model::ReadResourceRequestParams::with_input_responses`** (RP15)

`self` with `input_responses := Some(input_responses)`, every other field unchanged (upstream
lines 2034–2037; patched 2052–2055; any map, `request_state` neither required nor touched,
RPR5). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceRequestParams.with_input_responses
    (self : model.ReadResourceRequestParams)
    (input_responses :
      alloc.collections.btree.map.BTreeMap String serde_json.value.Value alloc.alloc.Global) :
    with_input_responses self input_responses ⦃ (result : model.ReadResourceRequestParams) =>
      result = { self with input_responses := some input_responses } ⦄ :=
  rmcp.model.ReadResourceRequestParams.with_input_responses_spec self input_responses

/--
info: 'Theorems.model.ReadResourceRequestParams.with_input_responses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceRequestParams.with_input_responses

/-- **Spec theorem for `rmcp::model::ReadResourceRequestParams::with_request_state`** (RP16)

`self` with `request_state := Some(request_state.into())`, every other field unchanged (upstream
lines 2040–2043; patched 2058–2061; any text, `input_responses` neither required nor touched,
RPR5). Premise: the caller's conversion returns `request_state_string` (caller code). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceRequestParams.with_request_state {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ReadResourceRequestParams) (request_state : T0) (request_state_string : String)
    (h_request_state_into :
      coreconvertIntoT0StringInst.into request_state = ok request_state_string) :
    with_request_state coreconvertIntoT0StringInst self request_state ⦃
      (result : model.ReadResourceRequestParams) =>
      result = { self with request_state := some request_state_string } ⦄ :=
  rmcp.model.ReadResourceRequestParams.with_request_state_spec coreconvertIntoT0StringInst self
    request_state request_state_string h_request_state_into

/--
info: 'Theorems.model.ReadResourceRequestParams.with_request_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceRequestParams.with_request_state

/-- **RP16 failure companion**: if the caller's conversion fails with `e`, `with_request_state`
fails with `e` (line 2041, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceRequestParams.with_request_state_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ReadResourceRequestParams) (request_state : T0) (e : Error)
    (h_request_state_into : coreconvertIntoT0StringInst.into request_state = fail e) :
    with_request_state coreconvertIntoT0StringInst self request_state = fail e :=
  rmcp.model.ReadResourceRequestParams.with_request_state_fail coreconvertIntoT0StringInst self
    request_state e h_request_state_into

/--
info: 'Theorems.model.ReadResourceRequestParams.with_request_state_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceRequestParams.with_request_state_fail

end rmcp.model.ReadResourceRequestParams

namespace rmcp.model.ReadResourceResult

/-- **Spec theorem for `rmcp::model::ReadResourceResult::new`** (RP17)

Exactly the struct of upstream lines 2099–2107 (patched 2117–2125): `result_type`
`Some(ResultType::COMPLETE)`, `ttl_ms` and `cache_scope` `None` (RPR4, bug H58), `contents` the
argument unchanged (empty allowed), `meta` `None`. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceResult.new
    (contents : alloc.vec.Vec model.resource.ResourceContents) :
    new contents ⦃ (result : model.ReadResourceResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, ttl_ms := none, cache_scope := none,
          contents, «meta» := none } ⦄ :=
  rmcp.model.ReadResourceResult.new_spec contents

/--
info: 'Theorems.model.ReadResourceResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceResult.new

/-- **Spec theorem for `rmcp::model::ReadResourceResult::with_ttl_ms`** (RP18)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (upstream lines 2110–2113;
patched 2128–2131; any `u64`; replaces a previous value, RPR5). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.ReadResourceResult.with_ttl_ms (self : model.ReadResourceResult)
    (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ReadResourceResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ :=
  rmcp.model.ReadResourceResult.with_ttl_ms_spec self ttl_ms

/--
info: 'Theorems.model.ReadResourceResult.with_ttl_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceResult.with_ttl_ms

/-- **Spec theorem for `rmcp::model::ReadResourceResult::with_cache_scope`** (RP19)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (upstream lines
2116–2119; patched 2134–2137; replaces a previous value, RPR5). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.ReadResourceResult.with_cache_scope (self : model.ReadResourceResult)
    (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ReadResourceResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ :=
  rmcp.model.ReadResourceResult.with_cache_scope_spec self cache_scope

/--
info: 'Theorems.model.ReadResourceResult.with_cache_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceResult.with_cache_scope

end rmcp.model.ReadResourceResult

namespace rmcp.model.SubscribeRequestParams

/-- **Spec theorem for `rmcp::model::SubscribeRequestParams::new`** (RP20)

Exactly the struct of upstream lines 2146–2151 (patched 2164–2169): `meta` `None`, `uri` the
result of the caller's `Into<String>` conversion (line 2149; any text, RPR6). Premise: the
caller's conversion returns `uri_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscribeRequestParams.new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.SubscribeRequestParams) =>
      result = { «meta» := none, uri := uri_string } ⦄ :=
  rmcp.model.SubscribeRequestParams.new_spec coreconvertIntoT0StringInst uri uri_string h_uri_into

/--
info: 'Theorems.model.SubscribeRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscribeRequestParams.new

/-- **RP20 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 2149, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscribeRequestParams.new_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e :=
  rmcp.model.SubscribeRequestParams.new_fail coreconvertIntoT0StringInst uri e h_uri_into

/--
info: 'Theorems.model.SubscribeRequestParams.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscribeRequestParams.new_fail

end rmcp.model.SubscribeRequestParams

namespace rmcp.model.UnsubscribeRequestParams

/-- **Spec theorem for `rmcp::model::UnsubscribeRequestParams::new`** (RP21)

Exactly the struct of upstream lines 2185–2190 (patched 2203–2208): `meta` `None`, `uri` the
result of the caller's `Into<String>` conversion (line 2188; any text, RPR6). Premise: the
caller's conversion returns `uri_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.UnsubscribeRequestParams.new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.UnsubscribeRequestParams) =>
      result = { «meta» := none, uri := uri_string } ⦄ :=
  rmcp.model.UnsubscribeRequestParams.new_spec coreconvertIntoT0StringInst uri uri_string h_uri_into

/--
info: 'Theorems.model.UnsubscribeRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.UnsubscribeRequestParams.new

/-- **RP21 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 2188, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.UnsubscribeRequestParams.new_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e :=
  rmcp.model.UnsubscribeRequestParams.new_fail coreconvertIntoT0StringInst uri e h_uri_into

/--
info: 'Theorems.model.UnsubscribeRequestParams.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.UnsubscribeRequestParams.new_fail

end rmcp.model.UnsubscribeRequestParams

namespace rmcp.model.ResourceUpdatedNotificationParam

/-- **Spec theorem for `rmcp::model::ResourceUpdatedNotificationParam::new`** (RP22)

Exactly the struct of upstream lines 2223–2228 (patched 2241–2246): `uri` the result of the
caller's `Into<String>` conversion (line 2225; any text, RPR6), `meta` `None`. Premise: the
caller's conversion returns `uri_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ResourceUpdatedNotificationParam.new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.ResourceUpdatedNotificationParam) =>
      result = { uri := uri_string, «meta» := none } ⦄ :=
  rmcp.model.ResourceUpdatedNotificationParam.new_spec coreconvertIntoT0StringInst uri uri_string
    h_uri_into

/--
info: 'Theorems.model.ResourceUpdatedNotificationParam.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ResourceUpdatedNotificationParam.new

/-- **RP22 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 2225, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ResourceUpdatedNotificationParam.new_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e :=
  rmcp.model.ResourceUpdatedNotificationParam.new_fail coreconvertIntoT0StringInst uri e h_uri_into

/--
info: 'Theorems.model.ResourceUpdatedNotificationParam.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ResourceUpdatedNotificationParam.new_fail

end rmcp.model.ResourceUpdatedNotificationParam

/-! ## Subscription filter API (Z01–Z13), in source order -/

namespace rmcp.model.SubscriptionFilter

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::new`** (Z01)

The filter with every field `None` (`Self::default()`, line 2262; the derived `Default`, line
2240, gives `None` for the four `Option` fields, lines 2247–2256). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilter.new :
    new ⦃ (result : model.SubscriptionFilter) =>
      result =
        { tools_list_changed := none, prompts_list_changed := none,
          resources_list_changed := none, resource_subscriptions := none } ⦄ :=
  rmcp.model.SubscriptionFilter.new_spec

/--
info: 'Theorems.model.SubscriptionFilter.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.new

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::builder`** (Z02)

The builder holding the filter with every field `None` (`SubscriptionFilterBuilder::default()`,
line 2267; the derived `Default`, line 2351, defaults the one field `filter`, line 2354, through
the derived `Default` of `SubscriptionFilter`, line 2240). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilter.builder :
    builder ⦃ (result : model.SubscriptionFilterBuilder) =>
      result =
        { filter :=
            { tools_list_changed := none, prompts_list_changed := none,
              resources_list_changed := none, resource_subscriptions := none } } ⦄ :=
  rmcp.model.SubscriptionFilter.builder_spec

/--
info: 'Theorems.model.SubscriptionFilter.builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.builder

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::intersection`** (Z03)

Each flag is `Some(true)` exactly when it is `Some(true)` in both `self` and `other`, otherwise
`None` (lines 2286–2294: `(a == Some(true) && b == Some(true)).then_some(true)`; ZR6). The URI list
(lines 2272–2284): if both lists are present, the URIs of `self`'s list that `other`'s list
contains, in `self`'s order and with `self`'s duplicates (patched line 2281, `accepted_uris`
(Z03a), patched lines 2302–2310; upstream lines 2277–2281, `filter(contains).cloned().collect()`;
ZR1), and `None` if that list is empty (line 2284; ZR2); `None` if either list is `None`
(`and_then`/`map`, lines 2275–2276). The list is stated through `Option.map (·.val)`, which
determines a `Vec`. URI membership is `String` equality, i.e. UTF-8 byte equality (a Lean `String`
is a byte array with a validity proof; the model of `PartialEq for String` is `ok (decide (a = b))`,
trusted `alloc.string.String.Insts.CoreCmpPartialEqString.eq`, `FunsExternal.lean` line 597;
`<[String]>::contains` is the library `List.anyM (eq x)`, `Aeneas/Std/SliceIter.lean` lines 42–44).
No premise. Placement: top-level, `Specs` (patch-16, hunk S1). -/
theorem _root_.Theorems.model.SubscriptionFilter.intersection
    (self other : model.SubscriptionFilter) :
    intersection self other ⦃ (result : model.SubscriptionFilter) =>
      result.tools_list_changed =
        (if self.tools_list_changed = some true ∧ other.tools_list_changed = some true
          then some true else none) ∧
      result.prompts_list_changed =
        (if self.prompts_list_changed = some true ∧ other.prompts_list_changed = some true
          then some true else none) ∧
      result.resources_list_changed =
        (if self.resources_list_changed = some true ∧ other.resources_list_changed = some true
          then some true else none) ∧
      result.resource_subscriptions.map (·.val) =
        (match self.resource_subscriptions, other.resource_subscriptions with
          | some requested, some accepted =>
            let uris := requested.val.filter (fun uri => decide (uri ∈ accepted.val))
            if uris = [] then none else some uris
          | _, _ => none) ⦄ :=
  rmcp.model.SubscriptionFilter.intersection_spec self other

/--
info: 'Theorems.model.SubscriptionFilter.intersection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.intersection

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::is_subset_of`** (Z04)

`true` exactly when (1) for each of the three flags, `self`'s flag is `Some(true)` only if
`other`'s is `Some(true)` (lines 2301–2307; patched 2318–2324, hunk S2: `!(accepted ==
Some(true)) || requested == Some(true)`; `None` and `Some(false)` alike, ZR6), and (2) if `self`'s
URI list is present, each of its URIs is in `other`'s list, which must then be present (lines
2308–2315: `is_none_or(|accepted| accepted.iter().all(|uri| other…is_some_and(|requested|
requested.contains(uri))))`; an absent or empty list of `self` passes, ZR5; membership only, ZR8)
(line 2316: `booleans_are_subset && resources_are_subset`). URI membership is `String` equality,
i.e. UTF-8 byte equality (a Lean `String` is a byte array with a validity proof; the model of
`PartialEq for String` is `ok (decide (a = b))`, trusted
`alloc.string.String.Insts.CoreCmpPartialEqString.eq`, `FunsExternal.lean` line 597;
`<[String]>::contains` is the library `List.anyM (eq x)`, `Aeneas/Std/SliceIter.lean` lines 42–44).
No premise. Placement: top-level, `Specs` (patch-16, hunk S2). -/
theorem _root_.Theorems.model.SubscriptionFilter.is_subset_of
    (self other : model.SubscriptionFilter) :
    is_subset_of self other ⦃ (result : Bool) =>
      (result = true ↔
        (self.tools_list_changed = some true → other.tools_list_changed = some true) ∧
        (self.prompts_list_changed = some true → other.prompts_list_changed = some true) ∧
        (self.resources_list_changed = some true → other.resources_list_changed = some true) ∧
        ∀ accepted, self.resource_subscriptions = some accepted →
          ∀ uri ∈ accepted.val, ∃ requested, other.resource_subscriptions = some requested ∧
            uri ∈ requested.val) ⦄ :=
  rmcp.model.SubscriptionFilter.is_subset_of_spec self other

/--
info: 'Theorems.model.SubscriptionFilter.is_subset_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.is_subset_of

/-- **Spec theorem for `rmcp::model::SubscriptionFilter::supported_by`** (Z05)

Each flag is `Some(true)` exactly when `self`'s flag is `Some(true)` and the matching capability
is present with `list_changed = Some(true)`, otherwise `None` (lines 2322–2339; `tools`,
`prompts`, `resources` respectively; `x.bind (·.list_changed) = some true` says "`x` is
`Some(c)` with `c.list_changed = Some(true)`"; ZR6). The URI list is `self`'s list, unchanged
(`Clone` of `Option<Vec<String>>`), exactly when `capabilities.resources` is `Some(r)` with
`r.subscribe = Some(true)`, otherwise `None` (lines 2340–2345: `is_some_and(…subscribe ==
Some(true)).then(|| self.resource_subscriptions.clone()).flatten()`; ZR3, ZR7). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilter.supported_by (self : model.SubscriptionFilter)
    (capabilities : model.capabilities.ServerCapabilities) :
    supported_by self capabilities ⦃ (result : model.SubscriptionFilter) =>
      result.tools_list_changed =
        (if self.tools_list_changed = some true ∧
            capabilities.tools.bind (·.list_changed) = some true
          then some true else none) ∧
      result.prompts_list_changed =
        (if self.prompts_list_changed = some true ∧
            capabilities.prompts.bind (·.list_changed) = some true
          then some true else none) ∧
      result.resources_list_changed =
        (if self.resources_list_changed = some true ∧
            capabilities.resources.bind (·.list_changed) = some true
          then some true else none) ∧
      result.resource_subscriptions =
        (if capabilities.resources.bind (·.subscribe) = some true
          then self.resource_subscriptions else none) ⦄ :=
  rmcp.model.SubscriptionFilter.supported_by_spec self capabilities

/--
info: 'Theorems.model.SubscriptionFilter.supported_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.supported_by

end rmcp.model.SubscriptionFilter

namespace rmcp.model.SubscriptionFilterBuilder

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::tools_list_changed`** (Z06)

The builder with `filter.tools_list_changed := Some(true)`, every other field of the filter
unchanged (line 2360). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.tools_list_changed
    (self : model.SubscriptionFilterBuilder) :
    tools_list_changed self ⦃ (result : model.SubscriptionFilterBuilder) =>
      result = { filter := { self.filter with tools_list_changed := some true } } ⦄ :=
  rmcp.model.SubscriptionFilterBuilder.tools_list_changed_spec self

/--
info: 'Theorems.model.SubscriptionFilterBuilder.tools_list_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.tools_list_changed

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::prompts_list_changed`** (Z07)

The builder with `filter.prompts_list_changed := Some(true)`, every other field of the filter
unchanged (line 2366). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.prompts_list_changed
    (self : model.SubscriptionFilterBuilder) :
    prompts_list_changed self ⦃ (result : model.SubscriptionFilterBuilder) =>
      result = { filter := { self.filter with prompts_list_changed := some true } } ⦄ :=
  rmcp.model.SubscriptionFilterBuilder.prompts_list_changed_spec self

/--
info: 'Theorems.model.SubscriptionFilterBuilder.prompts_list_changed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.prompts_list_changed

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::resources_list_changed`** (Z08)

The builder with `filter.resources_list_changed := Some(true)`, every other field of the filter
unchanged (line 2372). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.resources_list_changed
    (self : model.SubscriptionFilterBuilder) :
    resources_list_changed self ⦃ (result : model.SubscriptionFilterBuilder) =>
      result = { filter := { self.filter with resources_list_changed := some true } } ⦄ :=
  rmcp.model.SubscriptionFilterBuilder.resources_list_changed_spec self

/--
info: 'Theorems.model.SubscriptionFilterBuilder.resources_list_changed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.resources_list_changed

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::resource_subscriptions`** (Z09)

The builder with `filter.resource_subscriptions := Some(strings)`, where `strings` are the items
of `uris` converted by the caller's `into()`, in iteration order, duplicates kept; any previous
list (also one built by `resource_subscription`) is replaced, and an empty iterator gives
`Some(vec![])` (line 2381: `Some(uris.into_iter().map(Into::into).collect())`; patched lines
2402–2406, hunk S3: `into_iter`, then `next` and `into` and `push` per item until `None`; ZR4, ZR9).
Every other field of the filter is unchanged.

Premises (caller code, human decision ZD2): `h_into_iter` (`uris.into_iter()` returns `it`),
`h_yields` (`it` yields `items` then `None`, `Defs.CodecState.IterYields`), `h_into` (each item
converts to the string at the same position). List size: `h_len` (`strings.length ≤ Usize.max`;
the Lean `Vec::push` bound, exactly the success condition of the pushes; every Rust value meets
it); the companions `resource_subscriptions_fail_into_iter`, `_fail_into`, `_fail_size` state the
failing cases.

Rust-level condition (human decisions ZD5, ZD5a, ZD5b and ZD5c, 2026-12-02), **not** a hypothesis
of this theorem: the theorem holds for the patched code (hunk S3) without it; the condition only
says when it also describes upstream, whose `collect` (line 2381), unlike hunk S3, calls the
iterator's `size_hint` (rust-src `nightly-2026-11-25` `alloc/src/vec/spec_from_iter_nested.rs`
lines 18–43 and 46–63, `alloc/src/vec/mod.rs` line 4345) and may consume it through
`fold`/`try_fold`. The condition: the caller's iterator is finite; its `size_hint` returns,
without side effect or panic, with a lower bound not exceeding the number of items still to be
yielded; and (ZD5b, amended by ZD5c) no impl, written outside the standard library, of an
unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`, `TrustedRandomAccess`,
`TrustedRandomAccessNoCoerce`, `TrustedStep`) applies to the caller's iterator or anything it is
built from (the std impls, e.g. of `vec::IntoIter`, `array::IntoIter`, `Map`, `Take`, are
allowed): std adapters such as `Map`, `Take`, `Zip` and `Range<A: TrustedStep>` inherit these
impls (`core/src/iter/traits/marker.rs` lines 116–118, `core/src/iter/range.rs` line 1350), and
the in-place `TrustedRandomAccess` path uses `size` and `__iterator_get_unchecked`
(`alloc/src/vec/in_place_collect.rs` lines 389–413).
Exception: a finite length whose `Vec<String>` would exceed `isize::MAX` bytes, announced by
`size_hint` (e.g. `repeat_n("a", usize::MAX)`), makes both forms fail, at different points
(upstream with "capacity overflow" before any item, `TrustedLen` path, or after the first item,
general path, `spec_from_iter_nested.rs` lines 24–30; the loop when memory runs out); capacity and
allocation are not modelled. Under ZD5c the specialised paths are reached only through std
iterators: a std `TrustedLen` iterator (e.g. `vec::IntoIter`, `array::IntoIter`, under `Map` or
`Take`; `fold`, exact `size_hint`), or a std `InPlaceIterable` chain (e.g. `vec::IntoIter`,
`binary_heap::IntoIter`, under `Filter`, `Take`, `Skip`, `Enumerate`, `Zip`) whose source item
type has the alignment of `String` and at least its size (in-place path, which does not allocate
from `size_hint`, `try_fold`, or for a `TrustedRandomAccessNoCoerce` chain such as
`vec::IntoIter<T0>` with `T0: Copy` `__iterator_get_unchecked` over `0..len`;
`alloc/src/vec/in_place_collect.rs` lines 168–190, 249–337, 375–386, 389–413). There the items
are those of `next`, in order, and the caller's `into` is called once per item, in order, so the
agreement holds there too.
Placement: top-level, `Specs` (patch-16, hunk S3). -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.resource_subscriptions
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : model.SubscriptionFilterBuilder) (uris : T1)
    (it : Clause1_IntoIter) (items : List T0) (strings : List String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter uris = ok it)
    (h_yields : IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it items)
    (h_into :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) items strings)
    (h_len : strings.length ≤ Usize.max) :
    resource_subscriptions coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self
      uris ⦃ (result : model.SubscriptionFilterBuilder) =>
      ∃ v : alloc.vec.Vec String,
        result = { filter := { self.filter with resource_subscriptions := some v } } ∧
        v.val = strings ⦄ :=
  rmcp.model.SubscriptionFilterBuilder.resource_subscriptions_spec coreconvertIntoT0StringInst
    coreitertraitscollectIntoIteratorInst self uris it items strings h_into_iter h_yields h_into
    h_len

/--
info: 'Theorems.model.SubscriptionFilterBuilder.resource_subscriptions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.resource_subscriptions

/-- **Z09, failing `into_iter`**: if the caller's `uris.into_iter()` fails with `e`,
`resource_subscriptions` fails with `e` (line 2381; patched line 2403, the `for` loop's
`into_iter`, called first). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.resource_subscriptions_fail_into_iter
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : model.SubscriptionFilterBuilder) (uris : T1) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter uris = fail e) :
    resource_subscriptions coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self
      uris = fail e :=
  rmcp.model.SubscriptionFilterBuilder.resource_subscriptions_fail_into_iter
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self uris e h_into_iter

/--
info: 'Theorems.model.SubscriptionFilterBuilder.resource_subscriptions_fail_into_iter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.resource_subscriptions_fail_into_iter

/-- **Z09, failing `into`**: if the iterator yields `pre ++ x :: post` (then `None`), the items
of `pre` convert to `pre_strings`, at most `Usize.max` of them, and the conversion of `x` fails
with `e`, then `resource_subscriptions` fails with `e`: the items are converted in order, each
before it is pushed (patched lines 2403–2405), so no item after `x` is converted. The iterator
premise covers the whole list, also the items after `x`, which Rust never requests
(unconditional caller-code premises, as for R15, lead decision 2026-11-25; a failing or diverging
`next` there is not covered).

Rust-level condition (human decisions ZD5, ZD5a, ZD5b and ZD5c, 2026-12-02), **not** a hypothesis
of this theorem: the theorem holds for the patched code (hunk S3) without it; the condition only
says when it also describes upstream, whose `collect` (line 2381), unlike hunk S3, calls the
iterator's `size_hint` (rust-src `nightly-2026-11-25` `alloc/src/vec/spec_from_iter_nested.rs`
lines 18–43 and 46–63, `alloc/src/vec/mod.rs` line 4345) and may consume it through
`fold`/`try_fold`. The condition: the caller's iterator is finite; its `size_hint` returns,
without side effect or panic, with a lower bound not exceeding the number of items still to be
yielded; and (ZD5b, amended by ZD5c) no impl, written outside the standard library, of an
unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`, `TrustedRandomAccess`,
`TrustedRandomAccessNoCoerce`, `TrustedStep`) applies to the caller's iterator or anything it is
built from (the std impls, e.g. of `vec::IntoIter`, `array::IntoIter`, `Map`, `Take`, are
allowed): std adapters such as `Map`, `Take`, `Zip` and `Range<A: TrustedStep>` inherit these
impls (`core/src/iter/traits/marker.rs` lines 116–118, `core/src/iter/range.rs` line 1350), and
the in-place `TrustedRandomAccess` path uses `size` and `__iterator_get_unchecked`
(`alloc/src/vec/in_place_collect.rs` lines 389–413).
Exception: a finite length whose `Vec<String>` would exceed `isize::MAX` bytes, announced by
`size_hint` (e.g. `repeat_n("a", usize::MAX)`), makes both forms fail, at different points
(upstream with "capacity overflow" before any item, `TrustedLen` path, or after the first item,
general path, `spec_from_iter_nested.rs` lines 24–30; the loop when memory runs out); capacity and
allocation are not modelled. Under ZD5c the specialised paths are reached only through std
iterators: a std `TrustedLen` iterator (e.g. `vec::IntoIter`, `array::IntoIter`, under `Map` or
`Take`; `fold`, exact `size_hint`), or a std `InPlaceIterable` chain (e.g. `vec::IntoIter`,
`binary_heap::IntoIter`, under `Filter`, `Take`, `Skip`, `Enumerate`, `Zip`) whose source item
type has the alignment of `String` and at least its size (in-place path, which does not allocate
from `size_hint`, `try_fold`, or for a `TrustedRandomAccessNoCoerce` chain such as
`vec::IntoIter<T0>` with `T0: Copy` `__iterator_get_unchecked` over `0..len`;
`alloc/src/vec/in_place_collect.rs` lines 168–190, 249–337, 375–386, 389–413). There the items
are those of `next`, in order, and the caller's `into` is called once per item, in order, so the
agreement holds there too.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.resource_subscriptions_fail_into
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : model.SubscriptionFilterBuilder) (uris : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter uris = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length ≤ Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = fail e) :
    resource_subscriptions coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self
      uris = fail e :=
  rmcp.model.SubscriptionFilterBuilder.resource_subscriptions_fail_into coreconvertIntoT0StringInst
    coreitertraitscollectIntoIteratorInst self uris it pre x post pre_strings e h_into_iter h_yields
    h_into_pre h_len h_into_x

/--
info: 'Theorems.model.SubscriptionFilterBuilder.resource_subscriptions_fail_into' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.resource_subscriptions_fail_into

/-- **Z09, too many items (Lean only)**: if the iterator yields `pre ++ x :: post` (then `None`),
the items of `pre` convert to `pre_strings` with exactly `Usize.max` elements, and `x` converts,
then the push of `x` fails with `maximumSizeExceeded` (the Aeneas `Vec::push` bound; patched line
2404). No Rust iterator yields that many strings into a `Vec` (capacity overflow comes first, not
modelled). The iterator premise covers the whole list, also the items after `x`
(unconditional caller-code premises, as for R15, lead decision 2026-11-25).

Rust-level condition (human decisions ZD5, ZD5a, ZD5b and ZD5c, 2026-12-02), **not** a hypothesis
of this theorem: the theorem holds for the patched code (hunk S3) without it; the condition only
says when it also describes upstream, whose `collect` (line 2381), unlike hunk S3, calls the
iterator's `size_hint` (rust-src `nightly-2026-11-25` `alloc/src/vec/spec_from_iter_nested.rs`
lines 18–43 and 46–63, `alloc/src/vec/mod.rs` line 4345) and may consume it through
`fold`/`try_fold`. The condition: the caller's iterator is finite; its `size_hint` returns,
without side effect or panic, with a lower bound not exceeding the number of items still to be
yielded; and (ZD5b, amended by ZD5c) no impl, written outside the standard library, of an
unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`, `TrustedRandomAccess`,
`TrustedRandomAccessNoCoerce`, `TrustedStep`) applies to the caller's iterator or anything it is
built from (the std impls, e.g. of `vec::IntoIter`, `array::IntoIter`, `Map`, `Take`, are
allowed): std adapters such as `Map`, `Take`, `Zip` and `Range<A: TrustedStep>` inherit these
impls (`core/src/iter/traits/marker.rs` lines 116–118, `core/src/iter/range.rs` line 1350), and
the in-place `TrustedRandomAccess` path uses `size` and `__iterator_get_unchecked`
(`alloc/src/vec/in_place_collect.rs` lines 389–413).
Exception: a finite length whose `Vec<String>` would exceed `isize::MAX` bytes, announced by
`size_hint` (e.g. `repeat_n("a", usize::MAX)`), makes both forms fail, at different points
(upstream with "capacity overflow" before any item, `TrustedLen` path, or after the first item,
general path, `spec_from_iter_nested.rs` lines 24–30; the loop when memory runs out); capacity and
allocation are not modelled. Under ZD5c the specialised paths are reached only through std
iterators: a std `TrustedLen` iterator (e.g. `vec::IntoIter`, `array::IntoIter`, under `Map` or
`Take`; `fold`, exact `size_hint`), or a std `InPlaceIterable` chain (e.g. `vec::IntoIter`,
`binary_heap::IntoIter`, under `Filter`, `Take`, `Skip`, `Enumerate`, `Zip`) whose source item
type has the alignment of `String` and at least its size (in-place path, which does not allocate
from `size_hint`, `try_fold`, or for a `TrustedRandomAccessNoCoerce` chain such as
`vec::IntoIter<T0>` with `T0: Copy` `__iterator_get_unchecked` over `0..len`;
`alloc/src/vec/in_place_collect.rs` lines 168–190, 249–337, 375–386, 389–413). There the items
are those of `next`, in order, and the caller's `into` is called once per item, in order, so the
agreement holds there too.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.resource_subscriptions_fail_size
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : model.SubscriptionFilterBuilder) (uris : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (s : String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter uris = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length = Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = ok s) :
    resource_subscriptions coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self
      uris = fail .maximumSizeExceeded :=
  rmcp.model.SubscriptionFilterBuilder.resource_subscriptions_fail_size coreconvertIntoT0StringInst
    coreitertraitscollectIntoIteratorInst self uris it pre x post pre_strings s h_into_iter h_yields
    h_into_pre h_len h_into_x

/--
info: 'Theorems.model.SubscriptionFilterBuilder.resource_subscriptions_fail_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.resource_subscriptions_fail_size

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::resource_subscription`** (Z10)

The builder whose URI list is the previous list (an absent list read as empty,
`get_or_insert_default`, line 2389) with `uri.into()` appended (`push`, line 2390), as
`Some(…)`; duplicates kept (ZR9); every other field of the filter unchanged. Order: the list is
created first (line 2389), then `uri` is converted, then pushed.

Premises: caller code (`h_into`: `uri.into()` returns `uri_string`), list size (`h_len`: an
existing list has fewer than `Usize.max` URIs; the Lean `Vec::push` bound, exactly the success
condition; every Rust value meets it). Companions `resource_subscription_fail_into`, `_fail_size`.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.resource_subscription {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.SubscriptionFilterBuilder) (uri : T0) (uri_string : String)
    (h_into : coreconvertIntoT0StringInst.into uri = ok uri_string)
    (h_len : ∀ v, self.filter.resource_subscriptions = some v → v.val.length < Usize.max) :
    resource_subscription coreconvertIntoT0StringInst self uri ⦃
      (result : model.SubscriptionFilterBuilder) =>
      ∃ v : alloc.vec.Vec String,
        result = { filter := { self.filter with resource_subscriptions := some v } } ∧
        v.val =
          (match self.filter.resource_subscriptions with
            | none => []
            | some old => old.val) ++ [uri_string] ⦄ :=
  rmcp.model.SubscriptionFilterBuilder.resource_subscription_spec coreconvertIntoT0StringInst self
    uri uri_string h_into h_len

/--
info: 'Theorems.model.SubscriptionFilterBuilder.resource_subscription' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.resource_subscription

/-- **Z10, failing conversion**: if the caller's `uri.into()` fails with `e`,
`resource_subscription` fails with `e` (line 2390; `get_or_insert_default` before it cannot fail
in the model). No other premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.resource_subscription_fail_into {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.SubscriptionFilterBuilder) (uri : T0) (e : Error)
    (h_into : coreconvertIntoT0StringInst.into uri = fail e) :
    resource_subscription coreconvertIntoT0StringInst self uri = fail e :=
  rmcp.model.SubscriptionFilterBuilder.resource_subscription_fail_into coreconvertIntoT0StringInst
    self uri e h_into

/--
info: 'Theorems.model.SubscriptionFilterBuilder.resource_subscription_fail_into' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.resource_subscription_fail_into

/-- **Z10, full list (Lean only)**: if the list already has `Usize.max` URIs and `uri` converts,
the push fails with `maximumSizeExceeded` (the Aeneas `Vec::push` bound, line 2390). No Rust
`Vec<String>` has that many elements. With `resource_subscription_spec` and
`resource_subscription_fail_into` this covers every input whose conversion returns. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.resource_subscription_fail_size {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.SubscriptionFilterBuilder) (uri : T0) (uri_string : String)
    (v : alloc.vec.Vec String)
    (h_list : self.filter.resource_subscriptions = some v)
    (h_len : v.val.length = Usize.max)
    (h_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    resource_subscription coreconvertIntoT0StringInst self uri = fail .maximumSizeExceeded :=
  rmcp.model.SubscriptionFilterBuilder.resource_subscription_fail_size coreconvertIntoT0StringInst
    self uri uri_string v h_list h_len h_into

/--
info: 'Theorems.model.SubscriptionFilterBuilder.resource_subscription_fail_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.resource_subscription_fail_size

/-- **Spec theorem for `rmcp::model::SubscriptionFilterBuilder::build`** (Z11)

The stored filter, unchanged (line 2396). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionFilterBuilder.build
    (self : model.SubscriptionFilterBuilder) :
    build self ⦃ (result : model.SubscriptionFilter) =>
      result = self.filter ⦄ :=
  rmcp.model.SubscriptionFilterBuilder.build_spec self

/--
info: 'Theorems.model.SubscriptionFilterBuilder.build' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilterBuilder.build

end rmcp.model.SubscriptionFilterBuilder

namespace rmcp.model.SubscriptionsListenRequestParams

/-- **Spec theorem for `rmcp::model::SubscriptionsListenRequestParams::new`** (Z12)

`{meta: None, notifications}`, the filter unchanged (lines 2446–2449; ZR10). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionsListenRequestParams.new
    (notifications : model.SubscriptionFilter) :
    new notifications ⦃ (result : model.SubscriptionsListenRequestParams) =>
      result = { «meta» := none, notifications } ⦄ :=
  rmcp.model.SubscriptionsListenRequestParams.new_spec notifications

/--
info: 'Theorems.model.SubscriptionsListenRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenRequestParams.new

/-- **Spec theorem for `rmcp::model::SubscriptionsListenRequestParams::with_meta`** (Z13)

`meta := Some(meta)`, replacing a previous value, `notifications` unchanged (line 2454). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionsListenRequestParams.with_meta
    (self : model.SubscriptionsListenRequestParams)
    («meta» : model.meta.RequestMetaObject) :
    with_meta self «meta» ⦃ (result : model.SubscriptionsListenRequestParams) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.SubscriptionsListenRequestParams.with_meta_spec self «meta»

/--
info: 'Theorems.model.SubscriptionsListenRequestParams.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenRequestParams.with_meta

end rmcp.model.SubscriptionsListenRequestParams

/-! ## Request/notification parameter builders (RP01–RP43): RP23–RP43, in source order -/

namespace rmcp.model.SubscriptionsListenResultMeta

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
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.subscription_id
    (self : model.SubscriptionsListenResultMeta)
    (h_keys : ∀ e ∈ self.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/subscriptionId")), UsizeFits e.1)
    (h_value : StringAtFits self "io.modelcontextprotocol/subscriptionId") :
    subscription_id self ⦃ (result : Option model.NumberOrString) =>
      match mapLookup self "io.modelcontextprotocol/subscriptionId" with
      | none => result = none
      | some v => NumberOrStringDecodes v result ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.subscription_id_spec self h_keys h_value

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.subscription_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.subscription_id

/-- **RP24 failure companion, key (Lean only)**: if a key that the lookup borrows before the first
key equal to `"io.modelcontextprotocol/subscriptionId"` has more than `usize::MAX` UTF-8 bytes
(not (K)), `subscription_id` fails with `maximumSizeExceeded` (the `Borrow<str>` model of `String`
on that key, in `self.0.get(KEY)`, upstream line 2495; patched line 2541). The first fallible
step in Rust order. The `takeWhile` order is the entry-list order of the Lean model, with no
meaning in Rust; no Rust `String` exceeds `usize::MAX` bytes. Placement: top-level, `Specs`
(patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.subscription_id_fail_key
    (self : model.SubscriptionsListenResultMeta)
    (h_big : ∃ e ∈ self.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/subscriptionId")), ¬ UsizeFits e.1) :
    subscription_id self = fail .maximumSizeExceeded :=
  rmcp.model.SubscriptionsListenResultMeta.subscription_id_fail_key self h_big

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.subscription_id_fail_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.subscription_id_fail_key

/-- **RP24 failure companion, value (Lean only)**: if the lookup succeeds ((K)) and finds a JSON
string `s` of more than `usize::MAX` UTF-8 bytes under `"io.modelcontextprotocol/subscriptionId"`
(not (V)), `subscription_id` fails with `maximumSizeExceeded` (`String::as_str` in
`RequestId::deserialize(value)`, upstream line 2496; patched `prim::request_id_from_value`,
`ExtModel.decodeNumberOrString`). No Rust `String` is that long. With `subscription_id_spec` and
`subscription_id_fail_key` this covers every input. Placement: top-level, `Specs` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.subscription_id_fail_value
    (self : model.SubscriptionsListenResultMeta)
    (h_keys : ∀ e ∈ self.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/subscriptionId")), UsizeFits e.1)
    (s : String)
    (h_lookup : mapLookup self "io.modelcontextprotocol/subscriptionId" = some (.String s))
    (h_big : ¬ UsizeFits s) :
    subscription_id self = fail .maximumSizeExceeded :=
  rmcp.model.SubscriptionsListenResultMeta.subscription_id_fail_value self h_keys s h_lookup h_big

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.subscription_id_fail_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.subscription_id_fail_value

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResultMeta::set_subscription_id`** (RP25,
patch 20)

`self` with the key `"io.modelcontextprotocol/subscriptionId"` set to the JSON value `v` of
`subscription_id` (`NumberOrStringEncodes`), an earlier value replaced, every other key
unchanged, sorted if `self` was (`Inserted`) (upstream lines 2500–2505:
`self.0.insert(KEY.to_owned(), subscription_id.into_json_value())`; patched 2546–2552, hunk S1;
RPR7). `Inserted` determines the entries for a sorted map (every Rust `BTreeMap`); the entry
order of an unsorted map, which exists only in Lean, is not stated. Premise (U), exact;
`set_subscription_id_fail` is the other case. Placement: top-level, `Specs` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.set_subscription_id
    (self : model.SubscriptionsListenResultMeta)
    (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    set_subscription_id self subscription_id ⦃ (result : model.SubscriptionsListenResultMeta) =>
      ∃ v, NumberOrStringEncodes subscription_id v ∧
        Inserted self "io.modelcontextprotocol/subscriptionId" v result ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.set_subscription_id_spec self subscription_id h_id

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.set_subscription_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.set_subscription_id

/-- **RP25 failure companion (Lean only)**: if `subscription_id` is `String(s)` and the bytes of
`s` are not UTF-8 (not (U)), `set_subscription_id` fails with `undef` (line 2503; patched
`prim::request_id_to_value`). No Rust `str` is like that. With `set_subscription_id_spec` this
covers every input. Placement: top-level, `Specs` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.set_subscription_id_fail
    (self : model.SubscriptionsListenResultMeta)
    (subscription_id : model.NumberOrString) (s : alloc.rcs.arc.Arc Str)
    (h_string : subscription_id = .String s) (h_bad : ¬ ExtModel.IsUtf8 s.data.val) :
    set_subscription_id self subscription_id = fail .undef :=
  rmcp.model.SubscriptionsListenResultMeta.set_subscription_id_fail self subscription_id s h_string
    h_bad

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.set_subscription_id_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.set_subscription_id_fail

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
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.server_info
    (self : model.SubscriptionsListenResultMeta)
    (h_keys : ∀ e ∈ self.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), UsizeFits e.1) :
    server_info self ⦃ (result : Option model.Implementation) =>
      result =
        (mapLookup self "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.server_info_spec self h_keys

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.server_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.server_info

/-- **RP26 failure companion (Lean only)**: if a key that the lookup borrows before the first key
equal to `"io.modelcontextprotocol/serverInfo"` has more than `usize::MAX` UTF-8 bytes (not (K)),
`server_info` fails with `maximumSizeExceeded` (through `server_info_from_meta`, I16a, upstream
line 1498). The `takeWhile` order is the entry-list order of the Lean model, with no meaning in
Rust; no Rust `String` exceeds `usize::MAX` bytes. With `server_info_spec` this covers every
input. Placement: top-level, `Specs` (patch-17). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.server_info_fail
    (self : model.SubscriptionsListenResultMeta)
    (h_big : ∃ e ∈ self.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), ¬ UsizeFits e.1) :
    server_info self = fail .maximumSizeExceeded :=
  rmcp.model.SubscriptionsListenResultMeta.server_info_fail self h_big

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.server_info_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.server_info_fail

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResultMeta::set_server_info`** (RP27,
patch 17)

`self` with the key `"io.modelcontextprotocol/serverInfo"` set to the opaque outcome
`ExtModel.encodeImplementation server_info`, unopened, an earlier value replaced, every other key
(the subscription id included) unchanged, sorted if `self` was (`Inserted`) (upstream lines
2513–2515, `set_server_info_on_meta(&mut self.0, server_info)`, I17a, lines 1502–1506; patched
2560–2562, through hunk D2 of patch 17; RPR9). `Inserted` determines the entries for a sorted map
(every Rust `BTreeMap`); the entry order of an unsorted map, which exists only in Lean, is not
stated. No premise. Placement: top-level, `Specs` (patch-17). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.set_server_info
    (self : model.SubscriptionsListenResultMeta)
    (server_info : model.Implementation) :
    set_server_info self server_info ⦃ (result : model.SubscriptionsListenResultMeta) =>
      Inserted self "io.modelcontextprotocol/serverInfo"
        (ExtModel.encodeImplementation server_info) result ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.set_server_info_spec self server_info

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.set_server_info' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.set_server_info

end rmcp.model.SubscriptionsListenResultMeta

namespace rmcp.model.SubscriptionsListenResult

/-- **Spec theorem for `rmcp::model::SubscriptionsListenResult::complete`** (RP29, patch 20)

`result_type` `ResultType::COMPLETE` and a `meta` with exactly one entry,
`"io.modelcontextprotocol/subscriptionId"` ↦ the JSON value `v` of `subscription_id`
(`NumberOrStringEncodes`), no server information (RPR10, bug H60) (upstream lines 2591–2593:
`Self::new(SubscriptionsListenResultMeta::new(subscription_id))`, RP28 ∘ RP23; patched
2638–2640, reaching hunk S1 through RP23). The two fields determine the result. Premise (U),
exact; `complete_fail` is the other case. Placement: top-level, `Specs` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResult.complete
    (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    complete subscription_id ⦃ (result : model.SubscriptionsListenResult) =>
      result.result_type = model.ResultType.COMPLETE ∧
      ∃ v, NumberOrStringEncodes subscription_id v ∧
        result.«meta».entries = [("io.modelcontextprotocol/subscriptionId", v)] ⦄ :=
  rmcp.model.SubscriptionsListenResult.complete_spec subscription_id h_id

/--
info: 'Theorems.model.SubscriptionsListenResult.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResult.complete

/-- **RP29 failure companion (Lean only)**: if `subscription_id` is `String(s)` and the bytes of
`s` are not UTF-8 (not (U)), `complete` fails with `undef` (through RP23, line 2487; patched
`prim::request_id_to_value`). No Rust `str` is like that. With `complete_spec` this covers every
input. Placement: top-level, `Specs` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResult.complete_fail
    (subscription_id : model.NumberOrString) (s : alloc.rcs.arc.Arc Str)
    (h_string : subscription_id = .String s) (h_bad : ¬ ExtModel.IsUtf8 s.data.val) :
    complete subscription_id = fail .undef :=
  rmcp.model.SubscriptionsListenResult.complete_fail subscription_id s h_string h_bad

/--
info: 'Theorems.model.SubscriptionsListenResult.complete_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResult.complete_fail

end rmcp.model.SubscriptionsListenResult

namespace rmcp.model.SubscriptionsAcknowledgedNotificationParams

/-- **Spec theorem for `rmcp::model::SubscriptionsAcknowledgedNotificationParams::new`** (RP30)

Exactly the struct of upstream lines 2614–2619 (patched 2661–2666): `meta` `None`,
`notifications` the argument unchanged (any filter; not checked against a requested one). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SubscriptionsAcknowledgedNotificationParams.new
    (notifications : model.SubscriptionFilter) :
    new notifications ⦃ (result : model.SubscriptionsAcknowledgedNotificationParams) =>
      result = { «meta» := none, notifications } ⦄ :=
  rmcp.model.SubscriptionsAcknowledgedNotificationParams.new_spec notifications

/--
info: 'Theorems.model.SubscriptionsAcknowledgedNotificationParams.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsAcknowledgedNotificationParams.new

/-- **Spec theorem for `rmcp::model::SubscriptionsAcknowledgedNotificationParams::with_meta`**
(RP31)

`self` with `meta := Some(meta)`, `notifications` unchanged (upstream lines 2622–2625; patched
2669–2672; a previous meta replaced as a whole, RPR5). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.SubscriptionsAcknowledgedNotificationParams.with_meta
    (self : model.SubscriptionsAcknowledgedNotificationParams)
    («meta» : model.meta.NotificationMetaObject) :
    with_meta self «meta» ⦃ (result : model.SubscriptionsAcknowledgedNotificationParams) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.SubscriptionsAcknowledgedNotificationParams.with_meta_spec self «meta»

/--
info: 'Theorems.model.SubscriptionsAcknowledgedNotificationParams.with_meta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsAcknowledgedNotificationParams.with_meta

end rmcp.model.SubscriptionsAcknowledgedNotificationParams

namespace rmcp.model.ListPromptsResult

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

/-- **Spec theorem for `rmcp::model::ListPromptsResult::with_ttl_ms`** (RP34)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (`paginated_result!` body,
upstream lines 1959–1962; expansion at lines 2643–2645; patched 1977–1980; RPR5). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListPromptsResult.with_ttl_ms (self : model.ListPromptsResult)
    (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ListPromptsResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ :=
  rmcp.model.ListPromptsResult.with_ttl_ms_spec self ttl_ms

/--
info: 'Theorems.model.ListPromptsResult.with_ttl_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListPromptsResult.with_ttl_ms

/-- **Spec theorem for `rmcp::model::ListPromptsResult::with_cache_scope`** (RP35)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (`paginated_result!`
body, upstream lines 1965–1968; expansion at lines 2643–2645; patched 1983–1986; RPR5). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListPromptsResult.with_cache_scope (self : model.ListPromptsResult)
    (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ListPromptsResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ :=
  rmcp.model.ListPromptsResult.with_cache_scope_spec self cache_scope

/--
info: 'Theorems.model.ListPromptsResult.with_cache_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListPromptsResult.with_cache_scope

end rmcp.model.ListPromptsResult

namespace rmcp.model.GetPromptRequestParams

/-- **Spec theorem for `rmcp::model::GetPromptRequestParams::new`** (RP36)

Exactly the struct of upstream lines 2671–2679 (patched 2718–2726): `name` the result of the
caller's `Into<String>` conversion (line 2674; any text, the empty name included, not checked
against any prompt list, RPR6), `meta`, `arguments`, `input_responses` and `request_state` `None`.
Premise: the caller's conversion returns `name_string` (caller code). Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.GetPromptRequestParams.new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (name_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst «name» ⦃ (result : model.GetPromptRequestParams) =>
      result =
        { «meta» := none, «name» := name_string, arguments := none, input_responses := none,
          request_state := none } ⦄ :=
  rmcp.model.GetPromptRequestParams.new_spec coreconvertIntoT0StringInst «name» name_string
    h_name_into

/--
info: 'Theorems.model.GetPromptRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptRequestParams.new

/-- **RP36 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 2674, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetPromptRequestParams.new_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst «name» = fail e :=
  rmcp.model.GetPromptRequestParams.new_fail coreconvertIntoT0StringInst «name» e h_name_into

/--
info: 'Theorems.model.GetPromptRequestParams.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptRequestParams.new_fail

/-- **Spec theorem for `rmcp::model::GetPromptRequestParams::with_arguments`** (RP37)

`self` with `arguments := Some(arguments)`, every other field unchanged (upstream lines
2682–2685; patched 2729–2732; any map, an empty one gives `Some({})`; replaces a previous value,
RPR5). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetPromptRequestParams.with_arguments
    (self : model.GetPromptRequestParams)
    (arguments : serde_json.map.Map String serde_json.value.Value) :
    with_arguments self arguments ⦃ (result : model.GetPromptRequestParams) =>
      result = { self with arguments := some arguments } ⦄ :=
  rmcp.model.GetPromptRequestParams.with_arguments_spec self arguments

/--
info: 'Theorems.model.GetPromptRequestParams.with_arguments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptRequestParams.with_arguments

/-- **Spec theorem for `rmcp::model::GetPromptRequestParams::with_meta`** (RP38)

`self` with `meta := Some(meta)`, every other field unchanged (upstream lines 2688–2691; patched
2735–2738; a previous meta replaced as a whole; cannot clear it, RPR5). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.GetPromptRequestParams.with_meta (self : model.GetPromptRequestParams)
    («meta» : model.meta.RequestMetaObject) :
    with_meta self «meta» ⦃ (result : model.GetPromptRequestParams) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.GetPromptRequestParams.with_meta_spec self «meta»

/--
info: 'Theorems.model.GetPromptRequestParams.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptRequestParams.with_meta

/-- **Spec theorem for `rmcp::model::GetPromptRequestParams::with_input_responses`** (RP39)

`self` with `input_responses := Some(input_responses)`, every other field unchanged (upstream
lines 2694–2697; patched 2741–2744; any map, `request_state` neither required nor touched,
RPR5). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetPromptRequestParams.with_input_responses
    (self : model.GetPromptRequestParams)
    (input_responses :
      alloc.collections.btree.map.BTreeMap String serde_json.value.Value alloc.alloc.Global) :
    with_input_responses self input_responses ⦃ (result : model.GetPromptRequestParams) =>
      result = { self with input_responses := some input_responses } ⦄ :=
  rmcp.model.GetPromptRequestParams.with_input_responses_spec self input_responses

/--
info: 'Theorems.model.GetPromptRequestParams.with_input_responses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptRequestParams.with_input_responses

/-- **Spec theorem for `rmcp::model::GetPromptRequestParams::with_request_state`** (RP40)

`self` with `request_state := Some(request_state.into())`, every other field unchanged (upstream
lines 2700–2703; patched 2747–2750; any text, `input_responses` neither required nor touched,
RPR5). Premise: the caller's conversion returns `request_state_string` (caller code). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.GetPromptRequestParams.with_request_state {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.GetPromptRequestParams) (request_state : T0) (request_state_string : String)
    (h_request_state_into :
      coreconvertIntoT0StringInst.into request_state = ok request_state_string) :
    with_request_state coreconvertIntoT0StringInst self request_state ⦃
      (result : model.GetPromptRequestParams) =>
      result = { self with request_state := some request_state_string } ⦄ :=
  rmcp.model.GetPromptRequestParams.with_request_state_spec coreconvertIntoT0StringInst self
    request_state request_state_string h_request_state_into

/--
info: 'Theorems.model.GetPromptRequestParams.with_request_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptRequestParams.with_request_state

/-- **RP40 failure companion**: if the caller's conversion fails with `e`, `with_request_state`
fails with `e` (line 2701, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetPromptRequestParams.with_request_state_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.GetPromptRequestParams) (request_state : T0) (e : Error)
    (h_request_state_into : coreconvertIntoT0StringInst.into request_state = fail e) :
    with_request_state coreconvertIntoT0StringInst self request_state = fail e :=
  rmcp.model.GetPromptRequestParams.with_request_state_fail coreconvertIntoT0StringInst self
    request_state e h_request_state_into

/--
info: 'Theorems.model.GetPromptRequestParams.with_request_state_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptRequestParams.with_request_state_fail

end rmcp.model.GetPromptRequestParams

namespace rmcp.model.SetLevelRequestParams

/-- **Spec theorem for `rmcp::model::SetLevelRequestParams::new`** (RP41)

Exactly the struct of upstream lines 2770–2772 (patched 2817–2819): `meta` `None`, `level` the
argument (any of the eight levels, RPR12). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SetLevelRequestParams.new (level : model.LoggingLevel) :
    new level ⦃ (result : model.SetLevelRequestParams) =>
      result = { «meta» := none, level } ⦄ :=
  rmcp.model.SetLevelRequestParams.new_spec level

/--
info: 'Theorems.model.SetLevelRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SetLevelRequestParams.new

end rmcp.model.SetLevelRequestParams

namespace rmcp.model.LoggingMessageNotificationParam

/-- **Spec theorem for `rmcp::model::LoggingMessageNotificationParam::new`** (RP42)

Exactly the struct of upstream lines 2815–2822 (patched 2862–2869): `level` and `data` the
arguments unchanged (any `Value`, `null` included), `logger` and `meta` `None` (RPR12). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.LoggingMessageNotificationParam.new (level : model.LoggingLevel)
    (data : serde_json.value.Value) :
    new level data ⦃ (result : model.LoggingMessageNotificationParam) =>
      result = { level, logger := none, data, «meta» := none } ⦄ :=
  rmcp.model.LoggingMessageNotificationParam.new_spec level data

/--
info: 'Theorems.model.LoggingMessageNotificationParam.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.LoggingMessageNotificationParam.new

/-- **Spec theorem for `rmcp::model::LoggingMessageNotificationParam::with_logger`** (RP43)

`self` with `logger := Some(logger.into())`, every other field unchanged (upstream lines
2825–2828; patched 2872–2875; any text, replaces a previous logger, RPR12). Premise: the caller's
conversion returns `logger_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.LoggingMessageNotificationParam.with_logger {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.LoggingMessageNotificationParam) (logger : T0) (logger_string : String)
    (h_logger_into : coreconvertIntoT0StringInst.into logger = ok logger_string) :
    with_logger coreconvertIntoT0StringInst self logger ⦃
      (result : model.LoggingMessageNotificationParam) =>
      result = { self with logger := some logger_string } ⦄ :=
  rmcp.model.LoggingMessageNotificationParam.with_logger_spec coreconvertIntoT0StringInst self
    logger logger_string h_logger_into

/--
info: 'Theorems.model.LoggingMessageNotificationParam.with_logger' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.LoggingMessageNotificationParam.with_logger

/-- **RP43 failure companion**: if the caller's conversion fails with `e`, `with_logger` fails
with `e` (line 2826, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.LoggingMessageNotificationParam.with_logger_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.LoggingMessageNotificationParam) (logger : T0) (e : Error)
    (h_logger_into : coreconvertIntoT0StringInst.into logger = fail e) :
    with_logger coreconvertIntoT0StringInst self logger = fail e :=
  rmcp.model.LoggingMessageNotificationParam.with_logger_fail coreconvertIntoT0StringInst self
    logger e h_logger_into

/--
info: 'Theorems.model.LoggingMessageNotificationParam.with_logger_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.LoggingMessageNotificationParam.with_logger_fail

end rmcp.model.LoggingMessageNotificationParam

/-! ## Sampling API (O01–O45): `ToolChoice` (O01–O03), in source order -/

namespace rmcp.model.ToolChoice

/-- **Spec theorem for `rmcp::model::ToolChoice::auto`** (O01)

`ToolChoice { mode: Some(ToolChoiceMode::Auto) }` (upstream lines 2895–2899). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ToolChoice.auto :
    auto ⦃ (result : model.ToolChoice) =>
      result = { mode := some model.ToolChoiceMode.Auto } ⦄ :=
  rmcp.model.ToolChoice.auto_spec

/--
info: 'Theorems.model.ToolChoice.auto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ToolChoice.auto

/-- **Spec theorem for `rmcp::model::ToolChoice::required`** (O02)

`ToolChoice { mode: Some(ToolChoiceMode::Required) }` (upstream lines 2901–2905). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ToolChoice.required :
    required ⦃ (result : model.ToolChoice) =>
      result = { mode := some model.ToolChoiceMode.Required } ⦄ :=
  rmcp.model.ToolChoice.required_spec

/--
info: 'Theorems.model.ToolChoice.required' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ToolChoice.required

/-- **Spec theorem for `rmcp::model::ToolChoice::none`** (O03)

`ToolChoice { mode: Some(ToolChoiceMode::None) }` (upstream lines 2907–2911): the mode "must not
use tools" (line 2876), not the absent mode `{ mode: None }` of the derived `Default` (line 2881;
recorded behaviour OR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ToolChoice.none :
    model.ToolChoice.none ⦃ (result : model.ToolChoice) =>
      result = { mode := some model.ToolChoiceMode.None } ⦄ :=
  rmcp.model.ToolChoice.none_spec

/--
info: 'Theorems.model.ToolChoice.none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ToolChoice.none

end rmcp.model.ToolChoice

/-- M09 `into_vec`: `Single x` gives `[x]`, `Multiple v` gives `v`. -/
theorem Theorems.model.SamplingContent.into_vec {T : Type} (self : model.SamplingContent T) :
    rmcp.model.SamplingContent.into_vec self ⦃ (result : alloc.vec.Vec T) =>
      match self with
      | .Single x => result.val = [x]
      | .Multiple v => result = v ⦄ :=
  rmcp.model.SamplingContent.into_vec_spec self

/--
info: 'Theorems.model.SamplingContent.into_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.into_vec

/-- M10 `is_empty`: `false` for `Single _`; for `Multiple v`, `true` iff `v` is empty. -/
theorem Theorems.model.SamplingContent.is_empty {T : Type} (self : model.SamplingContent T) :
    rmcp.model.SamplingContent.is_empty self ⦃ (result : Bool) =>
      match self with
      | .Single _ => result = false
      | .Multiple v => (result = true ↔ v.val = []) ⦄ :=
  rmcp.model.SamplingContent.is_empty_spec self

/--
info: 'Theorems.model.SamplingContent.is_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.is_empty

/-- M11 `len`: 1 for `Single _`, `v.length` for `Multiple v`. -/
theorem Theorems.model.SamplingContent.len {T : Type} (self : model.SamplingContent T) :
    rmcp.model.SamplingContent.len self ⦃ (result : Usize) =>
      match self with
      | .Single _ => result.val = 1
      | .Multiple v => result.val = v.val.length ⦄ :=
  rmcp.model.SamplingContent.len_spec self

/--
info: 'Theorems.model.SamplingContent.len' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.len

/-! ## Sampling API (O01–O45): `Default for SamplingContent` (O04) -/

namespace rmcp.model.SamplingContent

/-- **Spec theorem for `rmcp::model::SamplingContent::default`** (O04)

`SamplingContent::Multiple(Vec::new())`, the empty content (upstream lines 2950–2954; recorded
behaviour OR11). Generic in `T`. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingContent.Insts.CoreDefaultDefault.default (T : Type) :
    Insts.CoreDefaultDefault.default T ⦃ (result : model.SamplingContent T) =>
      result = .Multiple (alloc.vec.Vec.new T) ⦄ :=
  rmcp.model.SamplingContent.Insts.CoreDefaultDefault.default_spec T

/--
info: 'Theorems.model.SamplingContent.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.Insts.CoreDefaultDefault.default

end rmcp.model.SamplingContent

/-- M12 `first`: `some x` for `Single x`, the head of `v` for `Multiple v`. -/
theorem Theorems.model.SamplingContent.first {T : Type} (self : model.SamplingContent T) :
    rmcp.model.SamplingContent.first self ⦃ (result : Option T) =>
      match self with
      | .Single x => result = some x
      | .Multiple v => result = v.val.head? ⦄ :=
  rmcp.model.SamplingContent.first_spec self

/--
info: 'Theorems.model.SamplingContent.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.first

/-! ## Sampling API (O01–O45): O06–O41, in source order -/

namespace rmcp.model.SamplingMessageContentBlock

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::as_text`** (O06)

`Some(text)` for `Text(text)`, `None` for every other variant (upstream lines 2977–2982). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.as_text
    (self : model.SamplingMessageContentBlock) :
    as_text self ⦃ (result : Option model.content.TextContent) =>
      result =
        match self with
        | .Text text => some text
        | _ => none ⦄ :=
  rmcp.model.SamplingMessageContentBlock.as_text_spec self

/--
info: 'Theorems.model.SamplingMessageContentBlock.as_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.as_text

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::as_tool_use`** (O07)

`Some(tool_use)` for `ToolUse(tool_use)`, `None` for every other variant (upstream lines
2985–2990). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.as_tool_use
    (self : model.SamplingMessageContentBlock) :
    as_tool_use self ⦃ (result : Option model.content.ToolUseContent) =>
      result =
        match self with
        | .ToolUse tool_use => some tool_use
        | _ => none ⦄ :=
  rmcp.model.SamplingMessageContentBlock.as_tool_use_spec self

/--
info: 'Theorems.model.SamplingMessageContentBlock.as_tool_use' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.as_tool_use

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::as_tool_result`** (O08)

`Some(tool_result)` for `ToolResult(tool_result)`, `None` for every other variant (upstream lines
2993–2998). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.as_tool_result
    (self : model.SamplingMessageContentBlock) :
    as_tool_result self ⦃ (result : Option model.content.ToolResultContent) =>
      result =
        match self with
        | .ToolResult tool_result => some tool_result
        | _ => none ⦄ :=
  rmcp.model.SamplingMessageContentBlock.as_tool_result_spec self

/--
info: 'Theorems.model.SamplingMessageContentBlock.as_tool_result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.as_tool_result

end rmcp.model.SamplingMessageContentBlock

namespace rmcp.model.SamplingContent

/-- **Spec theorem for `rmcp::model::SamplingContent::from`** (`From<T>`, O09)

`SamplingContent::Single(item)` (upstream lines 3001–3005). Generic in `T`: for `T` a vector
type, `From<T>` (not `From<Vec<T>>`) gives a `Single` holding the vector when the caller names
this impl. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingContent.Insts.CoreConvertFrom.from {T : Type} (item : T) :
    Insts.CoreConvertFrom.from item ⦃ (result : model.SamplingContent T) =>
      result = .Single item ⦄ :=
  rmcp.model.SamplingContent.Insts.CoreConvertFrom.from_spec item

/--
info: 'Theorems.model.SamplingContent.Insts.CoreConvertFrom.from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.Insts.CoreConvertFrom.from

/-- **Spec theorem for `rmcp::model::SamplingContent::from`** (`From<Vec<T>>`, O10)

`SamplingContent::Multiple(items)`, the vector unchanged (upstream lines 3007–3011). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingContent.Insts.CoreConvertFromVec.from
    {T : Type} (items : alloc.vec.Vec T) :
    Insts.CoreConvertFromVec.from items ⦃ (result : model.SamplingContent T) =>
      result = .Multiple items ⦄ :=
  rmcp.model.SamplingContent.Insts.CoreConvertFromVec.from_spec items

/--
info: 'Theorems.model.SamplingContent.Insts.CoreConvertFromVec.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.Insts.CoreConvertFromVec.from

end rmcp.model.SamplingContent

namespace rmcp.model.SamplingMessage

/-- **Spec theorem for `rmcp::model::SamplingMessage::new_multiple`** (O15)

`SamplingMessage { role, content: SamplingContent::Multiple(contents), meta: None }` (upstream
lines 3077–3083), the vector unchanged (also empty, OR5). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.SamplingMessage.new_multiple (role : model.Role)
    (contents : alloc.vec.Vec model.SamplingMessageContentBlock) :
    new_multiple role contents ⦃ (result : model.SamplingMessage) =>
      result = { role, content := .Multiple contents, «meta» := none } ⦄ :=
  rmcp.model.SamplingMessage.new_multiple_spec role contents

/--
info: 'Theorems.model.SamplingMessage.new_multiple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.new_multiple

/-- **Spec theorem for `rmcp::model::SamplingMessage::user_text`** (O16)

`SamplingMessage::new(Role::User, SamplingMessageContentBlock::text(text))` (upstream lines
3085–3087): role `User`, one item `Text { text: text_string, meta: None, annotations: None }`
(`TextContent::new`, `model/content.rs` lines 38–44), no meta. Premise: the caller's conversion
returns `text_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessage.user_text
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    user_text coreconvertIntoT0StringInst text ⦃ (result : model.SamplingMessage) =>
      result =
        { role := .User,
          content := .Single (.Text { text := text_string, «meta» := none, annotations := none }),
          «meta» := none } ⦄ :=
  rmcp.model.SamplingMessage.user_text_spec coreconvertIntoT0StringInst text text_string h_text_into

/--
info: 'Theorems.model.SamplingMessage.user_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.user_text

/-- **O16 failure companion**: if the caller's conversion fails with `e`, `user_text` fails with
`e`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessage.user_text_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (text : T0) (e : Error) (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    user_text coreconvertIntoT0StringInst text = fail e :=
  rmcp.model.SamplingMessage.user_text_fail coreconvertIntoT0StringInst text e h_text_into

/--
info: 'Theorems.model.SamplingMessage.user_text_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.user_text_fail

/-- **Spec theorem for `rmcp::model::SamplingMessage::assistant_text`** (O17)

`SamplingMessage::new(Role::Assistant, SamplingMessageContentBlock::text(text))` (upstream lines
3089–3091): role `Assistant`, one item `Text { text: text_string, meta: None, annotations: None }`
(`TextContent::new`, `model/content.rs` lines 38–44), no meta. Premise: the caller's conversion
returns `text_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessage.assistant_text {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (text : T0) (text_string : String)
    (h_text_into : coreconvertIntoT0StringInst.into text = ok text_string) :
    assistant_text coreconvertIntoT0StringInst text ⦃ (result : model.SamplingMessage) =>
      result =
        { role := .Assistant,
          content := .Single (.Text { text := text_string, «meta» := none, annotations := none }),
          «meta» := none } ⦄ :=
  rmcp.model.SamplingMessage.assistant_text_spec coreconvertIntoT0StringInst text text_string
    h_text_into

/--
info: 'Theorems.model.SamplingMessage.assistant_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.assistant_text

/-- **O17 failure companion**: if the caller's conversion fails with `e`, `assistant_text` fails
with `e`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessage.assistant_text_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (text : T0) (e : Error)
    (h_text_into : coreconvertIntoT0StringInst.into text = fail e) :
    assistant_text coreconvertIntoT0StringInst text = fail e :=
  rmcp.model.SamplingMessage.assistant_text_fail coreconvertIntoT0StringInst text e h_text_into

/--
info: 'Theorems.model.SamplingMessage.assistant_text_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.assistant_text_fail

/-- **Spec theorem for `rmcp::model::SamplingMessage::user_tool_result`** (O18)

`SamplingMessage::new(Role::User, SamplingMessageContentBlock::tool_result(tool_use_id, content))`
(upstream lines 3093–3098): role `User`, one item `ToolResult { meta: None, tool_use_id:
tool_use_id_string, content, structured_content: None, is_error: None }` (`ToolResultContent::new`,
`model/content.rs` lines 227–235), no meta. Premise: the conversion returns `tool_use_id_string`
(caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessage.user_tool_result {T0 : Type}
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
          «meta» := none } ⦄ :=
  rmcp.model.SamplingMessage.user_tool_result_spec coreconvertIntoT0StringInst tool_use_id content
    tool_use_id_string h_tool_use_id_into

/--
info: 'Theorems.model.SamplingMessage.user_tool_result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.user_tool_result

/-- **O18 failure companion**: if the conversion of `tool_use_id` fails with `e`,
`user_tool_result` fails with `e`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessage.user_tool_result_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (tool_use_id : T0)
    (content : alloc.vec.Vec model.content.ContentBlock) (e : Error)
    (h_tool_use_id_into : coreconvertIntoT0StringInst.into tool_use_id = fail e) :
    user_tool_result coreconvertIntoT0StringInst tool_use_id content = fail e :=
  rmcp.model.SamplingMessage.user_tool_result_fail coreconvertIntoT0StringInst tool_use_id content e
    h_tool_use_id_into

/--
info: 'Theorems.model.SamplingMessage.user_tool_result_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.user_tool_result_fail

/-- **Spec theorem for `rmcp::model::SamplingMessage::assistant_tool_use`** (O19)

`SamplingMessage::new(Role::Assistant, SamplingMessageContentBlock::tool_use(id, name, input))`
(upstream lines 3100–3109): role `Assistant`, one item `ToolUse { id: id_string, name:
name_string, input, meta: None }` (`ToolUseContent::new`, `model/content.rs` lines 216–223, `id`
converted before `name`), no meta. Premises: the two conversions return `id_string`,
`name_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessage.assistant_tool_use {T0 T1 : Type}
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
          «meta» := none } ⦄ :=
  rmcp.model.SamplingMessage.assistant_tool_use_spec coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst id «name» input id_string name_string h_id_into h_name_into

/--
info: 'Theorems.model.SamplingMessage.assistant_tool_use' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.assistant_tool_use

/-- **O19 failure companion (`id`)**: if the conversion of `id` fails with `e`,
`assistant_tool_use` fails with `e` (`id` first; `name` is not converted). Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.SamplingMessage.assistant_tool_use_fail_id {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = fail e) :
    assistant_tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input =
      fail e :=
  rmcp.model.SamplingMessage.assistant_tool_use_fail_id coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst id «name» input e h_id_into

/--
info: 'Theorems.model.SamplingMessage.assistant_tool_use_fail_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.assistant_tool_use_fail_id

/-- **O19 failure companion (`name`)**: if `id` converts and the conversion of `name` fails with
`e`, `assistant_tool_use` fails with `e`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessage.assistant_tool_use_fail_name {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) (id : T0) («name» : T1)
    (input : serde_json.map.Map String serde_json.value.Value) (id_string : String) (e : Error)
    (h_id_into : coreconvertIntoT0StringInst.into id = ok id_string)
    (h_name_into : coreconvertIntoT1StringInst.into «name» = fail e) :
    assistant_tool_use coreconvertIntoT0StringInst coreconvertIntoT1StringInst id «name» input =
      fail e :=
  rmcp.model.SamplingMessage.assistant_tool_use_fail_name coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst id «name» input id_string e h_id_into h_name_into

/--
info: 'Theorems.model.SamplingMessage.assistant_tool_use_fail_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessage.assistant_tool_use_fail_name

end rmcp.model.SamplingMessage

namespace rmcp.model.SamplingMessageContentBlock

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::from`** (`From<TextContent>`,
O20)

`SamplingMessageContentBlock::Text(text)`, the content unchanged (upstream lines 3112–3116). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromTextContent.from
    (text : model.content.TextContent) :
    Insts.CoreConvertFromTextContent.from text ⦃ (result : model.SamplingMessageContentBlock) =>
      result = .Text text ⦄ :=
  rmcp.model.SamplingMessageContentBlock.Insts.CoreConvertFromTextContent.from_spec text

/--
info: 'Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromTextContent.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromTextContent.from

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::from`** (`From<String>`, O21)

`SamplingMessageContentBlock::text(text)` (upstream lines 3119–3123), with the identity
`Into<String>` of `String`: `Text { text, meta: None, annotations: None }`. No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromString.from
    (text : String) :
    Insts.CoreConvertFromString.from text ⦃ (result : model.SamplingMessageContentBlock) =>
      result = .Text { text, «meta» := none, annotations := none } ⦄ :=
  rmcp.model.SamplingMessageContentBlock.Insts.CoreConvertFromString.from_spec text

/--
info: 'Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromString.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromString.from

/-- **Spec theorem for `rmcp::model::SamplingMessageContentBlock::from`** (`From<&str>`, O22)

`SamplingMessageContentBlock::text(text)` (upstream lines 3125–3129), with the `Into<String>` of
`&str` (`From<&str> for String`): `Text { text: text_string, meta: None, annotations: None }` for
the string `text_string` whose UTF-8 bytes `text` holds. Premise (U): `text.val = utf8Bytes
text_string` (every Rust `&str` is UTF-8). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from
    (text : Str) (text_string : String)
    (h_utf8 : text.val = utf8Bytes text_string) :
    Insts.CoreConvertFromShared0Str.from text ⦃ (result : model.SamplingMessageContentBlock) =>
      result = .Text { text := text_string, «meta» := none, annotations := none } ⦄ :=
  rmcp.model.SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from_spec text text_string
    h_utf8

/--
info: 'Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from

/-- **O22 failure companion (Lean only)**: if the bytes of `text` are the UTF-8 encoding of no
string (no Rust `&str` is like that), the model of `From<&str> for String` fails with `undef`, so
`from` does. Premise (Ū). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from_fail
    (text : Str)
    (h_utf8 : ∀ s : String, text.val ≠ utf8Bytes s) :
    Insts.CoreConvertFromShared0Str.from text = fail .undef :=
  rmcp.model.SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from_fail text h_utf8

/--
info: 'Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from_fail

end rmcp.model.SamplingMessageContentBlock

namespace rmcp.model.SamplingContentSamplingMessageContentBlock

/-- **Spec theorem for `rmcp::model::SamplingContent::try_from`** (`TryFrom<ContentBlock> for
SamplingContent<SamplingMessageContentBlock>`, O24)

`Ok(SamplingContent::Single(content.try_into()?))` (upstream lines 3149–3155): the result of O23
wrapped in `Single`, its error passed on unchanged: `Text`, `Image`, `Audio` become a one-item
content; `Resource` and `ResourceLink` give O23's errors (recorded behaviour OR9). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.SamplingContentSamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from
    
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
          .Err (toStr "ResourceLink content is not supported in sampling messages") ⦄ :=
  rmcp.model.SamplingContentSamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from_spec
    content

/--
info: 'Theorems.model.SamplingContentSamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContentSamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from

end rmcp.model.SamplingContentSamplingMessageContentBlock

namespace rmcp.model.CreateMessageRequestParams

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::new`** (O25)

Exactly the struct of upstream lines 3241–3255: `messages` and `max_tokens` the arguments,
unchanged (not checked: no messages, `max_tokens` 0 are accepted, OR5), every other field
(`meta`, `model_preferences`, `system_prompt`, `include_context`, `temperature`,
`stop_sequences`, `metadata`, `tools`, `tool_choice`) `None`. No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.new
    (messages : alloc.vec.Vec model.SamplingMessage) (max_tokens : Std.U32) :
    new messages max_tokens ⦃ (result : model.CreateMessageRequestParams) =>
      result =
        { «meta» := none, messages, model_preferences := none, system_prompt := none,
          include_context := none, temperature := none, max_tokens, stop_sequences := none,
          metadata := none, tools := none, tool_choice := none } ⦄ :=
  rmcp.model.CreateMessageRequestParams.new_spec messages max_tokens

/--
info: 'Theorems.model.CreateMessageRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.new

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_model_preferences`** (O26)

`self` with `model_preferences := Some(model_preferences)`, every other field unchanged (upstream
lines 3258–3261; replaces a previous value, OR7). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.with_model_preferences
    (self : model.CreateMessageRequestParams)
    (model_preferences : model.ModelPreferences) :
    with_model_preferences self model_preferences ⦃
      (result : model.CreateMessageRequestParams) =>
      result = { self with model_preferences := some model_preferences } ⦄ :=
  rmcp.model.CreateMessageRequestParams.with_model_preferences_spec self model_preferences

/--
info: 'Theorems.model.CreateMessageRequestParams.with_model_preferences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.with_model_preferences

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_system_prompt`** (O27)

`self` with `system_prompt := Some(system_prompt.into())`, every other field unchanged (upstream
lines 3264–3267). Premise: the caller's conversion returns `system_prompt_string` (caller code).
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.with_system_prompt {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.CreateMessageRequestParams) (system_prompt : T0) (system_prompt_string : String)
    (h_system_prompt_into :
      coreconvertIntoT0StringInst.into system_prompt = ok system_prompt_string) :
    with_system_prompt coreconvertIntoT0StringInst self system_prompt ⦃
      (result : model.CreateMessageRequestParams) =>
      result = { self with system_prompt := some system_prompt_string } ⦄ :=
  rmcp.model.CreateMessageRequestParams.with_system_prompt_spec coreconvertIntoT0StringInst self
    system_prompt system_prompt_string h_system_prompt_into

/--
info: 'Theorems.model.CreateMessageRequestParams.with_system_prompt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.with_system_prompt

/-- **O27 failure companion**: if the caller's conversion fails with `e`, `with_system_prompt`
fails with `e` (line 3265, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.with_system_prompt_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.CreateMessageRequestParams) (system_prompt : T0) (e : Error)
    (h_system_prompt_into : coreconvertIntoT0StringInst.into system_prompt = fail e) :
    with_system_prompt coreconvertIntoT0StringInst self system_prompt = fail e :=
  rmcp.model.CreateMessageRequestParams.with_system_prompt_fail coreconvertIntoT0StringInst self
    system_prompt e h_system_prompt_into

/--
info: 'Theorems.model.CreateMessageRequestParams.with_system_prompt_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.with_system_prompt_fail

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_include_context`** (O28)

`self` with `include_context := Some(include_context)`, every other field unchanged (upstream
lines 3270–3273). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.with_include_context
    (self : model.CreateMessageRequestParams)
    (include_context : model.ContextInclusion) :
    with_include_context self include_context ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with include_context := some include_context } ⦄ :=
  rmcp.model.CreateMessageRequestParams.with_include_context_spec self include_context

/--
info: 'Theorems.model.CreateMessageRequestParams.with_include_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.with_include_context

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_temperature`** (O29)

`self` with `temperature := Some(temperature)`, the `f32` stored unchanged and unchecked (any
value, also NaN or outside the documented 0.0 to 1.0 of line 3207; recorded behaviour OR7), every
other field unchanged (upstream lines 3276–3279). `F32` is abstract (decisions OD5, XD3): the
statement says which field is set to which value, nothing about the float. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.with_temperature
    (self : model.CreateMessageRequestParams) (temperature : F32) :
    with_temperature self temperature ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with temperature := some temperature } ⦄ :=
  rmcp.model.CreateMessageRequestParams.with_temperature_spec self temperature

/--
info: 'Theorems.model.CreateMessageRequestParams.with_temperature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.with_temperature

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_stop_sequences`** (O30)

`self` with `stop_sequences := Some(stop_sequences)`, the vector unchanged (an empty one gives
`Some([])`, OR7), every other field unchanged (upstream lines 3282–3285). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.with_stop_sequences
    (self : model.CreateMessageRequestParams)
    (stop_sequences : alloc.vec.Vec String) :
    with_stop_sequences self stop_sequences ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with stop_sequences := some stop_sequences } ⦄ :=
  rmcp.model.CreateMessageRequestParams.with_stop_sequences_spec self stop_sequences

/--
info: 'Theorems.model.CreateMessageRequestParams.with_stop_sequences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.with_stop_sequences

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_metadata`** (O31)

`self` with `metadata := Some(metadata)`, every other field unchanged (upstream lines
3288–3291). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.with_metadata
    (self : model.CreateMessageRequestParams)
    (metadata : serde_json.value.Value) :
    with_metadata self metadata ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with metadata := some metadata } ⦄ :=
  rmcp.model.CreateMessageRequestParams.with_metadata_spec self metadata

/--
info: 'Theorems.model.CreateMessageRequestParams.with_metadata' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.with_metadata

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_tools`** (O32)

`self` with `tools := Some(tools)`, the vector unchanged (an empty one gives `Some([])`, OR7),
every other field unchanged (upstream lines 3294–3297). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.with_tools
    (self : model.CreateMessageRequestParams)
    (tools : alloc.vec.Vec model.tool.Tool) :
    with_tools self tools ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with tools := some tools } ⦄ :=
  rmcp.model.CreateMessageRequestParams.with_tools_spec self tools

/--
info: 'Theorems.model.CreateMessageRequestParams.with_tools' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.with_tools

/-- **Spec theorem for `rmcp::model::CreateMessageRequestParams::with_tool_choice`** (O33)

`self` with `tool_choice := Some(tool_choice)`, every other field unchanged (upstream lines
3300–3303). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.with_tool_choice
    (self : model.CreateMessageRequestParams)
    (tool_choice : model.ToolChoice) :
    with_tool_choice self tool_choice ⦃ (result : model.CreateMessageRequestParams) =>
      result = { self with tool_choice := some tool_choice } ⦄ :=
  rmcp.model.CreateMessageRequestParams.with_tool_choice_spec self tool_choice

/--
info: 'Theorems.model.CreateMessageRequestParams.with_tool_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.with_tool_choice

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
theorem _root_.Theorems.model.CreateMessageRequestParams.validate
    (self : model.CreateMessageRequestParams)
    (h_fits : ValidateFits self.messages.val) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = validateResult self.messages.val ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_spec self h_fits

/--
info: 'Theorems.model.CreateMessageRequestParams.validate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate

/-- **O34, the `Ok` case**: `validate` returns `Ok(())` exactly when no message has a role or
mixing error and the balance pass from no pending id neither stops at an unmatched id nor leaves
an id pending. Premise (V), as `validate_spec`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_eq_ok_iff
    (self : model.CreateMessageRequestParams)
    (h_fits : ValidateFits self.messages.val) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      (result = .Ok () ↔
        messagesError self.messages.val = none ∧
          collectPending [] self.messages.val = ([], none)) ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_eq_ok_iff self h_fits

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_eq_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_eq_ok_iff

/-- **O34 failure companion (pending ids, Lean only)**: if no message has a role or mixing error
and the pending ids do not fit (`¬ PendingFits`: some `Assistant` message's pushes, before the
pass stops, take the pending vector past `usize::MAX` entries), `validate` fails with
`maximumSizeExceeded` (the `Vec::push` of the Aeneas library; no Rust value gets there).
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_fail_pending
    (self : model.CreateMessageRequestParams)
    (h_messages : messagesError self.messages.val = none)
    (h_pending : ¬ PendingFits [] self.messages.val) :
    validate self = fail .maximumSizeExceeded :=
  rmcp.model.CreateMessageRequestParams.validate_fail_pending self h_messages h_pending

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_fail_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_fail_pending

/-- **O34 failure companion (unmatched id over `usize::MAX` bytes, Lean only)**: if no message has
a role or mixing error, the pending ids fit, and the balance pass stops at an unmatched id of more
than `usize::MAX` UTF-8 bytes, `validate` fails with `maximumSizeExceeded` (the `String` deref of
`&tr.tool_use_id`; no Rust `String` gets there). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_fail_unmatched_id
    (self : model.CreateMessageRequestParams) (id : String)
    (h_messages : messagesError self.messages.val = none)
    (h_pending : PendingFits [] self.messages.val)
    (h_unmatched : (collectPending [] self.messages.val).2 = some id)
    (h_id : ¬ UsizeFits id) :
    validate self = fail .maximumSizeExceeded :=
  rmcp.model.CreateMessageRequestParams.validate_fail_unmatched_id self id h_messages h_pending
    h_unmatched h_id

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_fail_unmatched_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_fail_unmatched_id

/-- **O34 failure companion (unmatched text over `isize::MAX` bytes)**: as
`validate_fail_unmatched_id`, but with an id of at most `usize::MAX` bytes whose unmatched text has
more than `isize::MAX` bytes: `validate` fails with `panic` (the models' `ExtModel.growString`,
which panics when the text would exceed `isize::MAX` bytes; Rust's amortized growth may panic
earlier, which is not modelled; such an id has at least `2^61` bytes, outside the size convention of
the models). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_fail_unmatched_message
    (self : model.CreateMessageRequestParams) (id : String)
    (h_messages : messagesError self.messages.val = none)
    (h_pending : PendingFits [] self.messages.val)
    (h_unmatched : (collectPending [] self.messages.val).2 = some id)
    (h_id : UsizeFits id) (h_message : ¬ MessageFits (unmatchedMessage id)) :
    validate self = fail .panic :=
  rmcp.model.CreateMessageRequestParams.validate_fail_unmatched_message self id h_messages h_pending
    h_unmatched h_id h_message

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_fail_unmatched_message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_fail_unmatched_message

/-- **O34 failure companion (balance text over `isize::MAX` bytes)**: if no message has a role or
mixing error, the pending ids fit, and the balance pass ends without an unmatched id with the ids
`ids` pending, whose balance text has more than `isize::MAX` bytes (so `ids ≠ []`: the text of no id
is short), `validate` fails with `panic` (the models' `ExtModel.growString`, which panics when the
text would exceed `isize::MAX` bytes, reachable only with ids totalling at least about
`isize::MAX / 6` bytes (≈ `2^60.4`) or about `isize::MAX / 4` ids, far beyond the `2^57`-byte
address space of `x86_64-unknown-linux-gnu`, since `Debug` escapes a byte into up to 6; Rust's
amortized growth may panic earlier, which is not modelled). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_fail_unbalanced_message
    (self : model.CreateMessageRequestParams)
    (ids : List String)
    (h_messages : messagesError self.messages.val = none)
    (h_pending : PendingFits [] self.messages.val)
    (h_unbalanced : collectPending [] self.messages.val = (ids, none))
    (h_message : ¬ MessageFits (unbalancedMessage ids)) :
    validate self = fail .panic :=
  rmcp.model.CreateMessageRequestParams.validate_fail_unbalanced_message self ids h_messages
    h_pending h_unbalanced h_message

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_fail_unbalanced_message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_fail_unbalanced_message

end rmcp.model.CreateMessageRequestParams

namespace rmcp.model.ModelPreferences

/-- **Spec theorem for `rmcp::model::ModelPreferences::with_hints`** (O36)

`self` with `hints := Some(hints)`, every other field unchanged (upstream lines 3435–3438). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ModelPreferences.with_hints
    (self : model.ModelPreferences) (hints : alloc.vec.Vec model.ModelHint) :
    with_hints self hints ⦃ (result : model.ModelPreferences) =>
      result = { self with hints := some hints } ⦄ :=
  rmcp.model.ModelPreferences.with_hints_spec self hints

/--
info: 'Theorems.model.ModelPreferences.with_hints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ModelPreferences.with_hints

/-- **Spec theorem for `rmcp::model::ModelPreferences::with_cost_priority`** (O37)

`self` with `cost_priority := Some(cost_priority)`, the `f32` stored unchanged and unchecked (the
documented range 0.0 to 1.0, lines 3400, 3440, is not checked; OR7), every other field unchanged
(upstream lines 3441–3444). `F32` abstract (OD5): field selection only. No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.ModelPreferences.with_cost_priority
    (self : model.ModelPreferences) (cost_priority : F32) :
    with_cost_priority self cost_priority ⦃ (result : model.ModelPreferences) =>
      result = { self with cost_priority := some cost_priority } ⦄ :=
  rmcp.model.ModelPreferences.with_cost_priority_spec self cost_priority

/--
info: 'Theorems.model.ModelPreferences.with_cost_priority' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ModelPreferences.with_cost_priority

/-- **Spec theorem for `rmcp::model::ModelPreferences::with_speed_priority`** (O38)

`self` with `speed_priority := Some(speed_priority)`, unchanged and unchecked (lines 3407, 3446;
OR7), every other field unchanged (upstream lines 3447–3450). `F32` abstract (OD5). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ModelPreferences.with_speed_priority
    (self : model.ModelPreferences) (speed_priority : F32) :
    with_speed_priority self speed_priority ⦃ (result : model.ModelPreferences) =>
      result = { self with speed_priority := some speed_priority } ⦄ :=
  rmcp.model.ModelPreferences.with_speed_priority_spec self speed_priority

/--
info: 'Theorems.model.ModelPreferences.with_speed_priority' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ModelPreferences.with_speed_priority

/-- **Spec theorem for `rmcp::model::ModelPreferences::with_intelligence_priority`** (O39)

`self` with `intelligence_priority := Some(intelligence_priority)`, unchanged and unchecked
(lines 3414, 3452; OR7), every other field unchanged (upstream lines 3453–3456). `F32` abstract
(OD5). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ModelPreferences.with_intelligence_priority
    (self : model.ModelPreferences)
    (intelligence_priority : F32) :
    with_intelligence_priority self intelligence_priority ⦃ (result : model.ModelPreferences) =>
      result = { self with intelligence_priority := some intelligence_priority } ⦄ :=
  rmcp.model.ModelPreferences.with_intelligence_priority_spec self intelligence_priority

/--
info: 'Theorems.model.ModelPreferences.with_intelligence_priority' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ModelPreferences.with_intelligence_priority

/-- **Spec theorem for `rmcp::model::ModelPreferences::default`** (O40)

`Self::new()` (upstream lines 3459–3463): every field `None`. No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.ModelPreferences.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ModelPreferences) =>
      result =
        { hints := none, cost_priority := none, speed_priority := none,
          intelligence_priority := none } ⦄ :=
  rmcp.model.ModelPreferences.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.ModelPreferences.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ModelPreferences.Insts.CoreDefaultDefault.default

end rmcp.model.ModelPreferences

namespace rmcp.model.ModelHint

/-- **Spec theorem for `rmcp::model::ModelHint::new`** (O41)

`ModelHint { name: Some(name.into()) }` (upstream lines 3484–3488; any text, also empty).
Premise: the caller's conversion returns `name_string` (caller code). Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.ModelHint.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (name_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst «name» ⦃ (result : model.ModelHint) =>
      result = { «name» := some name_string } ⦄ :=
  rmcp.model.ModelHint.new_spec coreconvertIntoT0StringInst «name» name_string h_name_into

/--
info: 'Theorems.model.ModelHint.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ModelHint.new

/-- **O41 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ModelHint.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst «name» = fail e :=
  rmcp.model.ModelHint.new_fail coreconvertIntoT0StringInst «name» e h_name_into

/--
info: 'Theorems.model.ModelHint.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ModelHint.new_fail

end rmcp.model.ModelHint

namespace rmcp.model.CompletionContext

/-- **Spec theorem for `rmcp::model::CompletionContext::new`** (F01)

The context without arguments, `{arguments: None}` (`Self::default()`, line 3512; the derived
`Default`, line 3499, gives `None` for the `Option` field, lines 3505–3506). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionContext.new :
    new ⦃ (result : model.CompletionContext) =>
      result = { arguments := none } ⦄ :=
  rmcp.model.CompletionContext.new_spec

/--
info: 'Theorems.model.CompletionContext.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionContext.new

/-- **Spec theorem for `rmcp::model::CompletionContext::with_arguments`** (F02)

`{arguments: Some(arguments)}`, the map unchanged, also when it is empty (lines 3516–3520; R6).
No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionContext.with_arguments
    (arguments : std.collections.hash.map.HashMap String String std.hash.random.RandomState
      alloc.alloc.Global) :
    with_arguments arguments ⦃ (result : model.CompletionContext) =>
      result = { arguments := some arguments } ⦄ :=
  rmcp.model.CompletionContext.with_arguments_spec arguments

/--
info: 'Theorems.model.CompletionContext.with_arguments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionContext.with_arguments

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
theorem _root_.Theorems.model.CompletionContext.get_argument
    (self : model.CompletionContext) («name» : Str)
    (h_size : ∀ m, self.arguments = some m →
      ∀ e ∈ m.entries.takeWhile (fun e => !decide (Defs.utf8Bytes e.1 = «name».val)),
        Defs.Skill.UsizeFits e.1) :
    get_argument self «name» ⦃ (result : Option String) =>
      match self.arguments with
      | none => result = none
      | some m =>
        result = (m.entries.find? (fun e => decide (Defs.utf8Bytes e.1 = «name».val))).map
          Prod.snd ⦄ :=
  rmcp.model.CompletionContext.get_argument_spec self «name» h_size

/--
info: 'Theorems.model.CompletionContext.get_argument' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionContext.get_argument

/-- **F03, failing case**: if `arguments` is `Some(m)` and a key that the lookup borrows before the
first key equal to `name` has more than `Usize.max` UTF-8 bytes, `get_argument` gives `fail
maximumSizeExceeded` (the `Borrow<str>` model of that key; Lean only, no Rust `String` is that
long). With `get_argument_spec` this covers every input. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionContext.get_argument_fail
    (self : model.CompletionContext) («name» : Str)
    (m : std.collections.hash.map.HashMap String String std.hash.random.RandomState
      alloc.alloc.Global)
    (h_arguments : self.arguments = some m)
    (h_big : ∃ e ∈ m.entries.takeWhile (fun e => !decide (Defs.utf8Bytes e.1 = «name».val)),
      ¬ Defs.Skill.UsizeFits e.1) :
    get_argument self «name» = fail .maximumSizeExceeded :=
  rmcp.model.CompletionContext.get_argument_fail self «name» m h_arguments h_big

/--
info: 'Theorems.model.CompletionContext.get_argument_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionContext.get_argument_fail

/-- **F03 under "every key fits"**: the result of `get_argument_spec` (line 3524) when every key
of the map has at most `usize::MAX` UTF-8 bytes (`Defs.Skill.UsizeFits`, the premise form of
J07/J08 and `Defs.Meta.KeysFit`), which every Rust map meets. A corollary of `get_argument_spec`:
the premise implies its `h_size` (the `takeWhile` entries are entries of `m`). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionContext.get_argument_of_keys_fit
    (self : model.CompletionContext) («name» : Str)
    (h_size : ∀ m, self.arguments = some m → ∀ e ∈ m.entries, Defs.Skill.UsizeFits e.1) :
    get_argument self «name» ⦃ (result : Option String) =>
      match self.arguments with
      | none => result = none
      | some m =>
        result = (m.entries.find? (fun e => decide (Defs.utf8Bytes e.1 = «name».val))).map
          Prod.snd ⦄ :=
  rmcp.model.CompletionContext.get_argument_spec_of_keys_fit self «name» h_size

/--
info: 'Theorems.model.CompletionContext.get_argument_of_keys_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionContext.get_argument_of_keys_fit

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
theorem _root_.Theorems.model.CompletionContext.get_argument_of_val_eq_utf8Bytes
    (self : model.CompletionContext) («name» : Str)
    (k : String) (h_name : «name».val = Defs.utf8Bytes k)
    (h_size : ∀ m, self.arguments = some m →
      ∀ e ∈ m.entries.takeWhile (fun e => !decide (e.1 = k)), Defs.Skill.UsizeFits e.1) :
    get_argument self «name» ⦃ (result : Option String) =>
      match self.arguments with
      | none => result = none
      | some m => result = (m.entries.find? (fun e => decide (e.1 = k))).map Prod.snd ⦄ :=
  rmcp.model.CompletionContext.get_argument_spec_of_val_eq_utf8Bytes self «name» k h_name h_size

/--
info: 'Theorems.model.CompletionContext.get_argument_of_val_eq_utf8Bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionContext.get_argument_of_val_eq_utf8Bytes

/-- **Spec theorem for `rmcp::model::CompletionContext::has_arguments`** (F04)

`true` exactly when `arguments` is `Some(m)` with `m` non-empty
(`self.arguments.as_ref().is_some_and(|args| !args.is_empty())`, line 3529); `Some` of the empty
map gives `false`, as `None` does (R6). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionContext.has_arguments (self : model.CompletionContext) :
    has_arguments self ⦃ (result : Bool) =>
      (result = true ↔ ∃ m, self.arguments = some m ∧ m.entries ≠ []) ⦄ :=
  rmcp.model.CompletionContext.has_arguments_spec self

/--
info: 'Theorems.model.CompletionContext.has_arguments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionContext.has_arguments

end rmcp.model.CompletionContext

namespace rmcp.model.CompleteRequestParams

/-- **Spec theorem for `rmcp::model::CompleteRequestParams::new`** (F05)

Exactly the struct of lines 3560–3565: `meta` and `context` are `None`, `ref` and `argument`
unchanged. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompleteRequestParams.new
    (ref : model.Reference) (argument : model.ArgumentInfo) :
    new ref argument ⦃ (result : model.CompleteRequestParams) =>
      result = { «meta» := none, ref, argument, context := none } ⦄ :=
  rmcp.model.CompleteRequestParams.new_spec ref argument

/--
info: 'Theorems.model.CompleteRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompleteRequestParams.new

/-- **Spec theorem for `rmcp::model::CompleteRequestParams::with_context`** (F06)

`self` with `context := Some(context)` (line 3570), replacing a previous context (R9); `meta`,
`ref`, `argument` unchanged. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompleteRequestParams.with_context
    (self : model.CompleteRequestParams)
    (context : model.CompletionContext) :
    with_context self context ⦃ (result : model.CompleteRequestParams) =>
      result = { self with context := some context } ⦄ :=
  rmcp.model.CompleteRequestParams.with_context_spec self context

/--
info: 'Theorems.model.CompleteRequestParams.with_context' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompleteRequestParams.with_context

end rmcp.model.CompleteRequestParams

namespace rmcp.model.CompletionInfo

/-- **Spec theorem for `rmcp::model::CompletionInfo::with_all_values`** (F08)

With at most 100 values: `Ok {values, total: Some(n), has_more: Some(false)}` where the `u32` `n`
is the number of values (lines 3619–3625: `Self::new(values)?`, then `total:
Some(completion.values.len() as u32)`, `has_more: Some(false)`, the values of `completion`); the
cast does not truncate (R8). With more: the `Err` of F07, unchanged by `?` (line 3620; `From<String>
for String` is the identity). Upstream lines 3619–3626; patched lines 3620–3627 (`?` 3621, cast
3623). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_all_values (values : alloc.vec.Vec String) :
    with_all_values values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      match result with
      | .Ok info =>
        values.val.length ≤ 100 ∧
          ∃ total : U32, total.val = values.val.length ∧
            info = { values, total := some total, has_more := some false }
      | .Err message =>
        100 < values.val.length ∧
          message = "Too many completion values: " ++ toString values.val.length ++
            " (max: 100)" ⦄ :=
  rmcp.model.CompletionInfo.with_all_values_spec values

/--
info: 'Theorems.model.CompletionInfo.with_all_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_all_values

/-- **F08 at 100 values**: `Ok {values, total: Some(100), has_more: Some(false)}`. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_all_values_of_length_eq_100
    (values : alloc.vec.Vec String)
    (h_length : values.val.length = 100) :
    with_all_values values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      result = .Ok { values, total := some 100#u32, has_more := some false } ⦄ :=
  rmcp.model.CompletionInfo.with_all_values_of_length_eq_100 values h_length

/--
info: 'Theorems.model.CompletionInfo.with_all_values_of_length_eq_100' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_all_values_of_length_eq_100

/-- **F08 at 101 values**: `Err("Too many completion values: 101 (max: 100)")`. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_all_values_of_length_eq_101
    (values : alloc.vec.Vec String)
    (h_length : values.val.length = 101) :
    with_all_values values ⦃ (result : core.result.Result model.CompletionInfo String) =>
      result = .Err "Too many completion values: 101 (max: 100)" ⦄ :=
  rmcp.model.CompletionInfo.with_all_values_of_length_eq_101 values h_length

/--
info: 'Theorems.model.CompletionInfo.with_all_values_of_length_eq_101' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_all_values_of_length_eq_101

/-- **Spec theorem for `rmcp::model::CompletionInfo::with_pagination`** (F09)

With at most 100 values: `Ok {values, total, has_more: Some(has_more)}`, with `total` and `has_more`
as given and not checked against the values or each other (lines 3629–3640; R1, bug H46). With more:
the `Err` of F07 (line 3634). Upstream lines 3629–3640; patched lines 3630–3641 (`?` 3635). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_pagination
    (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) :
    with_pagination values total has_more ⦃
      (result : core.result.Result model.CompletionInfo String) =>
      match result with
      | .Ok info =>
        values.val.length ≤ 100 ∧ info = { values, total, has_more := some has_more }
      | .Err message =>
        100 < values.val.length ∧
          message = "Too many completion values: " ++ toString values.val.length ++
            " (max: 100)" ⦄ :=
  rmcp.model.CompletionInfo.with_pagination_spec values total has_more

/--
info: 'Theorems.model.CompletionInfo.with_pagination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_pagination

/-- **F09 at 100 values**: `Ok {values, total, has_more: Some(has_more)}`. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_pagination_of_length_eq_100
    (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) (h_length : values.val.length = 100) :
    with_pagination values total has_more ⦃
      (result : core.result.Result model.CompletionInfo String) =>
      result = .Ok { values, total, has_more := some has_more } ⦄ :=
  rmcp.model.CompletionInfo.with_pagination_of_length_eq_100 values total has_more h_length

/--
info: 'Theorems.model.CompletionInfo.with_pagination_of_length_eq_100' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_pagination_of_length_eq_100

/-- **F09 at 101 values**: `Err("Too many completion values: 101 (max: 100)")`, whatever `total`
and `has_more`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_pagination_of_length_eq_101
    (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) (h_length : values.val.length = 101) :
    with_pagination values total has_more ⦃
      (result : core.result.Result model.CompletionInfo String) =>
      result = .Err "Too many completion values: 101 (max: 100)" ⦄ :=
  rmcp.model.CompletionInfo.with_pagination_of_length_eq_101 values total has_more h_length

/--
info: 'Theorems.model.CompletionInfo.with_pagination_of_length_eq_101' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_pagination_of_length_eq_101

/-- **Spec theorem for `rmcp::model::CompletionInfo::has_more_results`** (F10)

`true` exactly when `has_more` is `Some(true)`: `self.has_more.unwrap_or(false)` (line 3644), so
`None` reads as `false` (R3). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.has_more_results (self : model.CompletionInfo) :
    has_more_results self ⦃ (result : Bool) =>
      (result = true ↔ self.has_more = some true) ⦄ :=
  rmcp.model.CompletionInfo.has_more_results_spec self

/--
info: 'Theorems.model.CompletionInfo.has_more_results' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.has_more_results

/-- **Spec theorem for `rmcp::model::CompletionInfo::total_available`** (F11)

`total` (line 3649). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.total_available (self : model.CompletionInfo) :
    total_available self ⦃ (result : Option U32) =>
      result = self.total ⦄ :=
  rmcp.model.CompletionInfo.total_available_spec self

/--
info: 'Theorems.model.CompletionInfo.total_available' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.total_available

/-- **Spec theorem for `rmcp::model::CompletionInfo::validate`** (F12)

`Ok(())` exactly when there are at most 100 values (line 3654: `self.values.len() >
Self::MAX_VALUES`; line 3661); otherwise `Err` of the message of F07 for `self.values.len()` (lines
3655–3659, `prim::too_many_values_message`, hunk F1 of patch 15). `total` and `has_more` are not
read (R2, bug H47). Upstream lines 3653–3662; patched lines 3654–3662 (check 3655, `prim` call
3656–3659, `Ok(())` 3661; `prim` 3667–3671). Nothing in the SDK calls it (R11). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.validate (self : model.CompletionInfo) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      match result with
      | .Ok () => self.values.val.length ≤ 100
      | .Err message =>
        100 < self.values.val.length ∧
          message = "Too many completion values: " ++ toString self.values.val.length ++
            " (max: 100)" ⦄ :=
  rmcp.model.CompletionInfo.validate_spec self

/--
info: 'Theorems.model.CompletionInfo.validate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.validate

/-- **F12 at 100 values**: `Ok(())`, whatever `total` and `has_more` (R2, bug H47). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.validate_of_length_eq_100 (self : model.CompletionInfo)
    (h_length : self.values.val.length = 100) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Ok () ⦄ :=
  rmcp.model.CompletionInfo.validate_of_length_eq_100 self h_length

/--
info: 'Theorems.model.CompletionInfo.validate_of_length_eq_100' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.validate_of_length_eq_100

/-- **F12 at 101 values**: `Err("Too many completion values: 101 (max: 100)")` (the Rust test
`f15_completion_info_validate`). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.validate_of_length_eq_101 (self : model.CompletionInfo)
    (h_length : self.values.val.length = 101) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "Too many completion values: 101 (max: 100)" ⦄ :=
  rmcp.model.CompletionInfo.validate_of_length_eq_101 self h_length

/--
info: 'Theorems.model.CompletionInfo.validate_of_length_eq_101' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.validate_of_length_eq_101

end rmcp.model.CompletionInfo

namespace rmcp.model.CompleteResult

/-- **Spec theorem for `<rmcp::model::CompleteResult as Default>::default`** (F13)

`{result_type: Some(ResultType::COMPLETE), completion: {values: [], total: None, has_more: None},
meta: None}` (`Self::new(CompletionInfo::default())`, line 3689; the derived `Default` of
`CompletionInfo`, line 3586; `new`, lines 3696–3700; `ResultType::COMPLETE` is the borrowed
`"complete"`, line 1033), not the field-wise default (R7); the text of the result type is
`"complete"` (`Defs.Task.resultTypeBytes`, `Defs.Task.resultTypeComplete`, as Q12/Q14). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompleteResult.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.CompleteResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE,
          completion := { values := alloc.vec.Vec.new String, total := none, has_more := none },
          «meta» := none } ∧
      result.result_type.map Defs.Task.resultTypeBytes =
        some (Defs.utf8Bytes Defs.Task.resultTypeComplete) ⦄ :=
  rmcp.model.CompleteResult.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.CompleteResult.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompleteResult.Insts.CoreDefaultDefault.default

end rmcp.model.CompleteResult

namespace rmcp.model.Reference

/-- **Spec theorem for `rmcp::model::Reference::for_prompt`** (F15)

`Reference::Prompt {name, title: None}` with `name` the result of the caller's conversion (lines
3721–3724); no title can be given (R4). Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Reference.for_prompt
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (name_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string) :
    for_prompt coreconvertIntoT0StringInst «name» ⦃ (result : model.Reference) =>
      result = .Prompt { «name» := name_string, title := none } ⦄ :=
  rmcp.model.Reference.for_prompt_spec coreconvertIntoT0StringInst «name» name_string h_name_into

/--
info: 'Theorems.model.Reference.for_prompt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Reference.for_prompt

/-- **F15 failure companion**: if the caller's conversion fails, `for_prompt` fails with the same
error (line 3722, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Reference.for_prompt_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    for_prompt coreconvertIntoT0StringInst «name» = fail e :=
  rmcp.model.Reference.for_prompt_fail coreconvertIntoT0StringInst «name» e h_name_into

/--
info: 'Theorems.model.Reference.for_prompt_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Reference.for_prompt_fail

/-- **Spec theorem for `rmcp::model::Reference::for_resource`** (F16)

`Reference::Resource {uri}` with `uri` the result of the caller's conversion (line 3729). Premise:
caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Reference.for_resource
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    for_resource coreconvertIntoT0StringInst uri ⦃ (result : model.Reference) =>
      result = .Resource { uri := uri_string } ⦄ :=
  rmcp.model.Reference.for_resource_spec coreconvertIntoT0StringInst uri uri_string h_uri_into

/--
info: 'Theorems.model.Reference.for_resource' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Reference.for_resource

/-- **F16 failure companion**: if the caller's conversion fails, `for_resource` fails with the
same error (line 3729, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Reference.for_resource_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    for_resource coreconvertIntoT0StringInst uri = fail e :=
  rmcp.model.Reference.for_resource_fail coreconvertIntoT0StringInst uri e h_uri_into

/--
info: 'Theorems.model.Reference.for_resource_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Reference.for_resource_fail

/-- **Spec theorem for `rmcp::model::Reference::reference_type`** (F17)

The UTF-8 bytes of `"ref/prompt"` for a prompt reference and of `"ref/resource"` for a resource
reference (lines 3734–3737), which are the serde tags of the two variants (lines 3709, 3711). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Reference.reference_type (self : model.Reference) :
    reference_type self ⦃ (result : Str) =>
      match self with
      | .Prompt _ => result.val = Defs.utf8Bytes "ref/prompt"
      | .Resource _ => result.val = Defs.utf8Bytes "ref/resource" ⦄ :=
  rmcp.model.Reference.reference_type_spec self

/--
info: 'Theorems.model.Reference.reference_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Reference.reference_type

end rmcp.model.Reference

/-- M13 `as_prompt_name`: for a prompt reference, `Some s` with the UTF-8 bytes of its name (name at
most `Usize.max` bytes); `None` for a resource reference. -/
theorem Theorems.model.Reference.as_prompt_name (self : model.Reference)
    (h_size : ∀ p, self = .Prompt p → p.«name».utf8ByteSize ≤ Usize.max) :
    rmcp.model.Reference.as_prompt_name self ⦃ (result : Option Str) =>
      match self with
      | .Prompt p => ∃ s, result = some s ∧ s.val = Defs.utf8Bytes p.«name»
      | .Resource _ => result = none ⦄ :=
  rmcp.model.Reference.as_prompt_name_spec self h_size

/--
info: 'Theorems.model.Reference.as_prompt_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Reference.as_prompt_name

/-- M13, failing case: a prompt name of more than `Usize.max` bytes gives `fail
maximumSizeExceeded`. -/
theorem Theorems.model.Reference.as_prompt_name_fail (p : model.PromptReference)
    (h_big : Usize.max < p.«name».utf8ByteSize) :
    rmcp.model.Reference.as_prompt_name (.Prompt p) = fail .maximumSizeExceeded :=
  rmcp.model.Reference.as_prompt_name_fail p h_big

/--
info: 'Theorems.model.Reference.as_prompt_name_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Reference.as_prompt_name_fail

/-- M14 `as_resource_uri`: for a resource reference, `Some s` with the UTF-8 bytes of its URI (URI
at most `Usize.max` bytes); `None` for a prompt reference. -/
theorem Theorems.model.Reference.as_resource_uri (self : model.Reference)
    (h_size : ∀ r, self = .Resource r → r.uri.utf8ByteSize ≤ Usize.max) :
    rmcp.model.Reference.as_resource_uri self ⦃ (result : Option Str) =>
      match self with
      | .Resource r => ∃ s, result = some s ∧ s.val = Defs.utf8Bytes r.uri
      | .Prompt _ => result = none ⦄ :=
  rmcp.model.Reference.as_resource_uri_spec self h_size

/--
info: 'Theorems.model.Reference.as_resource_uri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Reference.as_resource_uri

/-- M14, failing case: a resource URI of more than `Usize.max` bytes gives `fail
maximumSizeExceeded`. -/
theorem Theorems.model.Reference.as_resource_uri_fail (r : model.ResourceTemplateReference)
    (h_big : Usize.max < r.uri.utf8ByteSize) :
    rmcp.model.Reference.as_resource_uri (.Resource r) = fail .maximumSizeExceeded :=
  rmcp.model.Reference.as_resource_uri_fail r h_big

/--
info: 'Theorems.model.Reference.as_resource_uri_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Reference.as_resource_uri_fail

namespace rmcp.model.ResourceTemplateReference

/-- **Spec theorem for `rmcp::model::ResourceTemplateReference::new`** (F18)

`{uri}` with `uri` the result of the caller's conversion (line 3766). Premise: caller code.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ResourceTemplateReference.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.ResourceTemplateReference) =>
      result = { uri := uri_string } ⦄ :=
rmcp.model.ResourceTemplateReference.new_spec coreconvertIntoT0StringInst uri uri_string h_uri_into

/--
info: 'Theorems.model.ResourceTemplateReference.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ResourceTemplateReference.new

/-- **F18 failure companion**: if the caller's conversion fails, `new` fails with the same error
(line 3766, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ResourceTemplateReference.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e :=
  rmcp.model.ResourceTemplateReference.new_fail coreconvertIntoT0StringInst uri e h_uri_into

/--
info: 'Theorems.model.ResourceTemplateReference.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ResourceTemplateReference.new_fail

end rmcp.model.ResourceTemplateReference

namespace rmcp.model.PromptReference

/-- **Spec theorem for `rmcp::model::PromptReference::new`** (F19)

`{name, title: None}` with `name` the result of the caller's conversion (lines 3782–3785).
Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.PromptReference.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (name_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string) :
    new coreconvertIntoT0StringInst «name» ⦃ (result : model.PromptReference) =>
      result = { «name» := name_string, title := none } ⦄ :=
  rmcp.model.PromptReference.new_spec coreconvertIntoT0StringInst «name» name_string h_name_into

/--
info: 'Theorems.model.PromptReference.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.PromptReference.new

/-- **F19 failure companion**: if the caller's conversion fails, `new` fails with the same error
(line 3783, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.PromptReference.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    («name» : T0) (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst «name» = fail e :=
  rmcp.model.PromptReference.new_fail coreconvertIntoT0StringInst «name» e h_name_into

/--
info: 'Theorems.model.PromptReference.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.PromptReference.new_fail

/-- **Spec theorem for `rmcp::model::PromptReference::with_title`** (F20)

`self` with `title := Some(title.into())` (line 3790), replacing a previous title (R9); `name`
unchanged. Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.PromptReference.with_title
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.PromptReference) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃ (result : model.PromptReference) =>
      result = { self with title := some title_string } ⦄ :=
rmcp.model.PromptReference.with_title_spec coreconvertIntoT0StringInst self title title_string
    h_title_into

/--
info: 'Theorems.model.PromptReference.with_title' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.PromptReference.with_title

/-- **F20 failure companion**: if the caller's conversion fails, `with_title` fails with the same
error (line 3790, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.PromptReference.with_title_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.PromptReference) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e :=
  rmcp.model.PromptReference.with_title_fail coreconvertIntoT0StringInst self title e h_title_into

/--
info: 'Theorems.model.PromptReference.with_title_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.PromptReference.with_title_fail

end rmcp.model.PromptReference

namespace rmcp.model.ArgumentInfo

/-- **Spec theorem for `rmcp::model::ArgumentInfo::new`** (F21)

`{name, value}` with `name` and `value` the results of the caller's two conversions, evaluated in
this order (lines 3807–3810). Premise: caller code. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ArgumentInfo.new
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (value : T1)
    (name_string value_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_value_into : coreconvertIntoT1StringInst.into value = ok value_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» value ⦃
      (result : model.ArgumentInfo) =>
      result = { «name» := name_string, value := value_string } ⦄ :=
rmcp.model.ArgumentInfo.new_spec coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name»
    value name_string value_string h_name_into h_value_into

/--
info: 'Theorems.model.ArgumentInfo.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ArgumentInfo.new

/-- **F21 failure companion (`name`)**: if the conversion of `name` fails, `new` fails with the
same error (line 3808 is evaluated first; `value` is not converted). Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.ArgumentInfo.new_fail_name
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (value : T1)
    (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» value = fail e :=
rmcp.model.ArgumentInfo.new_fail_name coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name»
    value e h_name_into

/--
info: 'Theorems.model.ArgumentInfo.new_fail_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ArgumentInfo.new_fail_name

/-- **F21 failure companion (`value`)**: if `name` converts and the conversion of `value` fails,
`new` fails with that error (line 3809 after line 3808). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ArgumentInfo.new_fail_value
    {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (value : T1)
    (name_string : String) (e : Error)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_value_into : coreconvertIntoT1StringInst.into value = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» value = fail e :=
rmcp.model.ArgumentInfo.new_fail_value coreconvertIntoT0StringInst coreconvertIntoT1StringInst
    «name» value name_string e h_name_into h_value_into

/--
info: 'Theorems.model.ArgumentInfo.new_fail_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ArgumentInfo.new_fail_value

end rmcp.model.ArgumentInfo

/-! ## Second half of `model.rs` (MH01–MH39): MH01–MH09, in source order -/

namespace rmcp.model.Root

/-- **Spec theorem for `rmcp::model::Root::new`** (MH01)

Exactly the struct of upstream lines 3835–3841 (patched 3972–3978): `uri` the result of the
caller's `Into<String>` conversion (line 3837), stored exactly (no trimming; any text, not checked
to be a URI, `""` included, MHR9), `name` and `meta` `None` (lines 3838–3839). Premise: the caller's
conversion returns `uri_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Root.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.Root) =>
      result = { uri := uri_string, «name» := none, «meta» := none } ⦄ :=
  rmcp.model.Root.new_spec coreconvertIntoT0StringInst uri uri_string h_uri_into

/--
info: 'Theorems.model.Root.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Root.new

/-- **MH01 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 3837, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Root.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e :=
  rmcp.model.Root.new_fail coreconvertIntoT0StringInst uri e h_uri_into

/--
info: 'Theorems.model.Root.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Root.new_fail

/-- **Spec theorem for `rmcp::model::Root::with_name`** (MH02)

`self` with `name := Some(name.into())`, every other field (`uri`, `meta`) unchanged (upstream
lines 3844–3847; patched 3981–3984): the converted string stored exactly (no trimming, any text),
replacing a previous name (MHR10). Premise: the caller's conversion returns `name_string` (caller
code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Root.with_name
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Root) («name» : T0) (name_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string) :
    with_name coreconvertIntoT0StringInst self «name» ⦃ (result : model.Root) =>
      result = { self with «name» := some name_string } ⦄ :=
  rmcp.model.Root.with_name_spec coreconvertIntoT0StringInst self «name» name_string h_name_into

/--
info: 'Theorems.model.Root.with_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Root.with_name

/-- **MH02 failure companion**: if the caller's conversion fails with `e`, `with_name` fails with
`e` (line 3845, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Root.with_name_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Root) («name» : T0) (e : Error)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    with_name coreconvertIntoT0StringInst self «name» = fail e :=
  rmcp.model.Root.with_name_fail coreconvertIntoT0StringInst self «name» e h_name_into

/--
info: 'Theorems.model.Root.with_name_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Root.with_name_fail

/-- **Spec theorem for `rmcp::model::Root::with_meta`** (MH03)

`self` with `meta := Some(meta)`, every other field (`uri`, `name`) unchanged (upstream lines
3850–3853; patched 3987–3990): a previous meta is replaced as a whole, not merged; the setter
cannot clear it (MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Root.with_meta (self : model.Root) («meta» : model.meta.MetaObject) :
    with_meta self «meta» ⦃ (result : model.Root) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.Root.with_meta_spec self «meta»

/--
info: 'Theorems.model.Root.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Root.with_meta

end rmcp.model.Root

namespace rmcp.model.ListRootsResult

/-- **Spec theorem for `rmcp::model::ListRootsResult::new`** (MH04)

Exactly the struct of upstream lines 3879–3881 (patched 4016–4018): `roots` the argument unchanged
(empty allowed, roots not checked), `meta` `None`. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListRootsResult.new (roots : alloc.vec.Vec model.Root) :
    new roots ⦃ (result : model.ListRootsResult) =>
      result = { roots, «meta» := none } ⦄ :=
  rmcp.model.ListRootsResult.new_spec roots

/--
info: 'Theorems.model.ListRootsResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListRootsResult.new

/-- **Spec theorem for `rmcp::model::ListRootsResult::with_meta`** (MH05)

`self` with `meta := Some(meta)`, `roots` unchanged (upstream lines 3884–3887; patched
4021–4024): a previous meta is replaced as a whole, not merged; the setter cannot clear it
(MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListRootsResult.with_meta
    (self : model.ListRootsResult) («meta» : model.meta.MetaObject) :
    with_meta self «meta» ⦃ (result : model.ListRootsResult) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.ListRootsResult.with_meta_spec self «meta»

/--
info: 'Theorems.model.ListRootsResult.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListRootsResult.with_meta

end rmcp.model.ListRootsResult

namespace rmcp.model.ElicitResult

/-- **Spec theorem for `rmcp::model::ElicitResult::new`** (MH07)

Exactly the struct of upstream lines 4094–4100 (patched 4231–4237): `action` the argument, `content`
and `meta` `None`. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ElicitResult.new (action : model.ElicitationAction) :
    new action ⦃ (result : model.ElicitResult) =>
      result = { action, content := none, «meta» := none } ⦄ :=
  rmcp.model.ElicitResult.new_spec action

/--
info: 'Theorems.model.ElicitResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ElicitResult.new

/-- **Spec theorem for `rmcp::model::ElicitResult::with_content`** (MH08)

`self` with `content := Some(content)`, every other field (`action`, `meta`) unchanged (upstream
lines 4103–4106; patched 4240–4243): the value stored as given (any `Value`, `null` included),
whatever the action, `Decline` and `Cancel` included (MHR7, bug H62: the field doc, lines 4081–4083,
says "Only present when action is Accept"), replacing a previous content (MHR10). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ElicitResult.with_content
    (self : model.ElicitResult) (content : serde_json.value.Value) :
    with_content self content ⦃ (result : model.ElicitResult) =>
      result = { self with content := some content } ⦄ :=
  rmcp.model.ElicitResult.with_content_spec self content

/--
info: 'Theorems.model.ElicitResult.with_content' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ElicitResult.with_content

/-- **Spec theorem for `rmcp::model::ElicitResult::with_meta`** (MH09)

`self` with `meta := Some(meta)`, every other field (`action`, `content`) unchanged (upstream lines
4109–4112; patched 4246–4249): a previous meta is replaced as a whole, not merged; the setter
cannot clear it (MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ElicitResult.with_meta
    (self : model.ElicitResult) («meta» : model.meta.MetaObject) :
    with_meta self «meta» ⦃ (result : model.ElicitResult) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.ElicitResult.with_meta_spec self «meta»

/--
info: 'Theorems.model.ElicitResult.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ElicitResult.with_meta

end rmcp.model.ElicitResult

/-! ## Tool-call API (D01–D11): D01–D07, in source order -/

namespace rmcp.model.CallToolResult

/-- **Spec theorem for `rmcp::model::CallToolResult::default`** (D01, `Default`)

Exactly the struct of upstream lines 4228–4236: `result_type` `Some(ResultType::COMPLETE)`,
`content` empty (`Vec::new()`), `structured_content`, `is_error` and `meta` `None` (`is_error`
is `None`, not `Some(false)` as in `success`, DR6). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CallToolResult.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.CallToolResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE,
          content := alloc.vec.Vec.new model.content.ContentBlock, structured_content := none,
          is_error := none, «meta» := none } ⦄ :=
  rmcp.model.CallToolResult.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.CallToolResult.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::CallToolResult::success`** (D02)

Exactly the struct of upstream lines 4241–4249: `result_type` `Some(ResultType::COMPLETE)`,
`content` the argument unchanged (any blocks, also none), `structured_content` `None`, `is_error`
`Some(false)`, `meta` `None` (DR6). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CallToolResult.success
    (content : alloc.vec.Vec model.content.ContentBlock) :
    success content ⦃ (result : model.CallToolResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, content, structured_content := none,
          is_error := some false, «meta» := none } ⦄ :=
  rmcp.model.CallToolResult.success_spec content

/--
info: 'Theorems.model.CallToolResult.success' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.success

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

/-- **Spec theorem for `rmcp::model::CallToolResult::structured`** (D04, patch 19)

The struct of upstream lines 4322–4330 (patched lines 4445–4455, hunk H1): `result_type`
`Some(ResultType::COMPLETE)`; `content` exactly one block, `ContentBlock::text` of
`value.to_string()`, i.e. `Text` of the `TextContent` with the compact JSON text
`ExtModel.jsonText value` and no `meta` or annotations (B17, B01; DR7; `serde_json` without the
features `preserve_order` and `arbitrary_precision`, as translated); `structured_content`
`Some(value)`, the argument itself; `is_error` `Some(false)`; `meta` `None`. The five fields
determine the result (a `Vec` is determined by its list). Premise (J), `JsonTextFits value`: the
text has at most `isize::MAX` bytes; `structured_fail` is the other case. Placement: top-level,
`Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.structured
    (value : serde_json.value.Value) (h_fits : JsonTextFits value) :
    structured value ⦃ (result : model.CallToolResult) =>
      result.result_type = some model.ResultType.COMPLETE ∧
      result.content.val =
        [.Text { text := ExtModel.jsonText value, «meta» := none, annotations := none }] ∧
      result.structured_content = some value ∧
      result.is_error = some false ∧
      result.«meta» = none ⦄ :=
  rmcp.model.CallToolResult.structured_spec value h_fits

/--
info: 'Theorems.model.CallToolResult.structured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.structured

/-- **D04 failure companion**: if the compact JSON text of `value` has more than `isize::MAX`
UTF-8 bytes (not (J)), `structured` fails with `panic` (the capacity overflow of the text's
`String` in `value.to_string()`, line 4325; patched line 4450, `ExtModel.growString`). With
`structured_spec` this covers every input. Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.structured_fail
    (value : serde_json.value.Value) (h_big : ¬ JsonTextFits value) :
    structured value = fail .panic :=
  rmcp.model.CallToolResult.structured_fail value h_big

/--
info: 'Theorems.model.CallToolResult.structured_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.structured_fail

/-- **Spec theorem for `rmcp::model::CallToolResult::structured_error`** (D05, patch 19)

The struct of upstream lines 4349–4357 (patched lines 4474–4484, hunk H1): as `structured`
(D04) with `is_error` `Some(true)`: `result_type` `Some(ResultType::COMPLETE)`; `content` exactly
one `Text` block with the compact JSON text `ExtModel.jsonText value` and no `meta` or
annotations (DR7; `serde_json` without the features `preserve_order` and `arbitrary_precision`,
as translated); `structured_content` `Some(value)`; `meta` `None`. The five fields determine
the result. Premise (J), `JsonTextFits value`; `structured_error_fail` is the other case.
Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.structured_error
    (value : serde_json.value.Value) (h_fits : JsonTextFits value) :
    structured_error value ⦃ (result : model.CallToolResult) =>
      result.result_type = some model.ResultType.COMPLETE ∧
      result.content.val =
        [.Text { text := ExtModel.jsonText value, «meta» := none, annotations := none }] ∧
      result.structured_content = some value ∧
      result.is_error = some true ∧
      result.«meta» = none ⦄ :=
  rmcp.model.CallToolResult.structured_error_spec value h_fits

/--
info: 'Theorems.model.CallToolResult.structured_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.structured_error

/-- **D05 failure companion**: if the compact JSON text of `value` has more than `isize::MAX`
UTF-8 bytes (not (J)), `structured_error` fails with `panic` (line 4352; patched line 4479,
`ExtModel.growString`). With `structured_error_spec` this covers every input. Placement:
top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.structured_error_fail
    (value : serde_json.value.Value) (h_big : ¬ JsonTextFits value) :
    structured_error value = fail .panic :=
  rmcp.model.CallToolResult.structured_error_fail value h_big

/--
info: 'Theorems.model.CallToolResult.structured_error_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.structured_error_fail

/-- **Spec theorem for `rmcp::model::CallToolResult::with_meta`** (D06)

`self` with `meta := meta`, every other field unchanged (upstream lines 4360–4363): `Some(m)`
replaces a previous meta, `None` clears it (DR8). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CallToolResult.with_meta
    (self : model.CallToolResult) («meta» : Option model.meta.MetaObject) :
    with_meta self «meta» ⦃ (result : model.CallToolResult) =>
      result = { self with «meta» := «meta» } ⦄ :=
  rmcp.model.CallToolResult.with_meta_spec self «meta»

/--
info: 'Theorems.model.CallToolResult.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.with_meta

/-- **Spec theorem for `rmcp::model::CallToolResult::into_typed`** (D07, patch 19)

Which `serde_json` decoder is applied to what (upstream lines 4371–4391; patched lines
4498–4514, hunk T1, the same three cases in the same order), each an opaque outcome, unopened:
1. `structured_content` is `Some(v)`: `serde_json::from_value(v)`
   (`ExtModel.serdeJsonFromValue`), whatever the content (line 4376; also for `v = Null` or a `v`
   of the wrong shape: no fallback to the text, DR2);
2. otherwise, if the first content block (`self.content.first()`, line 4375) is `Text(t)`:
   `serde_json::from_str(&t.text)` (`ExtModel.serdeJsonFromStr` of the `Deserialize` instance
   that `DeserializeOwned` contains, on the UTF-8 bytes of `t.text`; lines 4377–4380, 4387–4388);
   later blocks are never read (DR1, bug H54);
3. otherwise (no block, or a non-text first block): `serde_json::from_value(Value::Null)` (line
   4390; patched `prim::null_value()`, DR4, bug H56).
`is_error`, `result_type` and `meta` are not read (DR3, bug H55). No statement relates the two
decoders or two of their outcomes. Premise (S): in case 2, `t.text` has at most `usize::MAX` UTF-8
bytes (Lean only: the `String` `Deref` model; every Rust `String` meets it); `into_typed_fail` is
the other case. Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.into_typed {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (self : model.CallToolResult)
    (h_text : ∀ t, self.structured_content = none →
      self.content.val.head? = some (.Text t) → UsizeFits t.text) :
    into_typed serde_coredeDeserializeOwnedInst self ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result =
        match self.structured_content, self.content.val.head? with
        | some value, _ => ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst value
        | none, some (.Text t) =>
          ExtModel.serdeJsonFromStr serde_coredeDeserializeOwnedInst.DeserializeInst
            (utf8Bytes t.text)
        | none, _ => ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst .Null ⦄ :=
  rmcp.model.CallToolResult.into_typed_spec serde_coredeDeserializeOwnedInst self h_text

/--
info: 'Theorems.model.CallToolResult.into_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.into_typed

/-- **D07 failure companion (Lean only)**: if `structured_content` is `None`, the first content
block is `Text(t)` and `t.text` has more than `usize::MAX` UTF-8 bytes (not (S)), `into_typed`
fails with `maximumSizeExceeded` (the `String` `Deref` model: the deref coercion of `&text.text`
(line 4379) to `&str` in `serde_json::from_str(text)`, line 4388; patched line 4511). No Rust
`String` is that long. With `into_typed_spec` this covers every input. Placement: top-level,
`Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.into_typed_fail {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (self : model.CallToolResult) (t : model.content.TextContent)
    (h_structured : self.structured_content = none)
    (h_first : self.content.val.head? = some (.Text t)) (h_big : ¬ UsizeFits t.text) :
    into_typed serde_coredeDeserializeOwnedInst self = fail .maximumSizeExceeded :=
  rmcp.model.CallToolResult.into_typed_fail serde_coredeDeserializeOwnedInst self t h_structured
    h_first h_big

/--
info: 'Theorems.model.CallToolResult.into_typed_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.into_typed_fail

end rmcp.model.CallToolResult

/-! ## Second half of `model.rs` (MH01–MH39): MH10, MH12, MH13 (`ListToolsResult`) -/

namespace rmcp.model.ListToolsResult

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

/-- **Spec theorem for `rmcp::model::ListToolsResult::with_ttl_ms`** (MH12)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (`paginated_result!` body,
upstream lines 1959–1962; expansion at lines 4398–4402; patched 1977–1980; any `u64`, `0` and
`u64::MAX` included; replaces a previous value, MHR10). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.ListToolsResult.with_ttl_ms
    (self : model.ListToolsResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ListToolsResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ :=
  rmcp.model.ListToolsResult.with_ttl_ms_spec self ttl_ms

/--
info: 'Theorems.model.ListToolsResult.with_ttl_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListToolsResult.with_ttl_ms

/-- **Spec theorem for `rmcp::model::ListToolsResult::with_cache_scope`** (MH13)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (`paginated_result!`
body, upstream lines 1965–1968; expansion at lines 4398–4402; patched 1983–1986; either scope;
replaces a previous value, MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListToolsResult.with_cache_scope
    (self : model.ListToolsResult) (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ListToolsResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ :=
  rmcp.model.ListToolsResult.with_cache_scope_spec self cache_scope

/--
info: 'Theorems.model.ListToolsResult.with_cache_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListToolsResult.with_cache_scope

end rmcp.model.ListToolsResult

/-! ## Tool-call API (D01–D11): D08–D11, in source order -/

namespace rmcp.model.CallToolRequestParams

/-- **Spec theorem for `rmcp::model::CallToolRequestParams::new`** (D08)

Exactly the struct of upstream lines 4434–4442: `name` the result of the caller's
`Into<Cow<'static, str>>` conversion (line 4437; borrowed or owned as the conversion returns it,
any text, the empty name included, DR8), `meta`, `arguments`, `input_responses` and
`request_state` `None`. Premise: the caller's conversion returns `name_cow` (caller code).
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CallToolRequestParams.new {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    («name» : T0) (name_cow : alloc.borrow.Cow Str String)
    (h_name_into : coreconvertIntoT0CowStaticStrStringInst.into «name» = ok name_cow) :
    new coreconvertIntoT0CowStaticStrStringInst «name» ⦃
      (result : model.CallToolRequestParams) =>
      result =
        { «meta» := none, «name» := name_cow, arguments := none, input_responses := none,
          request_state := none } ⦄ :=
  rmcp.model.CallToolRequestParams.new_spec coreconvertIntoT0CowStaticStrStringInst «name» name_cow
    h_name_into

/--
info: 'Theorems.model.CallToolRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolRequestParams.new

/-- **D08 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4437, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CallToolRequestParams.new_fail {T0 : Type}
    (coreconvertIntoT0CowStaticStrStringInst : core.convert.Into T0 (alloc.borrow.Cow Str String))
    («name» : T0) (e : Error)
    (h_name_into : coreconvertIntoT0CowStaticStrStringInst.into «name» = fail e) :
    new coreconvertIntoT0CowStaticStrStringInst «name» = fail e :=
  rmcp.model.CallToolRequestParams.new_fail coreconvertIntoT0CowStaticStrStringInst «name» e
    h_name_into

/--
info: 'Theorems.model.CallToolRequestParams.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolRequestParams.new_fail

/-- **Spec theorem for `rmcp::model::CallToolRequestParams::with_arguments`** (D09)

`self` with `arguments := Some(arguments)`, every other field unchanged (upstream lines
4445–4448; any map, an empty one gives `Some({})`; replaces a previous value, DR8). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CallToolRequestParams.with_arguments
    (self : model.CallToolRequestParams)
    (arguments : serde_json.map.Map String serde_json.value.Value) :
    with_arguments self arguments ⦃ (result : model.CallToolRequestParams) =>
      result = { self with arguments := some arguments } ⦄ :=
  rmcp.model.CallToolRequestParams.with_arguments_spec self arguments

/--
info: 'Theorems.model.CallToolRequestParams.with_arguments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolRequestParams.with_arguments

/-- **Spec theorem for `rmcp::model::CallToolRequestParams::with_input_responses`** (D10)

`self` with `input_responses := Some(input_responses)`, every other field unchanged (upstream
lines 4451–4454; any map, `request_state` neither required nor touched, DR8). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CallToolRequestParams.with_input_responses
    (self : model.CallToolRequestParams)
    (input_responses :
      alloc.collections.btree.map.BTreeMap String serde_json.value.Value alloc.alloc.Global) :
    with_input_responses self input_responses ⦃ (result : model.CallToolRequestParams) =>
      result = { self with input_responses := some input_responses } ⦄ :=
  rmcp.model.CallToolRequestParams.with_input_responses_spec self input_responses

/--
info: 'Theorems.model.CallToolRequestParams.with_input_responses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolRequestParams.with_input_responses

/-- **Spec theorem for `rmcp::model::CallToolRequestParams::with_request_state`** (D11)

`self` with `request_state := Some(request_state.into())`, every other field unchanged (upstream
lines 4457–4460; any text, `input_responses` neither required nor touched, DR8). Premise: the
caller's conversion returns `request_state_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CallToolRequestParams.with_request_state {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.CallToolRequestParams) (request_state : T0) (request_state_string : String)
    (h_request_state_into :
      coreconvertIntoT0StringInst.into request_state = ok request_state_string) :
    with_request_state coreconvertIntoT0StringInst self request_state ⦃
      (result : model.CallToolRequestParams) =>
      result = { self with request_state := some request_state_string } ⦄ :=
  rmcp.model.CallToolRequestParams.with_request_state_spec coreconvertIntoT0StringInst self
    request_state request_state_string h_request_state_into

/--
info: 'Theorems.model.CallToolRequestParams.with_request_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolRequestParams.with_request_state

/-- **D11 failure companion**: if the caller's conversion fails with `e`, `with_request_state`
fails with `e` (line 4458, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CallToolRequestParams.with_request_state_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.CallToolRequestParams) (request_state : T0) (e : Error)
    (h_request_state_into : coreconvertIntoT0StringInst.into request_state = fail e) :
    with_request_state coreconvertIntoT0StringInst self request_state = fail e :=
  rmcp.model.CallToolRequestParams.with_request_state_fail coreconvertIntoT0StringInst self
    request_state e h_request_state_into

/--
info: 'Theorems.model.CallToolRequestParams.with_request_state_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolRequestParams.with_request_state_fail

end rmcp.model.CallToolRequestParams

/-! ## Sampling API (O01–O45): `CreateMessageResult` (O42–O45) -/

namespace rmcp.model.CreateMessageResult

/-- **Spec theorem for `rmcp::model::CreateMessageResult::new`** (O42, patch 18)

`CreateMessageResult { message, model: model_id, stop_reason: None }` (upstream lines 4501–4507;
patched lines 4621–4627, hunk R2 renames the parameter `model` to `model_id`, and hunk R1 names
the field `model` `model_id` in Lean only): the message is not checked (any role, OR8). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageResult.new
    (message : model.SamplingMessage) (model_id : String) :
    new message model_id ⦃ (result : model.CreateMessageResult) =>
      result = { model_id, stop_reason := none, message } ⦄ :=
  rmcp.model.CreateMessageResult.new_spec message model_id

/--
info: 'Theorems.model.CreateMessageResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageResult.new

/-- **Spec theorem for `rmcp::model::CreateMessageResult::with_stop_reason`** (O43, patch 18)

`self` with `stop_reason := Some(stop_reason.into())`, every other field unchanged (upstream lines
4515–4518; any text, not only the `STOP_REASON_*` constants of lines 4509–4512, OR7). Premise: the
caller's conversion returns `stop_reason_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageResult.with_stop_reason {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : model.CreateMessageResult)
    (stop_reason : T0) (stop_reason_string : String)
    (h_stop_reason_into : coreconvertIntoT0StringInst.into stop_reason = ok stop_reason_string) :
    with_stop_reason coreconvertIntoT0StringInst self stop_reason ⦃
      (result : model.CreateMessageResult) =>
      result = { self with stop_reason := some stop_reason_string } ⦄ :=
  rmcp.model.CreateMessageResult.with_stop_reason_spec coreconvertIntoT0StringInst self stop_reason
    stop_reason_string h_stop_reason_into

/--
info: 'Theorems.model.CreateMessageResult.with_stop_reason' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageResult.with_stop_reason

/-- **O43 failure companion**: if the caller's conversion fails with `e`, `with_stop_reason` fails
with `e` (line 4516). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageResult.with_stop_reason_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : model.CreateMessageResult)
    (stop_reason : T0) (e : Error)
    (h_stop_reason_into : coreconvertIntoT0StringInst.into stop_reason = fail e) :
    with_stop_reason coreconvertIntoT0StringInst self stop_reason = fail e :=
  rmcp.model.CreateMessageResult.with_stop_reason_fail coreconvertIntoT0StringInst self stop_reason
    e h_stop_reason_into

/--
info: 'Theorems.model.CreateMessageResult.with_stop_reason_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageResult.with_stop_reason_fail

/-- **Spec theorem for `rmcp::model::CreateMessageResult::with_model`** (O44, patch 18)

`self` with the model identifier (Rust field `model`, Lean `model_id`, hunk R1) set to
`model_id.into()`, every other field unchanged (upstream lines 4521–4524; patched lines
4641–4644, hunk R2 renames the parameter). Premise: the caller's conversion returns
`model_id_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageResult.with_model {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : model.CreateMessageResult)
    (model_id : T0) (model_id_string : String)
    (h_model_id_into : coreconvertIntoT0StringInst.into model_id = ok model_id_string) :
    with_model coreconvertIntoT0StringInst self model_id ⦃
      (result : model.CreateMessageResult) =>
      result = { self with model_id := model_id_string } ⦄ :=
  rmcp.model.CreateMessageResult.with_model_spec coreconvertIntoT0StringInst self model_id
    model_id_string h_model_id_into

/--
info: 'Theorems.model.CreateMessageResult.with_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageResult.with_model

/-- **O44 failure companion**: if the caller's conversion fails with `e`, `with_model` fails with
`e` (line 4522). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageResult.with_model_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (self : model.CreateMessageResult)
    (model_id : T0) (e : Error)
    (h_model_id_into : coreconvertIntoT0StringInst.into model_id = fail e) :
    with_model coreconvertIntoT0StringInst self model_id = fail e :=
  rmcp.model.CreateMessageResult.with_model_fail coreconvertIntoT0StringInst self model_id e
    h_model_id_into

/--
info: 'Theorems.model.CreateMessageResult.with_model_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageResult.with_model_fail

/-- **Spec theorem for `rmcp::model::CreateMessageResult::validate`** (O45, patch 18)

`Ok(())` when the message's role is `Assistant`, `Err("CreateMessageResult role must be
'assistant'")` when it is `User` (upstream lines 4527–4532; patched lines 4650–4655, hunk R3:
`!(a == b)` for `a != b`); the content, the model identifier and the stop reason are not read
(OR8). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageResult.validate (self : model.CreateMessageResult) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result =
        match self.message.role with
        | .Assistant => .Ok ()
        | .User => .Err "CreateMessageResult role must be 'assistant'" ⦄ :=
  rmcp.model.CreateMessageResult.validate_spec self

/--
info: 'Theorems.model.CreateMessageResult.validate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageResult.validate

end rmcp.model.CreateMessageResult

/-! ## Second half of `model.rs` (MH01–MH39): MH14–MH39, in source order -/

namespace rmcp.model.GetPromptResult

/-- **Spec theorem for `rmcp::model::GetPromptResult::default`** (MH14, `Default`)

`Self::new(Vec::new())` (upstream lines 4559–4563; patched 4704–4708): `result_type`
`Some(ResultType::COMPLETE)` (not `None`, MHR11), `description` and `meta` `None`, `messages`
empty. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetPromptResult.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.GetPromptResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, description := none,
          messages := alloc.vec.Vec.new model.prompt.PromptMessage, «meta» := none } ⦄ :=
  rmcp.model.GetPromptResult.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.GetPromptResult.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptResult.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::GetPromptResult::with_description`** (MH16)

`self` with `description := Some(description.into())`, every other field (`result_type`,
`messages`, `meta`) unchanged (upstream lines 4577–4580; patched 4722–4725): the converted string
stored exactly (no trimming, any text), replacing a previous description (MHR10). Premise: the
caller's conversion returns `description_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetPromptResult.with_description
    {D : Type} (coreconvertIntoDStringInst : core.convert.Into D String)
    (self : model.GetPromptResult) (description : D) (description_string : String)
    (h_description_into : coreconvertIntoDStringInst.into description = ok description_string) :
    with_description coreconvertIntoDStringInst self description ⦃
      (result : model.GetPromptResult) =>
      result = { self with description := some description_string } ⦄ :=
  rmcp.model.GetPromptResult.with_description_spec coreconvertIntoDStringInst self description
    description_string h_description_into

/--
info: 'Theorems.model.GetPromptResult.with_description' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptResult.with_description

/-- **MH16 failure companion**: if the caller's conversion fails with `e`, `with_description`
fails with `e` (line 4578, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetPromptResult.with_description_fail
    {D : Type} (coreconvertIntoDStringInst : core.convert.Into D String)
    (self : model.GetPromptResult) (description : D) (e : Error)
    (h_description_into : coreconvertIntoDStringInst.into description = fail e) :
    with_description coreconvertIntoDStringInst self description = fail e :=
  rmcp.model.GetPromptResult.with_description_fail coreconvertIntoDStringInst self description e
    h_description_into

/--
info: 'Theorems.model.GetPromptResult.with_description_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptResult.with_description_fail

end rmcp.model.GetPromptResult

namespace rmcp.model.GetTaskParams

/-- **Spec theorem for `rmcp::model::GetTaskParams::new`** (MH17)

Exactly the struct of upstream lines 4602–4607 (patched 4747–4752): `meta` `None`, `task_id` the
result of the caller's `Into<String>` conversion (line 4605), stored exactly (no trimming, any
text, `""` included, MHR9). Premise: the caller's conversion returns `task_id_string` (caller
code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetTaskParams.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0) (task_id_string : String)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string) :
    new coreconvertIntoT0StringInst task_id ⦃ (result : model.GetTaskParams) =>
      result = { «meta» := none, task_id := task_id_string } ⦄ :=
  rmcp.model.GetTaskParams.new_spec coreconvertIntoT0StringInst task_id task_id_string
    h_task_id_into

/--
info: 'Theorems.model.GetTaskParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetTaskParams.new

/-- **MH17 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4605, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetTaskParams.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0) (e : Error)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = fail e) :
    new coreconvertIntoT0StringInst task_id = fail e :=
  rmcp.model.GetTaskParams.new_fail coreconvertIntoT0StringInst task_id e h_task_id_into

/--
info: 'Theorems.model.GetTaskParams.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetTaskParams.new_fail

end rmcp.model.GetTaskParams

namespace rmcp.model.UpdateTaskParams

/-- **Spec theorem for `rmcp::model::UpdateTaskParams::new`** (MH18)

Exactly the struct of upstream lines 4640–4646 (patched 4785–4791): `meta` `None`, `task_id` the
result of the caller's `Into<String>` conversion (line 4643), stored exactly (no trimming, MHR9),
`input_responses` the argument unchanged (any map, `{}` included; its keys are not compared with
outstanding input requests, although the field doc, lines 4633–4635, says each key MUST correspond
to one, MHR8, bug H64). Premise: the caller's conversion returns `task_id_string` (caller code).
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.UpdateTaskParams.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0)
    (input_responses :
      alloc.collections.btree.map.BTreeMap String serde_json.value.Value alloc.alloc.Global)
    (task_id_string : String)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string) :
    new coreconvertIntoT0StringInst task_id input_responses ⦃
      (result : model.UpdateTaskParams) =>
      result = { «meta» := none, task_id := task_id_string, input_responses } ⦄ :=
  rmcp.model.UpdateTaskParams.new_spec coreconvertIntoT0StringInst task_id input_responses
    task_id_string h_task_id_into

/--
info: 'Theorems.model.UpdateTaskParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.UpdateTaskParams.new

/-- **MH18 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4643, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.UpdateTaskParams.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0)
    (input_responses :
      alloc.collections.btree.map.BTreeMap String serde_json.value.Value alloc.alloc.Global)
    (e : Error) (h_task_id_into : coreconvertIntoT0StringInst.into task_id = fail e) :
    new coreconvertIntoT0StringInst task_id input_responses = fail e :=
  rmcp.model.UpdateTaskParams.new_fail coreconvertIntoT0StringInst task_id input_responses e
    h_task_id_into

/--
info: 'Theorems.model.UpdateTaskParams.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.UpdateTaskParams.new_fail

end rmcp.model.UpdateTaskParams

namespace rmcp.model.CancelTaskParams

/-- **Spec theorem for `rmcp::model::CancelTaskParams::new`** (MH19)

Exactly the struct of upstream lines 4673–4678 (patched 4818–4823): `meta` `None`, `task_id` the
result of the caller's `Into<String>` conversion (line 4676), stored exactly (no trimming, any
text, MHR9). Premise: the caller's conversion returns `task_id_string` (caller code). Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.CancelTaskParams.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0) (task_id_string : String)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = ok task_id_string) :
    new coreconvertIntoT0StringInst task_id ⦃ (result : model.CancelTaskParams) =>
      result = { «meta» := none, task_id := task_id_string } ⦄ :=
  rmcp.model.CancelTaskParams.new_spec coreconvertIntoT0StringInst task_id task_id_string
    h_task_id_into

/--
info: 'Theorems.model.CancelTaskParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CancelTaskParams.new

/-- **MH19 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4676, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CancelTaskParams.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (task_id : T0) (e : Error)
    (h_task_id_into : coreconvertIntoT0StringInst.into task_id = fail e) :
    new coreconvertIntoT0StringInst task_id = fail e :=
  rmcp.model.CancelTaskParams.new_fail coreconvertIntoT0StringInst task_id e h_task_id_into

/--
info: 'Theorems.model.CancelTaskParams.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CancelTaskParams.new_fail

end rmcp.model.CancelTaskParams

namespace rmcp.model.TaskStatusNotificationParams

/-- **Spec theorem for `rmcp::model::TaskStatusNotificationParams::with_meta`** (MH21)

`self` with `meta := Some(meta)`, `task` unchanged (upstream lines 4716–4719; patched 4861–4864):
a previous meta is replaced as a whole, not merged; the setter cannot clear it (MHR10). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.TaskStatusNotificationParams.with_meta
    (self : model.TaskStatusNotificationParams)
    («meta» : model.meta.NotificationMetaObject) :
    with_meta self «meta» ⦃ (result : model.TaskStatusNotificationParams) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.TaskStatusNotificationParams.with_meta_spec self «meta»

/--
info: 'Theorems.model.TaskStatusNotificationParams.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.TaskStatusNotificationParams.with_meta

end rmcp.model.TaskStatusNotificationParams

namespace rmcp.model.TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask

/-- **Spec theorem for `<TaskStatusNotificationParams as From<DetailedTask>>::from`** (MH22)

`Self::new(task)` (upstream lines 4722–4726; patched 4867–4871): `meta` `None`, `task` the
argument unchanged. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask.from
    (task : model.task.DetailedTask) :
    «from» task ⦃ (result : model.TaskStatusNotificationParams) =>
      result = { «meta» := none, task } ⦄ :=
  rmcp.model.TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask.from_spec task

/--
info: 'Theorems.model.TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask.from

end rmcp.model.TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask

namespace rmcp.model.ListSkillsResult

/-- **Spec theorem for `rmcp::model::ListSkillsResult::default`** (MH23, `Default`)

The hand-written `Default` of the `paginated_result!` body, upstream lines 1940–1944 (expansion at
lines 4753–4755; patched 1958–1962): `result_type` `Some(ResultType::COMPLETE)` (MHR11), `meta`,
`next_cursor`, `ttl_ms` and `cache_scope` `None` (MHR4, bug H58), `skills` empty. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListSkillsResult.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ListSkillsResult) =>
      result =
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := none, cache_scope := none,
          skills := alloc.vec.Vec.new model.skill.Skill } ⦄ :=
  rmcp.model.ListSkillsResult.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.model.ListSkillsResult.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListSkillsResult.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::ListSkillsResult::with_ttl_ms`** (MH25)

`self` with `ttl_ms := Some(ttl_ms)`, every other field unchanged (`paginated_result!` body,
upstream lines 1959–1962; expansion at lines 4753–4755; patched 1977–1980; any `u64`; replaces a
previous value, MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListSkillsResult.with_ttl_ms
    (self : model.ListSkillsResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.ListSkillsResult) =>
      result = { self with ttl_ms := some ttl_ms } ⦄ :=
  rmcp.model.ListSkillsResult.with_ttl_ms_spec self ttl_ms

/--
info: 'Theorems.model.ListSkillsResult.with_ttl_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListSkillsResult.with_ttl_ms

/-- **Spec theorem for `rmcp::model::ListSkillsResult::with_cache_scope`** (MH26)

`self` with `cache_scope := Some(cache_scope)`, every other field unchanged (`paginated_result!`
body, upstream lines 1965–1968; expansion at lines 4753–4755; patched 1983–1986; replaces a
previous value, MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListSkillsResult.with_cache_scope
    (self : model.ListSkillsResult) (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.ListSkillsResult) =>
      result = { self with cache_scope := some cache_scope } ⦄ :=
  rmcp.model.ListSkillsResult.with_cache_scope_spec self cache_scope

/--
info: 'Theorems.model.ListSkillsResult.with_cache_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListSkillsResult.with_cache_scope

end rmcp.model.ListSkillsResult

namespace rmcp.model.GetSkillRequestParams

/-- **Spec theorem for `rmcp::model::GetSkillRequestParams::new`** (MH27)

Exactly the struct of upstream lines 4771–4776 (patched 4916–4921): `meta` `None`, `uri` the
result of the caller's `Into<String>` conversion (line 4774), stored exactly (no trimming; any
text, not checked to be the URI of a `SKILL.md`, MHR9). Premise: the caller's conversion returns
`uri_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetSkillRequestParams.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.GetSkillRequestParams) =>
      result = { «meta» := none, uri := uri_string } ⦄ :=
  rmcp.model.GetSkillRequestParams.new_spec coreconvertIntoT0StringInst uri uri_string h_uri_into

/--
info: 'Theorems.model.GetSkillRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetSkillRequestParams.new

/-- **MH27 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4774, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetSkillRequestParams.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e :=
  rmcp.model.GetSkillRequestParams.new_fail coreconvertIntoT0StringInst uri e h_uri_into

/--
info: 'Theorems.model.GetSkillRequestParams.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetSkillRequestParams.new_fail

/-- **Spec theorem for `rmcp::model::GetSkillRequestParams::with_meta`** (MH28)

`self` with `meta := Some(meta)`, `uri` unchanged (upstream lines 4778–4781; patched 4923–4926):
a previous meta is replaced as a whole, not merged; the setter cannot clear it (MHR10). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetSkillRequestParams.with_meta (self : model.GetSkillRequestParams)
    («meta» : model.meta.RequestMetaObject) :
    with_meta self «meta» ⦃ (result : model.GetSkillRequestParams) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.GetSkillRequestParams.with_meta_spec self «meta»

/--
info: 'Theorems.model.GetSkillRequestParams.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetSkillRequestParams.with_meta

end rmcp.model.GetSkillRequestParams

namespace rmcp.model.ReadResourceDirectoryRequestParams

/-- **Spec theorem for `rmcp::model::ReadResourceDirectoryRequestParams::new`** (MH29)

Exactly the struct of upstream lines 4812–4818 (patched 4957–4963): `meta` and `cursor` `None`,
`uri` the result of the caller's `Into<String>` conversion (line 4816), stored exactly (no
trimming; any text, not checked to be a URI, MHR9). Premise: the caller's conversion returns
`uri_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceDirectoryRequestParams.new
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (uri_string : String)
    (h_uri_into : coreconvertIntoT0StringInst.into uri = ok uri_string) :
    new coreconvertIntoT0StringInst uri ⦃ (result : model.ReadResourceDirectoryRequestParams) =>
      result = { «meta» := none, cursor := none, uri := uri_string } ⦄ :=
  rmcp.model.ReadResourceDirectoryRequestParams.new_spec coreconvertIntoT0StringInst uri uri_string
    h_uri_into

/--
info: 'Theorems.model.ReadResourceDirectoryRequestParams.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceDirectoryRequestParams.new

/-- **MH29 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 4816, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceDirectoryRequestParams.new_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (uri : T0) (e : Error) (h_uri_into : coreconvertIntoT0StringInst.into uri = fail e) :
    new coreconvertIntoT0StringInst uri = fail e :=
  rmcp.model.ReadResourceDirectoryRequestParams.new_fail coreconvertIntoT0StringInst uri e
    h_uri_into

/--
info: 'Theorems.model.ReadResourceDirectoryRequestParams.new_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceDirectoryRequestParams.new_fail

/-- **Spec theorem for `rmcp::model::ReadResourceDirectoryRequestParams::with_cursor`** (MH30)

`self` with `cursor := Some(cursor.into())`, every other field (`meta`, `uri`) unchanged (upstream
lines 4820–4823; patched 4965–4968; `Cursor` is `String`, line 1843): the converted string stored
exactly (no trimming, any text, `""` included), replacing a previous cursor; the setter takes the
bare value and cannot clear the cursor (unlike RP01, MHR10). Premise: the caller's conversion
returns `cursor_string` (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceDirectoryRequestParams.with_cursor
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ReadResourceDirectoryRequestParams) (cursor : T0) (cursor_string : String)
    (h_cursor_into : coreconvertIntoT0StringInst.into cursor = ok cursor_string) :
    with_cursor coreconvertIntoT0StringInst self cursor ⦃
      (result : model.ReadResourceDirectoryRequestParams) =>
      result = { self with cursor := some cursor_string } ⦄ :=
  rmcp.model.ReadResourceDirectoryRequestParams.with_cursor_spec coreconvertIntoT0StringInst self
    cursor cursor_string h_cursor_into

/--
info: 'Theorems.model.ReadResourceDirectoryRequestParams.with_cursor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceDirectoryRequestParams.with_cursor

/-- **MH30 failure companion**: if the caller's conversion fails with `e`, `with_cursor` fails with
`e` (line 4821, the only fallible step). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceDirectoryRequestParams.with_cursor_fail
    {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ReadResourceDirectoryRequestParams) (cursor : T0) (e : Error)
    (h_cursor_into : coreconvertIntoT0StringInst.into cursor = fail e) :
    with_cursor coreconvertIntoT0StringInst self cursor = fail e :=
  rmcp.model.ReadResourceDirectoryRequestParams.with_cursor_fail coreconvertIntoT0StringInst self
    cursor e h_cursor_into

/--
info: 'Theorems.model.ReadResourceDirectoryRequestParams.with_cursor_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceDirectoryRequestParams.with_cursor_fail

/-- **Spec theorem for `rmcp::model::ReadResourceDirectoryRequestParams::with_meta`** (MH31)

`self` with `meta := Some(meta)`, every other field (`cursor`, `uri`) unchanged (upstream lines
4825–4828; patched 4970–4973): a previous meta is replaced as a whole, not merged; the setter
cannot clear it (MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceDirectoryRequestParams.with_meta
    (self : model.ReadResourceDirectoryRequestParams)
    («meta» : model.meta.RequestMetaObject) :
    with_meta self «meta» ⦃ (result : model.ReadResourceDirectoryRequestParams) =>
      result = { self with «meta» := some «meta» } ⦄ :=
  rmcp.model.ReadResourceDirectoryRequestParams.with_meta_spec self «meta»

/--
info: 'Theorems.model.ReadResourceDirectoryRequestParams.with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceDirectoryRequestParams.with_meta

end rmcp.model.ReadResourceDirectoryRequestParams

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
theorem _root_.Theorems.model.ClientRequest.method (self : model.ClientRequest)
    (h_size : ∀ c, self = .CustomRequest c → UsizeFits c.method) :
    method self ⦃ (result : Str) =>
      result.val = utf8Bytes (clientRequestMethod self) ⦄ :=
  rmcp.model.ClientRequest.method_spec self h_size

/--
info: 'Theorems.model.ClientRequest.method' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ClientRequest.method

/-- **MH32 failure companion** (Lean only): a custom request whose method has more than
`usize::MAX` UTF-8 bytes fails with `maximumSizeExceeded` (the `String::as_str` model, line 4954;
no Rust `String` is that long). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ClientRequest.method_fail
    (c : model.CustomRequest) (h_big : Usize.max < c.method.utf8ByteSize) :
    method (.CustomRequest c) = fail .maximumSizeExceeded :=
  rmcp.model.ClientRequest.method_fail c h_big

/--
info: 'Theorems.model.ClientRequest.method_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ClientRequest.method_fail

end rmcp.model.ClientRequest

namespace rmcp.model.ClientResult

/-- **Spec theorem for `rmcp::model::ClientResult::empty`** (MH33)

`ClientResult::EmptyResult(EmptyResult {})` (upstream lines 4978–4980; patched 5123–5125; the unit
argument is ignored, MHR12). Linkage `patch-18` through the type `CreateMessageResult` of the enum
(decision MHD5). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ClientResult.empty :
    empty () ⦃ (result : model.ClientResult) => result = .EmptyResult () ⦄ :=
  rmcp.model.ClientResult.empty_spec

/--
info: 'Theorems.model.ClientResult.empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ClientResult.empty

end rmcp.model.ClientResult

namespace rmcp.model.ServerResult

/-- **Spec theorem for `rmcp::model::ServerResult::empty`** (MH34)

`ServerResult::EmptyResult(EmptyResult {})` (upstream lines 5037–5039; patched 5182–5184; the unit
argument is ignored, MHR12). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.empty :
    empty () ⦃ (result : model.ServerResult) => result = .EmptyResult () ⦄ :=
  rmcp.model.ServerResult.empty_spec

/--
info: 'Theorems.model.ServerResult.empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.empty

/-- **Spec theorem for `rmcp::model::ServerResult::task_ack`** (MH35)

`ServerResult::TaskAckResult(TaskAckResult::new())` (upstream lines 5043–5045; patched
5188–5190): the acknowledgement `{ result_type: ResultType::COMPLETE, meta: None }` (Q14,
`task.rs` lines 426–430; the text of `COMPLETE` is `"complete"`, `model.rs` line 1033), as the
method doc says (lines 5041–5042). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.task_ack :
    task_ack () ⦃ (result : model.ServerResult) =>
      result = .TaskAckResult { result_type := model.ResultType.COMPLETE, «meta» := none } ⦄ :=
  rmcp.model.ServerResult.task_ack_spec

/--
info: 'Theorems.model.ServerResult.task_ack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.task_ack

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
theorem _root_.Theorems.model.ServerResult.strip_result_type_for_legacy_peer
    (self : model.ServerResult) :
    strip_result_type_for_legacy_peer self ⦃ (result : model.ServerResult) =>
      result = legacyStripped self ⦄ :=
  rmcp.model.ServerResult.strip_result_type_for_legacy_peer_spec self

/--
info: 'Theorems.model.ServerResult.strip_result_type_for_legacy_peer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.strip_result_type_for_legacy_peer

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
theorem _root_.Theorems.model.ServerResult.fill_missing_cache_hints (self : model.ServerResult) :
    fill_missing_cache_hints self ⦃ (result : model.ServerResult) =>
      result = hintsFilled self ⦄ :=
  rmcp.model.ServerResult.fill_missing_cache_hints_spec self

/--
info: 'Theorems.model.ServerResult.fill_missing_cache_hints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.fill_missing_cache_hints

end rmcp.model.ServerResult

namespace rmcp.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification

/-- **Spec theorem for `<ServerNotification as TryInto<CancelledNotification>>::try_into`** (MH38)

`Ok(t)` for `CancelledNotification(t)`, the envelope moved unchanged (its params, `request_id: None`
included, and its extensions), and `Err(self)` for each of the nine other variants, the
notification returned unchanged (upstream lines 5145–5154; patched 5297–5306; MHR5). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification.try_into
    (self : model.ServerNotification) :
    try_into self ⦃ (result : core.result.Result (model.Notification
      model.CancelledNotificationMethod model.CancelledNotificationParam)
      model.ServerNotification) =>
      match self with
      | .CancelledNotification t => result = .Ok t
      | _ => result = .Err self ⦄ :=
  rmcp.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification.try_into_spec
    self

/--
info: 'Theorems.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification.try_into' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification.try_into

end rmcp.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification

namespace rmcp.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification

/-- **Spec theorem for `<ClientNotification as TryInto<CancelledNotification>>::try_into`** (MH39)

`Ok(t)` for `CancelledNotification(t)`, the envelope moved unchanged (`request_id: None`
included), and `Err(self)` for each of the four other variants, the notification returned
unchanged (upstream lines 5156–5165; patched 5308–5317; MHR5). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification.try_into
    (self : model.ClientNotification) :
    try_into self ⦃ (result : core.result.Result (model.Notification
      model.CancelledNotificationMethod model.CancelledNotificationParam)
      model.ClientNotification) =>
      match self with
      | .CancelledNotification t => result = .Ok t
      | _ => result = .Err self ⦄ :=
  rmcp.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification.try_into_spec
    self

/--
info: 'Theorems.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification.try_into' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification.try_into

end rmcp.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification

/-! ## Compositions: the joint lemmas, C03, the completion API and the subscription filter API
compositions -/

/-- Joint lemma (plan Section 16.1) M10 `= (M11 = 0)`: `is_empty` is `len = 0`, as computations. -/
theorem Theorems.model.SamplingContent.is_empty_eq_len_eq_zero
    {T : Type} (self : model.SamplingContent T) :
    rmcp.model.SamplingContent.is_empty self =
      (do let n ← rmcp.model.SamplingContent.len self; ok (decide (n.val = 0))) :=
  rmcp.model.SamplingContent.is_empty_eq_len_eq_zero self

/--
info: 'Theorems.model.SamplingContent.is_empty_eq_len_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.is_empty_eq_len_eq_zero

/-- Joint lemma (plan Section 16.1) M12 `= (M09).head?`: `first` is the head of `into_vec`, as
computations. -/
theorem Theorems.model.SamplingContent.first_eq_head?_into_vec
    {T : Type} (self : model.SamplingContent T) :
    rmcp.model.SamplingContent.first self =
      (do let v ← rmcp.model.SamplingContent.into_vec self; ok v.val.head?) :=
  rmcp.model.SamplingContent.first_eq_head?_into_vec self

/--
info: 'Theorems.model.SamplingContent.first_eq_head?_into_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.first_eq_head?_into_vec

/-- Joint lemma (plan Section 16.1) M11 `= (M09).length`: `len` is the length of `into_vec`, as
computations. -/
theorem Theorems.model.SamplingContent.len_eq_len_into_vec
    {T : Type} (self : model.SamplingContent T) :
    rmcp.model.SamplingContent.len self =
      (do let v ← rmcp.model.SamplingContent.into_vec self; ok (alloc.vec.Vec.len v)) :=
  rmcp.model.SamplingContent.len_eq_len_into_vec self

/--
info: 'Theorems.model.SamplingContent.len_eq_len_into_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SamplingContent.len_eq_len_into_vec

/-- Joint lemma (plan Section 16.1): the calls M01–M04 all succeed and exactly one of their
results is `some`. -/
theorem Theorems.model.JsonRpcMessage.exactly_one_some
    {Req Resp Noti : Type} (self : model.JsonRpcMessage Req Resp Noti) :
    (do
      let a ← rmcp.model.JsonRpcMessage.into_request self
      let b ← rmcp.model.JsonRpcMessage.into_response self
      let c ← rmcp.model.JsonRpcMessage.into_notification self
      let d ← rmcp.model.JsonRpcMessage.into_error self
      ok [a.isSome, b.isSome, c.isSome, d.isSome])
      ⦃ (result : List Bool) => result.count true = 1 ⦄ :=
  rmcp.model.JsonRpcMessage.exactly_one_some self

/--
info: 'Theorems.model.JsonRpcMessage.exactly_one_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.JsonRpcMessage.exactly_one_some

/-- C03 `into_result_eq` (plan Section 16.4; uses M02, M04, M05): `into_result` is `into_response`
mapped to `(Ok r, Some i)`, or else `into_error` mapped to `(Err e, i)`; an equation of computations
over the translated functions, for every message. -/
theorem Theorems.model.into_result_eq {Req Resp Noti : Type}
    (m : model.JsonRpcMessage Req Resp Noti) :
    rmcp.model.JsonRpcMessage.into_result m = (do
      let r ← rmcp.model.JsonRpcMessage.into_response m
      let e ← rmcp.model.JsonRpcMessage.into_error m
      ok ((r.map fun (x, i) => (core.result.Result.Ok x, some i)) <|>
        (e.map fun (x, i) => (core.result.Result.Err x, i)))) :=
  rmcp.model.into_result_eq m

/--
info: 'Theorems.model.into_result_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.into_result_eq

namespace rmcp.model.CompletionInfo

/-- **F12 after F08**: every `CompletionInfo` that `with_all_values` returns passes `validate`.
It covers only successful calls and does not show that any call succeeds (`with_all_values_spec`
says when one does). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_all_values_validate
    (values : alloc.vec.Vec String) (info : model.CompletionInfo)
    (h_with_all_values : with_all_values values = ok (.Ok info)) :
    validate info ⦃ (result : core.result.Result Unit String) =>
      result = .Ok () ⦄ :=
  rmcp.model.CompletionInfo.with_all_values_validate values info h_with_all_values

/--
info: 'Theorems.model.CompletionInfo.with_all_values_validate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_all_values_validate

/-- **F12 after F09**: every `CompletionInfo` that `with_pagination` returns passes `validate`,
whatever `total` and `has_more` (R1, bug H46, R2, bug H47). It covers only successful calls and does
not show that any call succeeds (`with_pagination_spec` says when one does). Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_pagination_validate
    (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) (info : model.CompletionInfo)
    (h_with_pagination : with_pagination values total has_more = ok (.Ok info)) :
    validate info ⦃ (result : core.result.Result Unit String) =>
      result = .Ok () ⦄ :=
  rmcp.model.CompletionInfo.with_pagination_validate values total has_more info h_with_pagination

/--
info: 'Theorems.model.CompletionInfo.with_pagination_validate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_pagination_validate

/-- **F10 after F08**: a `CompletionInfo` from `with_all_values` reports no more results (line
3623: `has_more: Some(false)`). It covers only successful calls and does not show that any call
succeeds (`with_all_values_spec` says when one does). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_all_values_has_more_results
    (values : alloc.vec.Vec String)
    (info : model.CompletionInfo)
    (h_with_all_values : with_all_values values = ok (.Ok info)) :
    has_more_results info ⦃ (result : Bool) =>
      result = false ⦄ :=
  rmcp.model.CompletionInfo.with_all_values_has_more_results values info h_with_all_values

/--
info: 'Theorems.model.CompletionInfo.with_all_values_has_more_results' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_all_values_has_more_results

/-- **F11 after F08**: a `CompletionInfo` from `with_all_values` reports the number of its values
as the total (line 3622). It covers only successful calls and does not show that any call
succeeds (`with_all_values_spec` says when one does). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_all_values_total_available
    (values : alloc.vec.Vec String)
    (info : model.CompletionInfo)
    (h_with_all_values : with_all_values values = ok (.Ok info)) :
    total_available info ⦃ (result : Option U32) =>
      ∃ total : U32, result = some total ∧ total.val = values.val.length ⦄ :=
  rmcp.model.CompletionInfo.with_all_values_total_available values info h_with_all_values

/--
info: 'Theorems.model.CompletionInfo.with_all_values_total_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_all_values_total_available

/-- **F10 after F09**: a `CompletionInfo` from `with_pagination` reports the given `has_more`
(line 3637). It covers only successful calls and does not show that any call succeeds
(`with_pagination_spec` says when one does). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_pagination_has_more_results
    (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) (info : model.CompletionInfo)
    (h_with_pagination : with_pagination values total has_more = ok (.Ok info)) :
    has_more_results info ⦃ (result : Bool) =>
      result = has_more ⦄ :=
rmcp.model.CompletionInfo.with_pagination_has_more_results values total has_more info
    h_with_pagination

/--
info: 'Theorems.model.CompletionInfo.with_pagination_has_more_results' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_pagination_has_more_results

/-- **F11 after F09**: a `CompletionInfo` from `with_pagination` reports the given `total`, not
checked against the values (line 3636; R1, bug H46). It covers only successful calls and does not
show that any call succeeds (`with_pagination_spec` says when one does). Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.CompletionInfo.with_pagination_total_available
    (values : alloc.vec.Vec String) (total : Option U32)
    (has_more : Bool) (info : model.CompletionInfo)
    (h_with_pagination : with_pagination values total has_more = ok (.Ok info)) :
    total_available info ⦃ (result : Option U32) =>
      result = total ⦄ :=
rmcp.model.CompletionInfo.with_pagination_total_available values total has_more info
    h_with_pagination

/--
info: 'Theorems.model.CompletionInfo.with_pagination_total_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CompletionInfo.with_pagination_total_available

end rmcp.model.CompletionInfo

namespace rmcp.model.Reference

/-- **F15 = `Prompt` ∘ F19**: `Reference::for_prompt(n)` and
`Reference::Prompt(PromptReference::new(n))` are the same `Result`, for every instance and
argument, failure included (lines 3721–3724, 3782–3785; R4). Placement: two top-level functions,
`Specs`. -/
theorem _root_.Theorems.model.Reference.for_prompt_eq_promptReference_new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) («name» : T0) :
    for_prompt coreconvertIntoT0StringInst «name» =
      (do
        let p ← model.PromptReference.new coreconvertIntoT0StringInst «name»
        ok (model.Reference.Prompt p)) :=
  rmcp.model.Reference.for_prompt_eq_promptReference_new coreconvertIntoT0StringInst «name»

/--
info: 'Theorems.model.Reference.for_prompt_eq_promptReference_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Reference.for_prompt_eq_promptReference_new

/-- **F16 = `Resource` ∘ F18**: `Reference::for_resource(u)` and
`Reference::Resource(ResourceTemplateReference::new(u))` are the same `Result`, for every instance
and argument, failure included (lines 3729, 3766). Placement: two top-level functions, `Specs`. -/
theorem _root_.Theorems.model.Reference.for_resource_eq_resourceTemplateReference_new {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (uri : T0) :
    for_resource coreconvertIntoT0StringInst uri =
      (do
        let r ← model.ResourceTemplateReference.new coreconvertIntoT0StringInst uri
        ok (model.Reference.Resource r)) :=
  rmcp.model.Reference.for_resource_eq_resourceTemplateReference_new coreconvertIntoT0StringInst uri

/--
info: 'Theorems.model.Reference.for_resource_eq_resourceTemplateReference_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

-/
#guard_msgs in
#print axioms Theorems.model.Reference.for_resource_eq_resourceTemplateReference_new

end rmcp.model.Reference

namespace rmcp.model.SubscriptionFilter

/-- **`builder().build()` is `new()`** (Z11 ∘ Z02 against Z01): the same `Result`, the filter
with every field `None` (lines 2262, 2267, 2396; both through the derived `Default`, lines 2240,
2351). No premise. -/
theorem _root_.Theorems.model.SubscriptionFilter.builder_build_eq_new :
    (do let b ← builder; SubscriptionFilterBuilder.build b) = new :=
  rmcp.model.SubscriptionFilter.builder_build_eq_new

/--
info: 'Theorems.model.SubscriptionFilter.builder_build_eq_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.builder_build_eq_new

/-- **`is_subset_of` is reflexive** (Z04): `a.is_subset_of(&a)` is `true` for every filter `a`
(each `Some(true)` flag of `a` is one of `a`; each URI of `a`'s list is in `a`'s list). No
premise. -/
theorem _root_.Theorems.model.SubscriptionFilter.is_subset_of_refl (a : model.SubscriptionFilter) :
    is_subset_of a a = ok true :=
  rmcp.model.SubscriptionFilter.is_subset_of_refl a

/--
info: 'Theorems.model.SubscriptionFilter.is_subset_of_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.is_subset_of_refl

/-- **`is_subset_of` is transitive** (Z04): if `a.is_subset_of(&b)` and `b.is_subset_of(&c)` are
`true`, so is `a.is_subset_of(&c)`. Premise: the two successful calls (the statement covers only
those; `is_subset_of_spec` shows that every call succeeds). -/
theorem _root_.Theorems.model.SubscriptionFilter.is_subset_of_trans
    (a b c : model.SubscriptionFilter)
    (h_ab : is_subset_of a b = ok true) (h_bc : is_subset_of b c = ok true) :
    is_subset_of a c = ok true :=
  rmcp.model.SubscriptionFilter.is_subset_of_trans a b c h_ab h_bc

/--
info: 'Theorems.model.SubscriptionFilter.is_subset_of_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.is_subset_of_trans

/-- **The intersection is a subset of its left argument** (Z04 ∘ Z03): for all filters `a`, `b`,
`a.intersection(&b).is_subset_of(&a)` is `true`, also for `Some(false)` flags and empty lists
(ZR2, ZR6). No premise. -/
theorem _root_.Theorems.model.SubscriptionFilter.intersection_is_subset_of_left
    (a b : model.SubscriptionFilter) :
    (do let r ← intersection a b; is_subset_of r a) = ok true :=
  rmcp.model.SubscriptionFilter.intersection_is_subset_of_left a b

/--
info: 'Theorems.model.SubscriptionFilter.intersection_is_subset_of_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.intersection_is_subset_of_left

/-- **The intersection is a subset of its right argument** (Z04 ∘ Z03): for all filters `a`, `b`,
`a.intersection(&b).is_subset_of(&b)` is `true` (although the URI list follows `a`'s order and
multiplicity, ZR1, ZR8). No premise. -/
theorem _root_.Theorems.model.SubscriptionFilter.intersection_is_subset_of_right
    (a b : model.SubscriptionFilter) :
    (do let r ← intersection a b; is_subset_of r b) = ok true :=
  rmcp.model.SubscriptionFilter.intersection_is_subset_of_right a b

/--
info: 'Theorems.model.SubscriptionFilter.intersection_is_subset_of_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.intersection_is_subset_of_right

/-- **`supported_by` gives a subset** (Z04 ∘ Z05): for every filter `a` and capabilities `c`,
`a.supported_by(&c).is_subset_of(&a)` is `true`. No premise. -/
theorem _root_.Theorems.model.SubscriptionFilter.supported_by_is_subset_of
    (a : model.SubscriptionFilter)
    (capabilities : model.capabilities.ServerCapabilities) :
    (do let r ← supported_by a capabilities; is_subset_of r a) = ok true :=
  rmcp.model.SubscriptionFilter.supported_by_is_subset_of a capabilities

/--
info: 'Theorems.model.SubscriptionFilter.supported_by_is_subset_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.supported_by_is_subset_of

/-- **`supported_by` is idempotent** (Z05 ∘ Z05): `a.supported_by(&c).supported_by(&c)` is
`a.supported_by(&c)`, the same `Result`, for every filter `a` and capabilities `c`. No
premise. -/
theorem _root_.Theorems.model.SubscriptionFilter.supported_by_supported_by
    (a : model.SubscriptionFilter)
    (capabilities : model.capabilities.ServerCapabilities) :
    (do let r ← supported_by a capabilities; supported_by r capabilities) =
      supported_by a capabilities :=
  rmcp.model.SubscriptionFilter.supported_by_supported_by a capabilities

/--
info: 'Theorems.model.SubscriptionFilter.supported_by_supported_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.supported_by_supported_by

/-- **The `subscriptions/listen` pipeline accepts only requested and advertised categories**
(Z03, Z04, Z05): with `advertised = requested.supported_by(&capabilities)`, `handler_accepted =
requested.intersection(&candidate)` and `accepted = handler_accepted.intersection(&advertised)`
(the computation of `handler/server.rs` lines 189–191), both `accepted.is_subset_of(&requested)`
(the client's check, `service/client.rs` line 1349) and `accepted.is_subset_of(&advertised)` are
`true`, for every `requested`, `candidate` (the handler's `accepted_subscription_filter` result)
and `capabilities`. It does not cover the serialization of `accepted` between server and client.
No premise. -/
theorem _root_.Theorems.model.SubscriptionFilter.listen_accepted_is_subset_of
    (requested candidate : model.SubscriptionFilter)
    (capabilities : model.capabilities.ServerCapabilities) :
    (do
      let advertised ← supported_by requested capabilities
      let handler_accepted ← intersection requested candidate
      let accepted ← intersection handler_accepted advertised
      let to_requested ← is_subset_of accepted requested
      let to_advertised ← is_subset_of accepted advertised
      ok (to_requested, to_advertised)) = ok (true, true) :=
  rmcp.model.SubscriptionFilter.listen_accepted_is_subset_of requested candidate capabilities

/--
info: 'Theorems.model.SubscriptionFilter.listen_accepted_is_subset_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionFilter.listen_accepted_is_subset_of

end rmcp.model.SubscriptionFilter

/-! ## Compositions of the initialization and discovery API (I01–I35) -/

namespace rmcp.model.ProtocolVersion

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

/-- **`known_up_to` is monotone** (I04): if the UTF-8 bytes of `a` are lexicographically `≤` those
of `b`, the versions known up to `a` are a prefix of those known up to `b` (both are prefixes of
`KNOWN_VERSIONS` selected by `≤ max`, upstream lines 263–269; patched through hunk K1). About the
translated `known_up_to`; takes the successful calls `known_up_to a = ok ra` and
`known_up_to b = ok rb` as hypotheses (it covers only that case; `known_up_to_spec` shows when calls
succeed). Placement: top-level composition, `Specs`. -/
theorem _root_.Theorems.model.ProtocolVersion.known_up_to_prefix_of_le (a b : model.ProtocolVersion)
    (ra rb : Slice model.ProtocolVersion) (h_le : versionBytes a ≤ versionBytes b)
    (h_a : known_up_to a = ok ra) (h_b : known_up_to b = ok rb) :
    ra.val <+: rb.val :=
  rmcp.model.ProtocolVersion.known_up_to_prefix_of_le a b ra rb h_le h_a h_b

/--
info: 'Theorems.model.ProtocolVersion.known_up_to_prefix_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.known_up_to_prefix_of_le

/-- **`known_up_to` at a known version** (I04; upstream tests
`known_up_to_includes_the_ceiling_itself` and
`known_up_to_the_newest_version_yields_every_known_version`, lines 5215–5229, and the doc test,
lines 253–261): for the `i`-th entry of `KNOWN_VERSIONS` (lines 204–210), `known_up_to` returns the
first `i + 1` entries (the ceiling itself included). No premise (the entries are borrowed).
Placement: top-level composition, `Specs` (patch-17). -/
theorem _root_.Theorems.model.ProtocolVersion.known_up_to_getElem_known_versions
    (i : Nat) (h_i : i < KNOWN_VERSIONS.val.length) :
    known_up_to KNOWN_VERSIONS.val[i] ⦃ (result : Slice model.ProtocolVersion) =>
      result.val = KNOWN_VERSIONS.val.take (i + 1) ⦄ :=
  rmcp.model.ProtocolVersion.known_up_to_getElem_known_versions i h_i

/--
info: 'Theorems.model.ProtocolVersion.known_up_to_getElem_known_versions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ProtocolVersion.known_up_to_getElem_known_versions

end rmcp.model.ProtocolVersion

namespace rmcp.model.InitializeResult

/-- **`InitializeResult::default()` is `InitializeResult::new(ServerCapabilities::default())`**
(I23, I07; patch-02 test `i17_initialize_result`): the two computations of the translated code
are equal (upstream lines 1591–1601 and 1298–1306: both use `ProtocolVersion::default()`,
`Implementation::from_build_env()`, `None`, `None`). No premise. Placement: top-level composition
(both top-level; `ServerCapabilities::default` is the derived impl), `Specs`. -/
theorem _root_.Theorems.model.InitializeResult.default_eq_new :
    Insts.CoreDefaultDefault.default =
      (do
        let capabilities ← model.capabilities.ServerCapabilities.Insts.CoreDefaultDefault.default
        new capabilities) :=
  rmcp.model.InitializeResult.default_eq_new

/--
info: 'Theorems.model.InitializeResult.default_eq_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeResult.default_eq_new

end rmcp.model.InitializeResult

namespace rmcp.model.InitializeRequestParams

/-- **`InitializeRequestParams::default()` is
`InitializeRequestParams::new(ClientCapabilities::default(), Implementation::default())`** (I24,
I05, I29): the two computations of the translated code are equal (upstream lines 1604–1613,
1250–1257, 1702–1706: both give no meta, `ProtocolVersion::default()`, and
`Implementation::default()` is `from_build_env()`). No premise. Placement: top-level composition
(all three top-level; `ClientCapabilities::default` is the derived impl), `Specs`. -/
theorem _root_.Theorems.model.InitializeRequestParams.default_eq_new :
    Insts.CoreDefaultDefault.default =
      (do
        let capabilities ← model.capabilities.ClientCapabilities.Insts.CoreDefaultDefault.default
        let client_info ← model.Implementation.Insts.CoreDefaultDefault.default
        new capabilities client_info) :=
  rmcp.model.InitializeRequestParams.default_eq_new

/--
info: 'Theorems.model.InitializeRequestParams.default_eq_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.InitializeRequestParams.default_eq_new

end rmcp.model.InitializeRequestParams

namespace rmcp.model.ServerPeerInfo

/-- **Discovery round trip: `DiscoverResult::from_server_info`, then
`ServerPeerInfo::from_discover_result`** (I19, I22; patch-02 test
`i17_discover_result_server_info`): the peer information a client builds from the discovery
result of a server configuration has the protocol version the client passes (the configuration's
own version is dropped, IR6), the configuration's capabilities and instructions, the server
information
`ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_config.server_info)`
(opaque round trip, unopened; that it is `Some(server_info)` is tested in Rust, not stated, IR8),
and as meta the configuration's meta with the server-information key
set to the encoding (the one-entry map if the configuration had none; `Inserted`) (upstream lines
1539–1561, 1576–1588). `Inserted` determines the entries for a sorted map (every Rust
`BTreeMap`); the entry order of an unsorted map, which exists only in Lean, is not stated. Premise
(KF): the configuration's meta, if present, satisfies `KeysFit` (every key at most `usize::MAX`
UTF-8 bytes, met by every Rust map). Placement: top-level composition, `Specs` (patch-17). -/
theorem _root_.Theorems.model.ServerPeerInfo.from_discover_result_from_server_info
    (supported_versions : alloc.vec.Vec model.ProtocolVersion)
    (server_config : model.InitializeResult) (protocol_version : model.ProtocolVersion)
    (h_keys : ∀ m, server_config.meta = some m → KeysFit m) :
    (do
      let d ← model.DiscoverResult.from_server_info supported_versions server_config
      from_discover_result protocol_version d) ⦃ (peer_info : model.ServerPeerInfo) =>
      peer_info.protocol_version = protocol_version ∧
      peer_info.capabilities = server_config.capabilities ∧
      peer_info.server_info =
        ExtModel.decodeImplementationOwned
          (ExtModel.encodeImplementation server_config.server_info) ∧
      peer_info.instructions = server_config.instructions ∧
      ∃ m : model.meta.MetaObject, peer_info.meta = some m ∧
        match server_config.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo",
              ExtModel.encodeImplementation server_config.server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_config.server_info) m ⦄ :=
  rmcp.model.ServerPeerInfo.from_discover_result_from_server_info supported_versions server_config
    protocol_version h_keys

/--
info: 'Theorems.model.ServerPeerInfo.from_discover_result_from_server_info' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerPeerInfo.from_discover_result_from_server_info

/-- **Discovery round trip for a server information that round-trips** (I19, I22; patch-02 test
`i17_discover_result_server_info`): as `from_discover_result_from_server_info`, and if
`server_config.server_info` itself survives the opaque serde round trip (premise (RT) `h_rt` on this
value only; no round trip is assumed for other values, `formal/docs/TRUSTED_BASE.md`, "Serde
outcomes", decision YD1), the peer information's server information is
`Some(server_config.server_info)` (recorded behaviour IR8; (RT) concerns opaque constants, so no
Lean proof can discharge it; it is backed only by the Rust tests `i17_external_models` and
`i17_discover_result_server_info`): the protocol version the client passes (IR6, IR7), the
configuration's capabilities and instructions, and as meta the configuration's meta with the
server-information key set to the encoding (upstream lines 1539–1561, 1576–1588). `Inserted`
determines the entries for a sorted map (every Rust `BTreeMap`); the entry order of an unsorted map,
which exists only in Lean, is not stated. Premise (KF): the configuration's meta, if present,
satisfies `KeysFit` (met by every Rust map). Placement: top-level composition, `Specs`
(patch-17). -/
theorem _root_.Theorems.model.ServerPeerInfo.from_discover_result_from_server_info_of_decode_encode
    (supported_versions : alloc.vec.Vec model.ProtocolVersion)
    (server_config : model.InitializeResult) (protocol_version : model.ProtocolVersion)
    (h_keys : ∀ m, server_config.meta = some m → KeysFit m)
    (h_rt : ExtModel.decodeImplementationOwned
      (ExtModel.encodeImplementation server_config.server_info) = some server_config.server_info) :
    (do
      let d ← model.DiscoverResult.from_server_info supported_versions server_config
      from_discover_result protocol_version d) ⦃ (peer_info : model.ServerPeerInfo) =>
      peer_info.protocol_version = protocol_version ∧
      peer_info.capabilities = server_config.capabilities ∧
      peer_info.server_info = some server_config.server_info ∧
      peer_info.instructions = server_config.instructions ∧
      ∃ m : model.meta.MetaObject, peer_info.meta = some m ∧
        match server_config.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo",
              ExtModel.encodeImplementation server_config.server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_config.server_info) m ⦄ :=
  rmcp.model.ServerPeerInfo.from_discover_result_from_server_info_of_decode_encode
    supported_versions server_config protocol_version h_keys h_rt

/--
info: 'Theorems.model.ServerPeerInfo.from_discover_result_from_server_info_of_decode_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerPeerInfo.from_discover_result_from_server_info_of_decode_encode

end rmcp.model.ServerPeerInfo

/-! ## Vectors and compositions of the sampling API (O01–O45) -/

namespace rmcp.model.CreateMessageRequestParams

/-- **O34 without tool items**: if no item of any message is a `ToolUse` or a `ToolResult`
(only text, image and audio, or no item), `validate` returns `Ok(())`: no role or mixing rule
applies and nothing becomes pending. No premise (nothing is pushed, no error text is built).
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_eq_ok_of_no_tool_items
    (self : model.CreateMessageRequestParams)
    (h_items : ∀ msg ∈ self.messages.val, ∀ item ∈ contentItems msg.content,
      isToolUse item = false ∧ isToolResult item = false) :
    validate self ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_eq_ok_of_no_tool_items self h_items

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_eq_ok_of_no_tool_items' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_eq_ok_of_no_tool_items

/-- **O34 vector (OR1, bug H51)**: messages `[assistant use a, assistant use a, user result a]`
(each a `Single` item; every other field of the items and messages arbitrary): `Ok(())`, the one
result removes both pending copies of `a` (upstream line 3368). Rust test `o18_validate_balance`.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_duplicate_tool_use_ids
    (self : model.CreateMessageRequestParams)
    (tu₁ tu₂ : model.content.ToolUseContent) (tr : model.content.ToolResultContent)
    (meta₁ meta₂ meta₃ : Option model.meta.MetaObject)
    (h_tu₁ : tu₁.id = "a") (h_tu₂ : tu₂.id = "a") (h_tr : tr.tool_use_id = "a")
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolUse tu₁), «meta» := meta₁ },
       { role := .Assistant, content := .Single (.ToolUse tu₂), «meta» := meta₂ },
       { role := .User, content := .Single (.ToolResult tr), «meta» := meta₃ }]) :
    validate self ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_duplicate_tool_use_ids self tu₁ tu₂ tr meta₁ meta₂
    meta₃ h_tu₁ h_tu₂ h_tr h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_duplicate_tool_use_ids' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_duplicate_tool_use_ids

/-- **O34 vector (OR1, bug H51, one message)**: messages `[assistant [use a, use a], user result
a]`: `Ok(())`. Rust test `o18_validate_balance`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_duplicate_tool_use_ids_multiple
    (self : model.CreateMessageRequestParams)
    (tu₁ tu₂ : model.content.ToolUseContent) (tr : model.content.ToolResultContent)
    (items : alloc.vec.Vec model.SamplingMessageContentBlock)
    (meta₁ meta₂ : Option model.meta.MetaObject)
    (h_tu₁ : tu₁.id = "a") (h_tu₂ : tu₂.id = "a") (h_tr : tr.tool_use_id = "a")
    (h_items : items.val = [.ToolUse tu₁, .ToolUse tu₂])
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Multiple items, «meta» := meta₁ },
       { role := .User, content := .Single (.ToolResult tr), «meta» := meta₂ }]) :
    validate self ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_duplicate_tool_use_ids_multiple self tu₁ tu₂ tr
    items meta₁ meta₂ h_tu₁ h_tu₂ h_tr h_items h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_duplicate_tool_use_ids_multiple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_duplicate_tool_use_ids_multiple

/-- **O34 vector (OR2, result before use)**: messages `[user result a, assistant use a]`:
`Err("ToolResult with toolUseId 'a' has no matching ToolUse")` (line 3362: `a` is not yet
pending; the pass stops at the first message, so the later tool use, whatever its id, is never
read). Rust test `o18_validate_balance`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_tool_result_before_tool_use
    (self : model.CreateMessageRequestParams)
    (tu : model.content.ToolUseContent) (tr : model.content.ToolResultContent)
    (meta₁ meta₂ : Option model.meta.MetaObject)
    (h_tr : tr.tool_use_id = "a")
    (h_messages : self.messages.val =
      [{ role := .User, content := .Single (.ToolResult tr), «meta» := meta₁ },
       { role := .Assistant, content := .Single (.ToolUse tu), «meta» := meta₂ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolResult with toolUseId 'a' has no matching ToolUse" ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_tool_result_before_tool_use self tu tr meta₁ meta₂
    h_tr h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_tool_result_before_tool_use' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_tool_result_before_tool_use

/-- **O34 vector (OR2, repeated result)**: messages `[assistant use a, user result a, user result
a]`: `Err("ToolResult with toolUseId 'a' has no matching ToolUse")` (the first result removed `a`).
Rust test `o18_validate_balance`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_repeated_tool_result
    (self : model.CreateMessageRequestParams)
    (tu : model.content.ToolUseContent) (tr₁ tr₂ : model.content.ToolResultContent)
    (meta₁ meta₂ meta₃ : Option model.meta.MetaObject)
    (h_tu : tu.id = "a") (h_tr₁ : tr₁.tool_use_id = "a") (h_tr₂ : tr₂.tool_use_id = "a")
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolUse tu), «meta» := meta₁ },
       { role := .User, content := .Single (.ToolResult tr₁), «meta» := meta₂ },
       { role := .User, content := .Single (.ToolResult tr₂), «meta» := meta₃ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolResult with toolUseId 'a' has no matching ToolUse" ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_repeated_tool_result self tu tr₁ tr₂ meta₁ meta₂
    meta₃ h_tu h_tr₁ h_tr₂ h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_repeated_tool_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_repeated_tool_result

/-- **O34 vector (OR3, role error before mixing error)**: one user message `[result, text, use]`:
`Err("ToolUse content is only allowed in assistant messages")`, the third item's role error,
although the message also mixes a tool result with text (lines 3314–3325 before 3327–3341). Rust
test `o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_role_error_before_mixed_content
    (self : model.CreateMessageRequestParams)
    (tr : model.content.ToolResultContent) (text : model.content.TextContent)
    (tu : model.content.ToolUseContent) (items : alloc.vec.Vec model.SamplingMessageContentBlock)
    (meta₁ : Option model.meta.MetaObject)
    (h_items : items.val = [.ToolResult tr, .Text text, .ToolUse tu])
    (h_messages : self.messages.val =
      [{ role := .User, content := .Multiple items, «meta» := meta₁ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolUse content is only allowed in assistant messages" ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_role_error_before_mixed_content self tr text tu
    items meta₁ h_items h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_role_error_before_mixed_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_role_error_before_mixed_content

/-- **O34 vector (mixing error)**: one user message `[result, text]`: `Err("SamplingMessage with
tool result content MUST NOT contain other content types")` (lines 3327–3341), whatever the ids.
Rust test `o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_mixed_tool_result_content
    (self : model.CreateMessageRequestParams)
    (tr : model.content.ToolResultContent) (text : model.content.TextContent)
    (items : alloc.vec.Vec model.SamplingMessageContentBlock)
    (meta₁ : Option model.meta.MetaObject)
    (h_items : items.val = [.ToolResult tr, .Text text])
    (h_messages : self.messages.val =
      [{ role := .User, content := .Multiple items, «meta» := meta₁ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result =
        .Err "SamplingMessage with tool result content MUST NOT contain other content types" ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_mixed_tool_result_content self tr text items meta₁
    h_items h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_mixed_tool_result_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_mixed_tool_result_content

/-- **O34 vector (ToolResult role)**: one assistant message holding a tool result:
`Err("ToolResult content is only allowed in user messages")` (line 3321), whatever the id. Rust
test `o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_tool_result_in_assistant_message
    (self : model.CreateMessageRequestParams)
    (tr : model.content.ToolResultContent) (meta₁ : Option model.meta.MetaObject)
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolResult tr), «meta» := meta₁ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolResult content is only allowed in user messages" ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_tool_result_in_assistant_message self tr meta₁
    h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_tool_result_in_assistant_message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_tool_result_in_assistant_message

/-- **O34 vector (OR3, role error before balance error)**: messages `[assistant use a, user use
b]`: `Err("ToolUse content is only allowed in assistant messages")` (the role pass, lines
3313–3342, before the balance pass, line 3345, which would report `a` pending), whatever the ids.
Rust test `o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_role_error_before_balance
    (self : model.CreateMessageRequestParams)
    (tu₁ tu₂ : model.content.ToolUseContent) (meta₁ meta₂ : Option model.meta.MetaObject)
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolUse tu₁), «meta» := meta₁ },
       { role := .User, content := .Single (.ToolUse tu₂), «meta» := meta₂ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolUse content is only allowed in assistant messages" ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_role_error_before_balance self tu₁ tu₂ meta₁ meta₂
    h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_role_error_before_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_role_error_before_balance

/-- **O34 vector (OR4, bug H52, the balance text)**: messages `[assistant use a, assistant use b"c,
assistant use a]` (the second id is the three characters `b`, `"`, `c`): `Err("ToolUse with id(s)
[\"a\", \"b\\\"c\", \"a\"] not balanced with ToolResult")`, i.e. the Rust text `ToolUse with id(s)
["a", "b\"c", "a"] not balanced with ToolResult`: the ids in push order, duplicates repeated, each
quoted, `"` escaped (lines 3374–3377; `ExtModel.stringsDebug` on ASCII ids, which does not reach the
opaque `nonAsciiDebugEscaped`). Rust tests `o18_validate_balance`, `o18_review_unpinned`. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_unbalanced_tool_uses
    (self : model.CreateMessageRequestParams)
    (tu₁ tu₂ tu₃ : model.content.ToolUseContent) (meta₁ meta₂ meta₃ : Option model.meta.MetaObject)
    (h_tu₁ : tu₁.id = "a") (h_tu₂ : tu₂.id = "b\"c") (h_tu₃ : tu₃.id = "a")
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolUse tu₁), «meta» := meta₁ },
       { role := .Assistant, content := .Single (.ToolUse tu₂), «meta» := meta₂ },
       { role := .Assistant, content := .Single (.ToolUse tu₃), «meta» := meta₃ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result =
        .Err "ToolUse with id(s) [\"a\", \"b\\\"c\", \"a\"] not balanced with ToolResult" ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_unbalanced_tool_uses self tu₁ tu₂ tu₃ meta₁ meta₂
    meta₃ h_tu₁ h_tu₂ h_tu₃ h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_unbalanced_tool_uses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_unbalanced_tool_uses

/-- **O34 vector (OR4, bug H52, the unmatched text)**: messages `[assistant use a, user result
it's]`: `Err("ToolResult with toolUseId 'it's' has no matching ToolUse")`, the id inserted verbatim,
its `'` not escaped (lines 3363–3366). Rust test `o18_validate_balance`. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_unmatched_id_verbatim
    (self : model.CreateMessageRequestParams)
    (tu : model.content.ToolUseContent) (tr : model.content.ToolResultContent)
    (meta₁ meta₂ : Option model.meta.MetaObject)
    (h_tu : tu.id = "a") (h_tr : tr.tool_use_id = "it's")
    (h_messages : self.messages.val =
      [{ role := .Assistant, content := .Single (.ToolUse tu), «meta» := meta₁ },
       { role := .User, content := .Single (.ToolResult tr), «meta» := meta₂ }]) :
    validate self ⦃ (result : core.result.Result Unit String) =>
      result = .Err "ToolResult with toolUseId 'it's' has no matching ToolUse" ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_unmatched_id_verbatim self tu tr meta₁ meta₂ h_tu
    h_tr h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_unmatched_id_verbatim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_unmatched_id_verbatim

/-- **O34 vector (OR5, no messages)**: with no messages, `validate` returns `Ok(())`. Rust test
`o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_empty_messages
    (self : model.CreateMessageRequestParams)
    (h_messages : self.messages.val = []) :
    validate self ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_empty_messages self h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_empty_messages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_empty_messages

/-- **O34 vector (OR5, OR11, empty content)**: one message of either role with content
`Multiple(vec![])` (e.g. `SamplingContent::default()`): `Ok(())`. Rust test
`o18_validate_roles_and_mixing`. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_empty_content
    (self : model.CreateMessageRequestParams) (role : model.Role)
    (items : alloc.vec.Vec model.SamplingMessageContentBlock)
    (meta₁ : Option model.meta.MetaObject) (h_items : items.val = [])
    (h_messages : self.messages.val =
      [{ role, content := .Multiple items, «meta» := meta₁ }]) :
    validate self ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_empty_content self role items meta₁ h_items
    h_messages

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_empty_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_empty_content

/-- **O34 ∘ O25 ∘ O16/O17 (text messages validate)**: parameters built by `new` from messages
each built by a successful `SamplingMessage::user_text` or `assistant_text` call (any
conversion instance and argument) validate: `Ok(())`. Covers only successful calls (the
hypotheses `… = ok …`). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_new_of_text_messages
    (messages : alloc.vec.Vec model.SamplingMessage)
    (max_tokens : Std.U32) (params : model.CreateMessageRequestParams)
    (h_messages : ∀ msg ∈ messages.val, ∃ (T0 : Type) (inst : core.convert.Into T0 String)
      (text : T0), model.SamplingMessage.user_text inst text = ok msg ∨
        model.SamplingMessage.assistant_text inst text = ok msg)
    (h_new : new messages max_tokens = ok params) :
    validate params ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_new_of_text_messages messages max_tokens params
    h_messages h_new

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_new_of_text_messages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_new_of_text_messages

/-- **O34 ∘ O25 ∘ O19, O18 (a tool round trip validates)**: `new` of `[assistant_tool_use(id,
name, input), user_tool_result(tool_use_id, content)]` where `id` and `tool_use_id` convert to
the same string `s`: `Ok(())`. Premises: the conversions of `id` and `tool_use_id` return `s`
(caller code; the name never reaches `validate`, and the success of `assistant_tool_use` covers
its conversion); the calls succeed (successful calls). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_new_tool_round_trip
    {T0 T1 T2 : Type}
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
    validate params ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_new_tool_round_trip coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst coreconvertIntoT2StringInst id «name» input tool_use_id content s
    h_id_into h_tool_use_id_into tool_use_msg tool_result_msg h_tool_use h_tool_result messages
    h_messages max_tokens params h_new

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_new_tool_round_trip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_new_tool_round_trip

/-- **O34 ∘ O25 ∘ O19 (a tool use without result)**: `new` of `[assistant_tool_use(id, name,
input)]` with `id` converting to `s`: `Err(unbalancedMessage [s])`, i.e. `ToolUse with id(s)
[<Debug of s>] not balanced with ToolResult`. Premises: the conversion of `id` returns `s` (caller
code; the name never reaches `validate`); the calls succeed; (M) the text fits in `isize::MAX`
bytes. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageRequestParams.validate_new_assistant_tool_use
    {T0 T1 : Type}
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
      result = .Err (unbalancedMessage [s]) ⦄ :=
  rmcp.model.CreateMessageRequestParams.validate_new_assistant_tool_use coreconvertIntoT0StringInst
    coreconvertIntoT1StringInst id «name» input s h_id_into tool_use_msg h_tool_use messages
    h_messages max_tokens params h_new h_fits

/--
info: 'Theorems.model.CreateMessageRequestParams.validate_new_assistant_tool_use' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageRequestParams.validate_new_assistant_tool_use

end rmcp.model.CreateMessageRequestParams

namespace rmcp.model.CreateMessageResult

/-- **O45 ∘ O42 ∘ O17**: a result built by `new` from a message built by a successful
`SamplingMessage::assistant_text` call validates: `Ok(())`. Covers only successful calls.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageResult.validate_new_assistant_text {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (text : T0)
    (message : model.SamplingMessage)
    (h_message : model.SamplingMessage.assistant_text coreconvertIntoT0StringInst text =
      ok message)
    (model_id : String) (result_value : model.CreateMessageResult)
    (h_new : new message model_id = ok result_value) :
    validate result_value ⦃ (result : core.result.Result Unit String) => result = .Ok () ⦄ :=
  rmcp.model.CreateMessageResult.validate_new_assistant_text coreconvertIntoT0StringInst text
    message h_message model_id result_value h_new

/--
info: 'Theorems.model.CreateMessageResult.validate_new_assistant_text' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageResult.validate_new_assistant_text

/-- **O45 ∘ O42 ∘ O16 (OR8)**: a result built by `new` from a message built by a successful
`SamplingMessage::user_text` call is accepted by `new` but rejected by `validate`:
`Err("CreateMessageResult role must be 'assistant'")`. Covers only successful calls. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.CreateMessageResult.validate_new_user_text {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String) (text : T0)
    (message : model.SamplingMessage)
    (h_message : model.SamplingMessage.user_text coreconvertIntoT0StringInst text = ok message)
    (model_id : String) (result_value : model.CreateMessageResult)
    (h_new : new message model_id = ok result_value) :
    validate result_value ⦃ (result : core.result.Result Unit String) =>
      result = .Err "CreateMessageResult role must be 'assistant'" ⦄ :=
  rmcp.model.CreateMessageResult.validate_new_user_text coreconvertIntoT0StringInst text message
    h_message model_id result_value h_new

/--
info: 'Theorems.model.CreateMessageResult.validate_new_user_text' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CreateMessageResult.validate_new_user_text

end rmcp.model.CreateMessageResult

/-! ## Corollary, vectors and compositions of the tool-call API (D01–D11) -/

namespace rmcp.model.CallToolResult

/-- **D07 with structured content (DR2)**: when `structured_content` is `Some(value)`,
`into_typed` returns `serde_json::from_value(value)` (`ExtModel.serdeJsonFromValue`, unopened),
whatever the content: the text blocks are never consulted, also for `value = Null` or a value of
the wrong shape (upstream line 4376; patched lines 4505–4507). No premise (the size premise (S)
of `into_typed_spec` only concerns the text case). A corollary of `into_typed_spec`. Placement:
top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.into_typed_of_structured_content_eq_some {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (self : model.CallToolResult) (value : serde_json.value.Value)
    (h_structured : self.structured_content = some value) :
    into_typed serde_coredeDeserializeOwnedInst self ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result = ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst value ⦄ :=
  rmcp.model.CallToolResult.into_typed_of_structured_content_eq_some
    serde_coredeDeserializeOwnedInst self value h_structured

/--
info: 'Theorems.model.CallToolResult.into_typed_of_structured_content_eq_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.into_typed_of_structured_content_eq_some

/-- **D04 vector (DR7)**: `structured` of the value of
`json!({"b": 1, "a": [1, {"c": null}], "\n": "v"})` (the model's `entries` in ascending key byte
order `"\n"`, `"a"`, `"b"`, as the `BTreeMap` holds them for every Rust value) has the single text
block `{"\n":"v","a":[1,{"c":null}],"b":1}`: no whitespace, keys in the order of `entries`, the
newline of the key escaped as `\n` (upstream lines 4322–4330; patched 4445–4455; the vector of the
Rust test `d19_structured`), the value kept as structured content, `is_error` `Some(false)`. `items`
is the vector `[1, {"c": null}]`. No premise. Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.structured_nested_object
    (items : alloc.vec.Vec serde_json.value.Value)
    (h_items : items.val =
      [.Number (.posInt 1#u64), .Object ⟨[("c", .Null)]⟩]) :
    structured (.Object ⟨[("\n", .String "v"), ("a", .Array items),
        ("b", .Number (.posInt 1#u64))]⟩) ⦃ (result : model.CallToolResult) =>
      result.result_type = some model.ResultType.COMPLETE ∧
      result.content.val =
        [.Text
          { text := "{\"\\n\":\"v\",\"a\":[1,{\"c\":null}],\"b\":1}", «meta» := none,
            annotations := none }] ∧
      result.structured_content =
        some (.Object ⟨[("\n", .String "v"), ("a", .Array items),
          ("b", .Number (.posInt 1#u64))]⟩) ∧
      result.is_error = some false ∧
      result.«meta» = none ⦄ :=
  rmcp.model.CallToolResult.structured_nested_object items h_items

/--
info: 'Theorems.model.CallToolResult.structured_nested_object' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.structured_nested_object

/-- **D05 vector (DR7)**: `structured_error` of the string value
`"\n\t\r\u{8}\u{c}\u{0}\u{1f}\u{b}"` has the single text block
`"\n\t\r\b\f\u0000\u001f\u000b"` (the short escapes of `serde_json`'s `ESCAPE` table, and
`\u00` with two lower-case hexadecimal digits for the other controls; upstream lines 4349–4357;
patched 4474–4484; the vector of the Rust tests `d19_structured` and
`d19_external_models_json_text`), the value kept as structured content, `is_error` `Some(true)`.
No premise. Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.structured_error_control_chars :
    structured_error (.String "\n\t\r\x08\x0c\x00\x1f\x0b") ⦃ (result : model.CallToolResult) =>
      result.result_type = some model.ResultType.COMPLETE ∧
      result.content.val =
        [.Text
          { text := "\"\\n\\t\\r\\b\\f\\u0000\\u001f\\u000b\"", «meta» := none,
            annotations := none }] ∧
      result.structured_content = some (.String "\n\t\r\x08\x0c\x00\x1f\x0b") ∧
      result.is_error = some true ∧
      result.«meta» = none ⦄ :=
  rmcp.model.CallToolResult.structured_error_control_chars

/--
info: 'Theorems.model.CallToolResult.structured_error_control_chars' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.structured_error_control_chars

/-- **D04 then D07 (DR2)**: `CallToolResult::structured(value).into_typed()` is
`serde_json::from_value(value)` (`ExtModel.serdeJsonFromValue`, unopened): the structured content
is decoded, the text block that `structured` adds is never read (upstream lines 4322–4330,
4375–4376; patched 4445–4455, 4505–4507). Premise (J), `JsonTextFits value` (for `structured`).
Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.into_typed_structured {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (value : serde_json.value.Value) (h_fits : JsonTextFits value) :
    (do
      let r ← structured value
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result = ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst value ⦄ :=
  rmcp.model.CallToolResult.into_typed_structured serde_coredeDeserializeOwnedInst value h_fits

/--
info: 'Theorems.model.CallToolResult.into_typed_structured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.into_typed_structured

/-- **D05 then D07 (DR3, bug H55)**: `CallToolResult::structured_error(value).into_typed()` is
`serde_json::from_value(value)`, the same outcome as for `structured(value)`: the error flag
`is_error: Some(true)` is not read (upstream lines 4349–4357, 4375–4376; patched 4474–4484,
4505–4507). Premise (J), `JsonTextFits value`. Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.into_typed_structured_error {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (value : serde_json.value.Value) (h_fits : JsonTextFits value) :
    (do
      let r ← structured_error value
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result = ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst value ⦄ :=
  rmcp.model.CallToolResult.into_typed_structured_error serde_coredeDeserializeOwnedInst value
    h_fits

/--
info: 'Theorems.model.CallToolResult.into_typed_structured_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.into_typed_structured_error

/-- **D02 then D07 (DR1, bug H54; DR4, bug H56)**: `CallToolResult::success(content).into_typed()`
is `serde_json::from_str` of the first block's text (`ExtModel.serdeJsonFromStr` on its UTF-8 bytes)
if the first block is `Text(t)`, and `serde_json::from_value(Value::Null)` if `content` is empty or
its first block is not text; later blocks are never read (upstream lines 4241–4249, 4375–4390;
patched 4508–4513). Premise (S) for `content`: a text first block has at most `usize::MAX` bytes
(Lean only). Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.into_typed_success {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (content : alloc.vec.Vec model.content.ContentBlock)
    (h_text : ∀ t, content.val.head? = some (.Text t) → UsizeFits t.text) :
    (do
      let r ← success content
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result =
        match content.val.head? with
        | some (.Text t) =>
          ExtModel.serdeJsonFromStr serde_coredeDeserializeOwnedInst.DeserializeInst
            (utf8Bytes t.text)
        | _ => ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst .Null ⦄ :=
  rmcp.model.CallToolResult.into_typed_success serde_coredeDeserializeOwnedInst content h_text

/--
info: 'Theorems.model.CallToolResult.into_typed_success' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.into_typed_success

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

/-- **D01 then D07 (DR4, bug H56)**: `CallToolResult::default().into_typed()` is
`serde_json::from_value(Value::Null)`: no structured content and no block (upstream lines
4228–4236, 4390; patched 4513), so a `T` that accepts `null` decodes successfully. No premise.
Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.into_typed_default {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T) :
    (do
      let r ← Insts.CoreDefaultDefault.default
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result = ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst .Null ⦄ :=
  rmcp.model.CallToolResult.into_typed_default serde_coredeDeserializeOwnedInst

/--
info: 'Theorems.model.CallToolResult.into_typed_default' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.into_typed_default

/-- **D02 then D07, vector (DR1, bug H54)**: for the content `[Image(i), Text(t)]`,
`CallToolResult::success(content).into_typed()` is `serde_json::from_value(Value::Null)`: the
first block is not text, and the text block after it is never read (upstream line 4375; patched
lines 4508–4513; the case of the Rust test `d19_into_typed`). No premise (the text is not
borrowed). Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.into_typed_success_image_first {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (content : alloc.vec.Vec model.content.ContentBlock) (i : model.content.ImageContent)
    (t : model.content.TextContent) (h_content : content.val = [.Image i, .Text t]) :
    (do
      let r ← success content
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result = ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst .Null ⦄ :=
  rmcp.model.CallToolResult.into_typed_success_image_first serde_coredeDeserializeOwnedInst content
    i t h_content

/--
info: 'Theorems.model.CallToolResult.into_typed_success_image_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.into_typed_success_image_first

/-- **D02 then D07, vector (DR1, bug H54)**: for the content `[Text(t₁), Text(t₂)]`,
`CallToolResult::success(content).into_typed()` is `serde_json::from_str` of `t₁.text` only
(`ExtModel.serdeJsonFromStr` on its UTF-8 bytes); `t₂` is never read, whatever its size (upstream
line 4375; patched lines 4508–4512; the case of the Rust test `d19_into_typed`). Premise (S) for
`t₁`: at most `usize::MAX` bytes (Lean only). Placement: top-level, `Specs` (patch-19). -/
theorem _root_.Theorems.model.CallToolResult.into_typed_success_two_texts {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (content : alloc.vec.Vec model.content.ContentBlock) (t₁ t₂ : model.content.TextContent)
    (h_content : content.val = [.Text t₁, .Text t₂]) (h_fits : UsizeFits t₁.text) :
    (do
      let r ← success content
      into_typed serde_coredeDeserializeOwnedInst r) ⦃
      (result : core.result.Result T serde_json.error.Error) =>
      result =
        ExtModel.serdeJsonFromStr serde_coredeDeserializeOwnedInst.DeserializeInst
          (utf8Bytes t₁.text) ⦄ :=
  rmcp.model.CallToolResult.into_typed_success_two_texts serde_coredeDeserializeOwnedInst content t₁
    t₂ h_content h_fits

/--
info: 'Theorems.model.CallToolResult.into_typed_success_two_texts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.CallToolResult.into_typed_success_two_texts

end rmcp.model.CallToolResult

/-! ## Corollaries and compositions of the request/notification parameter builders (RP01–RP43) -/

namespace rmcp.model.SubscriptionsListenResultMeta

/-- **RP24 under "every key fits"**: when every key of `self` has at most `usize::MAX` UTF-8 bytes
(`KeysFit`, met by every Rust map) and (V) holds, `subscription_id` returns `None` if the key
`"io.modelcontextprotocol/subscriptionId"` is absent, and otherwise the `RequestId` decoding of
the stored value (upstream lines 2493–2497; patched through hunk S2; RPR8, bug H59). A corollary of
`subscription_id_spec`: `KeysFit` implies (K) (the `takeWhile` entries are entries of the map).
Placement: top-level, `Specs` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.subscription_id_of_keys_fit
    (self : model.SubscriptionsListenResultMeta)
    (h_keys : KeysFit self)
    (h_value : StringAtFits self "io.modelcontextprotocol/subscriptionId") :
    subscription_id self ⦃ (result : Option model.NumberOrString) =>
      match mapLookup self "io.modelcontextprotocol/subscriptionId" with
      | none => result = none
      | some v => NumberOrStringDecodes v result ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.subscription_id_spec_of_keys_fit self h_keys h_value

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.subscription_id_of_keys_fit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.subscription_id_of_keys_fit

/-- **RP26 under "every key fits"**: when every key of `self` has at most `usize::MAX` UTF-8 bytes
(`KeysFit`), `server_info` returns `None` if the key `"io.modelcontextprotocol/serverInfo"` is
absent, and otherwise the opaque outcome `ExtModel.decodeImplementationOwned v` of the stored
value, unopened (upstream lines 2508–2510, 1497–1500; RPR9). A corollary of `server_info_spec`.
Placement: top-level, `Specs` (patch-17). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.server_info_of_keys_fit
    (self : model.SubscriptionsListenResultMeta)
    (h_keys : KeysFit self) :
    server_info self ⦃ (result : Option model.Implementation) =>
      result =
        (mapLookup self "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.server_info_spec_of_keys_fit self h_keys

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.server_info_of_keys_fit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.server_info_of_keys_fit

end rmcp.model.SubscriptionsListenResultMeta

namespace rmcp.model.SubscriptionsListenResult

/-- **RP24 ∘ RP29**: the subscription id of `complete(id)` reads back as `Some(id)` (upstream lines
2591–2593, 2483–2490, 2493–2497; the meta of RP29 holds only the subscription-id key, so no key
premise is needed). Premise (U) on the id. Placement: top-level, `Specs` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResult.subscription_id_meta_complete
    (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let r ← complete subscription_id
      model.SubscriptionsListenResultMeta.subscription_id r.«meta») ⦃
      (result : Option model.NumberOrString) =>
      result = some subscription_id ⦄ :=
  rmcp.model.SubscriptionsListenResult.subscription_id_meta_complete subscription_id h_id

/--
info: 'Theorems.model.SubscriptionsListenResult.subscription_id_meta_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResult.subscription_id_meta_complete

end rmcp.model.SubscriptionsListenResult

namespace rmcp.model.SubscriptionsListenResultMeta

/-- **RP24 ∘ RP25**: `set_subscription_id(id)`, then `subscription_id()`, gives `Some(id)`,
whatever `self` held under the key before (upstream lines 2500–2505, 2493–2497). Premises (KF) on
`self` (the written map's keys are those of `self` and the literal key) and (U) on the id. (KF) is
sufficient, not exact: (K) for the key read, on `self`, would suffice (`Map::insert`,
`ExtModel.mapInsert`, compares keys without borrowing them, and the written map's keys before the
key read are those of `self` there plus at most the inserted literal key, which fits). Placement:
top-level, `Specs` (patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.subscription_id_set_subscription_id
    (self : model.SubscriptionsListenResultMeta)
    (subscription_id : model.NumberOrString) (h_keys : KeysFit self)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← set_subscription_id self subscription_id
      model.SubscriptionsListenResultMeta.subscription_id m) ⦃
      (result : Option model.NumberOrString) =>
      result = some subscription_id ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.subscription_id_set_subscription_id self subscription_id
    h_keys h_id

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.subscription_id_set_subscription_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.subscription_id_set_subscription_id

/-- **RP26 ∘ RP27**: `set_server_info(info)`, then `server_info()`, gives the opaque outcome
`ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation info)`, unopened (upstream lines
2513–2515, 2508–2510; the serde round trip of RPR9, as IR8). Premise (KF) on `self`. (KF) is
sufficient, not exact: (K) for the key read, on `self`, would suffice (`Map::insert`,
`ExtModel.mapInsert`, compares keys without borrowing them, and the written map's keys before the
key read are those of `self` there plus at most the inserted literal key, which fits). Placement:
top-level, `Specs` (patch-17). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.server_info_set_server_info
    (self : model.SubscriptionsListenResultMeta)
    (server_info : model.Implementation) (h_keys : KeysFit self) :
    (do
      let m ← set_server_info self server_info
      model.SubscriptionsListenResultMeta.server_info m) ⦃
      (result : Option model.Implementation) =>
      result =
        ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.server_info_set_server_info self server_info h_keys

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.server_info_set_server_info' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.server_info_set_server_info

/-- **RP26 ∘ RP27 for a value that round-trips**: under (RT),
`ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) = some server_info`
for this specific `server_info` (not assumed for every value; opaque constants, so backed only by
the Rust tests `i17_external_models`, `i17_discover_result_server_info`, `rp20_server_info`),
`set_server_info(info)` then `server_info()` gives `Some(info)` (RPR9). Premise (KF) on `self`. (KF)
is sufficient, not exact: (K) for the key read, on `self`, would suffice (`Map::insert`,
`ExtModel.mapInsert`, compares keys without borrowing them, and the written map's keys before the
key read are those of `self` there plus at most the inserted literal key, which fits). Placement:
top-level, `Specs` (patch-17). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.server_info_set_server_info_of_decode_encode
    (self : model.SubscriptionsListenResultMeta)
    (server_info : model.Implementation) (h_keys : KeysFit self)
    (h_roundtrip :
      ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) =
        some server_info) :
    (do
      let m ← set_server_info self server_info
      model.SubscriptionsListenResultMeta.server_info m) ⦃
      (result : Option model.Implementation) =>
      result = some server_info ⦄ :=
  rmcp.model.SubscriptionsListenResultMeta.server_info_set_server_info_of_decode_encode self
    server_info h_keys h_roundtrip

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.server_info_set_server_info_of_decode_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.server_info_set_server_info_of_decode_encode

/-- **RP24 ∘ RP27, frame**: storing the server information does not change what
`subscription_id()` computes: `set_server_info(info)` then `subscription_id()` equals
`subscription_id()` on `self`, as computations (both the result and a Lean-only failure; the
inserted key `"io.modelcontextprotocol/serverInfo"` differs from the subscription-id key and fits)
(upstream lines 2513–2515, 2493–2497; Rust test `rp20_server_info` keeps the id). No premise.
Placement: top-level, `Specs` (patch-17 through `set_server_info`, patch-20 through
`subscription_id`). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.subscription_id_set_server_info
    (self : model.SubscriptionsListenResultMeta)
    (server_info : model.Implementation) :
    (do
      let m ← set_server_info self server_info
      model.SubscriptionsListenResultMeta.subscription_id m) =
      model.SubscriptionsListenResultMeta.subscription_id self :=
  rmcp.model.SubscriptionsListenResultMeta.subscription_id_set_server_info self server_info

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.subscription_id_set_server_info' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.subscription_id_set_server_info

/-- **RP26 ∘ RP25, frame**: setting the subscription id does not change what `server_info()`
computes: `set_subscription_id(id)` then `server_info()` equals `server_info()` on `self`, as
computations (upstream lines 2500–2505, 2508–2510). Premise (U) on the id (otherwise
`set_subscription_id` fails, `set_subscription_id_fail`). Placement: top-level, `Specs`
(patch-20). -/
theorem _root_.Theorems.model.SubscriptionsListenResultMeta.server_info_set_subscription_id
    (self : model.SubscriptionsListenResultMeta)
    (subscription_id : model.NumberOrString)
    (h_id : ∀ s, subscription_id = .String s → ExtModel.IsUtf8 s.data.val) :
    (do
      let m ← set_subscription_id self subscription_id
      model.SubscriptionsListenResultMeta.server_info m) =
      model.SubscriptionsListenResultMeta.server_info self :=
  rmcp.model.SubscriptionsListenResultMeta.server_info_set_subscription_id self subscription_id h_id

/--
info: 'Theorems.model.SubscriptionsListenResultMeta.server_info_set_subscription_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.SubscriptionsListenResultMeta.server_info_set_subscription_id

end rmcp.model.SubscriptionsListenResultMeta

/-! ## Corollaries and compositions of the second half of `model.rs` (MH01–MH39) -/

namespace rmcp.model.ClientRequest

/-- **MH32 on a custom request**: `method()` of `CustomRequest(c)` is `c.method` verbatim, whatever
it is: `""`, a string with surrounding whitespace, or the name of a standard request such as
`"tools/call"` (line 4954; MHR1, bug H63: as `ClientRequest` deserializes untagged, a standard-named
request whose params fail to parse lands here, so `method()` cannot tell it from the typed request).
Premise (M). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ClientRequest.method_customRequest
    (c : model.CustomRequest) (h_size : UsizeFits c.method) :
    method (.CustomRequest c) ⦃ (result : Str) => result.val = utf8Bytes c.method ⦄ :=
  rmcp.model.ClientRequest.method_customRequest c h_size

/--
info: 'Theorems.model.ClientRequest.method_customRequest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ClientRequest.method_customRequest

end rmcp.model.ClientRequest

namespace rmcp.model.ServerResult

/-- **MH36, the discriminator**: on the ten variants with an optional discriminator, the one after
the call is `stripComplete` of the one before (`None` for exactly `"complete"`, else unchanged); the
other variants have none before and after (upstream lines 5069–5082). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.strip_result_type_for_legacy_peer_resultTypeField
    (self : model.ServerResult) :
    strip_result_type_for_legacy_peer self ⦃ (result : model.ServerResult) =>
      resultTypeField result = (resultTypeField self).map stripComplete ⦄ :=
  rmcp.model.ServerResult.strip_result_type_for_legacy_peer_resultTypeField self

/--
info: 'Theorems.model.ServerResult.strip_result_type_for_legacy_peer_resultTypeField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.strip_result_type_for_legacy_peer_resultTypeField

/-- **MH36 on the other ten variants**: `DiscoverResult`, `InitializeResult`,
`SubscriptionsListenResult`, `ElicitResult`, `CreateTaskResult`, `GetTaskResult`,
`InputRequiredResult`, `TaskAckResult`, `EmptyResult` and `CustomResult` are returned unchanged
(the `_ => return` arm, line 5080), whatever discriminator they carry: a `TaskAckResult` or
`GetTaskResult` keeps `"complete"`, a `CustomResult` keeps its JSON (MHR2). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.strip_result_type_for_legacy_peer_eq_self_of_resultTypeField_eq_none
    (self : model.ServerResult) (h : resultTypeField self = none) :
    strip_result_type_for_legacy_peer self ⦃ (result : model.ServerResult) => result = self ⦄ :=
  rmcp.model.ServerResult.strip_result_type_for_legacy_peer_eq_self_of_resultTypeField_eq_none self
    h

/--
info: 'Theorems.model.ServerResult.strip_result_type_for_legacy_peer_eq_self_of_resultTypeField_eq_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.strip_result_type_for_legacy_peer_eq_self_of_resultTypeField_eq_none

/-- **MH37, the hints**: on the seven cacheable variants, `(result_type, ttl_ms, cache_scope)` after
the call is `fillCacheHints` of the triple before; the other variants have none before and after
(upstream lines 5113–5139). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.fill_missing_cache_hints_cacheHints
    (self : model.ServerResult) :
    fill_missing_cache_hints self ⦃ (result : model.ServerResult) =>
      cacheHints result = (cacheHints self).map fillCacheHints ⦄ :=
  rmcp.model.ServerResult.fill_missing_cache_hints_cacheHints self

/--
info: 'Theorems.model.ServerResult.fill_missing_cache_hints_cacheHints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.fill_missing_cache_hints_cacheHints

/-- **MH37 on the other thirteen variants**: they are returned unchanged (the `_ => return` arm,
line 5131), `DiscoverResult` (whose hints are not optional), `CompleteResult`, `GetPromptResult`
and `CallToolResult` included. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.fill_missing_cache_hints_eq_self_of_cacheHints_eq_none
    (self : model.ServerResult)
    (h : cacheHints self = none) :
    fill_missing_cache_hints self ⦃ (result : model.ServerResult) => result = self ⦄ :=
  rmcp.model.ServerResult.fill_missing_cache_hints_eq_self_of_cacheHints_eq_none self h

/--
info: 'Theorems.model.ServerResult.fill_missing_cache_hints_eq_self_of_cacheHints_eq_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.fill_missing_cache_hints_eq_self_of_cacheHints_eq_none

/-- **MH37 keeps handler-set hints**: if both hints are set, the result is unchanged, whatever their
values (`ttl_ms` `0` or `u64::MAX`, `cache_scope` `Public` included) and whatever the
discriminator (the doc, line 5096: "Hints the handler set are kept"; `get_or_insert` on `Some`,
lines 5138–5139; MHR3). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.fill_missing_cache_hints_eq_self_of_hints_set
    (self : model.ServerResult)
    (result_type : Option model.ResultType) (ttl_ms : Std.U64) (cache_scope : model.CacheScope)
    (h : cacheHints self = some (result_type, some ttl_ms, some cache_scope)) :
    fill_missing_cache_hints self ⦃ (result : model.ServerResult) => result = self ⦄ :=
  rmcp.model.ServerResult.fill_missing_cache_hints_eq_self_of_hints_set self result_type ttl_ms
    cache_scope h

/--
info: 'Theorems.model.ServerResult.fill_missing_cache_hints_eq_self_of_hints_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.fill_missing_cache_hints_eq_self_of_hints_set

end rmcp.model.ServerResult

namespace rmcp.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification

/-- **MH38 on a custom notification**: `Err` of the same notification, whatever its method,
`"notifications/cancelled"` included (only the typed variant converts, line 5148; MHR5). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification.try_into_customNotification
    (c : model.CustomNotification) :
    try_into (.CustomNotification c) ⦃ (result : core.result.Result (model.Notification
      model.CancelledNotificationMethod model.CancelledNotificationParam)
      model.ServerNotification) =>
      result = .Err (.CustomNotification c) ⦄ :=
  rmcp.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification.try_into_customNotification
    c

/--
info: 'Theorems.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification.try_into_customNotification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification.try_into_customNotification

end rmcp.model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification

namespace rmcp.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification

/-- **MH39 on a custom notification**: `Err` of the same notification, whatever its method,
`"notifications/cancelled"` included (line 5159; MHR5). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification.try_into_customNotification
    (c : model.CustomNotification) :
    try_into (.CustomNotification c) ⦃ (result : core.result.Result (model.Notification
      model.CancelledNotificationMethod model.CancelledNotificationParam)
      model.ClientNotification) =>
      result = .Err (.CustomNotification c) ⦄ :=
  rmcp.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification.try_into_customNotification
    c

/--
info: 'Theorems.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification.try_into_customNotification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification.try_into_customNotification

end rmcp.model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification

namespace rmcp.model.Root

/-- **MH02 ∘ MH02**: `with_name(a).with_name(b)` has `name: Some(b.into())`, every other field of
`self` unchanged (upstream lines 3844–3847: the second assignment replaces the first; MHR10).
Premise: both conversions return the strings named (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Root.with_name_with_name
    {T0 T1 : Type} (inst₁ : core.convert.Into T0 String)
    (inst₂ : core.convert.Into T1 String) (self : model.Root) (name₁ : T0) (name₂ : T1)
    (s₁ s₂ : String) (h₁ : inst₁.into name₁ = ok s₁) (h₂ : inst₂.into name₂ = ok s₂) :
    (do
      let r ← with_name inst₁ self name₁
      with_name inst₂ r name₂) ⦃ (result : model.Root) =>
      result = { self with «name» := some s₂ } ⦄ :=
  rmcp.model.Root.with_name_with_name inst₁ inst₂ self name₁ name₂ s₁ s₂ h₁ h₂

/--
info: 'Theorems.model.Root.with_name_with_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Root.with_name_with_name

/-- **MH03 ∘ MH03**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `uri` and `name` unchanged
(upstream lines 3850–3853: the second assignment replaces the first, no merge; MHR10; decision
MHD11). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.Root.with_meta_with_meta
    (self : model.Root) (meta₁ meta₂ : model.meta.MetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.Root) =>
      result = { self with «meta» := some meta₂ } ⦄ :=
  rmcp.model.Root.with_meta_with_meta self meta₁ meta₂

/--
info: 'Theorems.model.Root.with_meta_with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.Root.with_meta_with_meta

end rmcp.model.Root

namespace rmcp.model.ListRootsResult

/-- **MH05 ∘ MH05**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `roots` unchanged (upstream
lines 3884–3887; MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListRootsResult.with_meta_with_meta
    (self : model.ListRootsResult) (meta₁ meta₂ : model.meta.MetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.ListRootsResult) =>
      result = { self with «meta» := some meta₂ } ⦄ :=
  rmcp.model.ListRootsResult.with_meta_with_meta self meta₁ meta₂

/--
info: 'Theorems.model.ListRootsResult.with_meta_with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListRootsResult.with_meta_with_meta

end rmcp.model.ListRootsResult

namespace rmcp.model.ElicitResult

/-- **MH08 ∘ MH08**: `with_content(a).with_content(b)` has `content: Some(b)`, `action` and `meta`
unchanged (upstream lines 4103–4106; MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ElicitResult.with_content_with_content (self : model.ElicitResult)
    (content₁ content₂ : serde_json.value.Value) :
    (do
      let r ← with_content self content₁
      with_content r content₂) ⦃ (result : model.ElicitResult) =>
      result = { self with content := some content₂ } ⦄ :=
  rmcp.model.ElicitResult.with_content_with_content self content₁ content₂

/--
info: 'Theorems.model.ElicitResult.with_content_with_content' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ElicitResult.with_content_with_content

/-- **MH09 ∘ MH09**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `action` and `content`
unchanged (upstream lines 4109–4112; MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ElicitResult.with_meta_with_meta
    (self : model.ElicitResult) (meta₁ meta₂ : model.meta.MetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.ElicitResult) =>
      result = { self with «meta» := some meta₂ } ⦄ :=
  rmcp.model.ElicitResult.with_meta_with_meta self meta₁ meta₂

/--
info: 'Theorems.model.ElicitResult.with_meta_with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ElicitResult.with_meta_with_meta

end rmcp.model.ElicitResult

namespace rmcp.model.ListToolsResult

/-- **MH12 ∘ MH12**: `with_ttl_ms(a).with_ttl_ms(b)` has `ttl_ms: Some(b)`, every other field
unchanged (`paginated_result!` body, upstream lines 1959–1962; expansion at lines 4398–4402;
MHR10; decision MHD11). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListToolsResult.with_ttl_ms_with_ttl_ms
    (self : model.ListToolsResult) (ttl_ms₁ ttl_ms₂ : Std.U64) :
    (do
      let r ← with_ttl_ms self ttl_ms₁
      with_ttl_ms r ttl_ms₂) ⦃ (result : model.ListToolsResult) =>
      result = { self with ttl_ms := some ttl_ms₂ } ⦄ :=
  rmcp.model.ListToolsResult.with_ttl_ms_with_ttl_ms self ttl_ms₁ ttl_ms₂

/--
info: 'Theorems.model.ListToolsResult.with_ttl_ms_with_ttl_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListToolsResult.with_ttl_ms_with_ttl_ms

/-- **MH13 ∘ MH13**: `with_cache_scope(a).with_cache_scope(b)` has `cache_scope: Some(b)`, every
other field unchanged (`paginated_result!` body, upstream lines 1965–1968; expansion at lines
4398–4402; MHR10; decision MHD11). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListToolsResult.with_cache_scope_with_cache_scope
    (self : model.ListToolsResult)
    (cache_scope₁ cache_scope₂ : model.CacheScope) :
    (do
      let r ← with_cache_scope self cache_scope₁
      with_cache_scope r cache_scope₂) ⦃ (result : model.ListToolsResult) =>
      result = { self with cache_scope := some cache_scope₂ } ⦄ :=
  rmcp.model.ListToolsResult.with_cache_scope_with_cache_scope self cache_scope₁ cache_scope₂

/--
info: 'Theorems.model.ListToolsResult.with_cache_scope_with_cache_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListToolsResult.with_cache_scope_with_cache_scope

end rmcp.model.ListToolsResult

namespace rmcp.model.GetPromptResult

/-- **MH16 ∘ MH16**: `with_description(a).with_description(b)` has `description: Some(b.into())`,
every other field unchanged (upstream lines 4577–4580; MHR10). Premise: both conversions return the
strings named (caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetPromptResult.with_description_with_description
    {D₁ D₂ : Type} (inst₁ : core.convert.Into D₁ String)
    (inst₂ : core.convert.Into D₂ String) (self : model.GetPromptResult) (description₁ : D₁)
    (description₂ : D₂) (s₁ s₂ : String) (h₁ : inst₁.into description₁ = ok s₁)
    (h₂ : inst₂.into description₂ = ok s₂) :
    (do
      let r ← with_description inst₁ self description₁
      with_description inst₂ r description₂) ⦃ (result : model.GetPromptResult) =>
      result = { self with description := some s₂ } ⦄ :=
  rmcp.model.GetPromptResult.with_description_with_description inst₁ inst₂ self description₁
    description₂ s₁ s₂ h₁ h₂

/--
info: 'Theorems.model.GetPromptResult.with_description_with_description' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetPromptResult.with_description_with_description

end rmcp.model.GetPromptResult

namespace rmcp.model.TaskStatusNotificationParams

/-- **MH21 ∘ MH21**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `task` unchanged (upstream
lines 4716–4719; MHR10; decision MHD11). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.TaskStatusNotificationParams.with_meta_with_meta
    (self : model.TaskStatusNotificationParams)
    (meta₁ meta₂ : model.meta.NotificationMetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.TaskStatusNotificationParams) =>
      result = { self with «meta» := some meta₂ } ⦄ :=
  rmcp.model.TaskStatusNotificationParams.with_meta_with_meta self meta₁ meta₂

/--
info: 'Theorems.model.TaskStatusNotificationParams.with_meta_with_meta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.TaskStatusNotificationParams.with_meta_with_meta

end rmcp.model.TaskStatusNotificationParams

namespace rmcp.model.ListSkillsResult

/-- **MH25 ∘ MH25**: `with_ttl_ms(a).with_ttl_ms(b)` has `ttl_ms: Some(b)`, every other field
unchanged (`paginated_result!` body, upstream lines 1959–1962; expansion at lines 4753–4755;
MHR10; decision MHD11). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListSkillsResult.with_ttl_ms_with_ttl_ms
    (self : model.ListSkillsResult) (ttl_ms₁ ttl_ms₂ : Std.U64) :
    (do
      let r ← with_ttl_ms self ttl_ms₁
      with_ttl_ms r ttl_ms₂) ⦃ (result : model.ListSkillsResult) =>
      result = { self with ttl_ms := some ttl_ms₂ } ⦄ :=
  rmcp.model.ListSkillsResult.with_ttl_ms_with_ttl_ms self ttl_ms₁ ttl_ms₂

/--
info: 'Theorems.model.ListSkillsResult.with_ttl_ms_with_ttl_ms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListSkillsResult.with_ttl_ms_with_ttl_ms

/-- **MH26 ∘ MH26**: `with_cache_scope(a).with_cache_scope(b)` has `cache_scope: Some(b)`, every
other field unchanged (`paginated_result!` body, upstream lines 1965–1968; expansion at lines
4753–4755; MHR10; decision MHD11). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ListSkillsResult.with_cache_scope_with_cache_scope
    (self : model.ListSkillsResult)
    (cache_scope₁ cache_scope₂ : model.CacheScope) :
    (do
      let r ← with_cache_scope self cache_scope₁
      with_cache_scope r cache_scope₂) ⦃ (result : model.ListSkillsResult) =>
      result = { self with cache_scope := some cache_scope₂ } ⦄ :=
  rmcp.model.ListSkillsResult.with_cache_scope_with_cache_scope self cache_scope₁ cache_scope₂

/--
info: 'Theorems.model.ListSkillsResult.with_cache_scope_with_cache_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ListSkillsResult.with_cache_scope_with_cache_scope

end rmcp.model.ListSkillsResult

namespace rmcp.model.GetSkillRequestParams

/-- **MH28 ∘ MH28**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `uri` unchanged (upstream
lines 4778–4781; MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.GetSkillRequestParams.with_meta_with_meta
    (self : model.GetSkillRequestParams)
    (meta₁ meta₂ : model.meta.RequestMetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.GetSkillRequestParams) =>
      result = { self with «meta» := some meta₂ } ⦄ :=
  rmcp.model.GetSkillRequestParams.with_meta_with_meta self meta₁ meta₂

/--
info: 'Theorems.model.GetSkillRequestParams.with_meta_with_meta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.GetSkillRequestParams.with_meta_with_meta

end rmcp.model.GetSkillRequestParams

namespace rmcp.model.ReadResourceDirectoryRequestParams

/-- **MH30 ∘ MH30**: `with_cursor(a).with_cursor(b)` has `cursor: Some(b.into())`, `meta` and `uri`
unchanged (upstream lines 4820–4823; MHR10). Premise: both conversions return the strings named
(caller code). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceDirectoryRequestParams.with_cursor_with_cursor
    {T0 T1 : Type} (inst₁ : core.convert.Into T0 String)
    (inst₂ : core.convert.Into T1 String) (self : model.ReadResourceDirectoryRequestParams)
    (cursor₁ : T0) (cursor₂ : T1) (s₁ s₂ : String) (h₁ : inst₁.into cursor₁ = ok s₁)
    (h₂ : inst₂.into cursor₂ = ok s₂) :
    (do
      let r ← with_cursor inst₁ self cursor₁
      with_cursor inst₂ r cursor₂) ⦃ (result : model.ReadResourceDirectoryRequestParams) =>
      result = { self with cursor := some s₂ } ⦄ :=
  rmcp.model.ReadResourceDirectoryRequestParams.with_cursor_with_cursor inst₁ inst₂ self cursor₁
    cursor₂ s₁ s₂ h₁ h₂

/--
info: 'Theorems.model.ReadResourceDirectoryRequestParams.with_cursor_with_cursor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceDirectoryRequestParams.with_cursor_with_cursor

/-- **MH31 ∘ MH31**: `with_meta(a).with_meta(b)` has `meta: Some(b)`, `cursor` and `uri` unchanged
(upstream lines 4825–4828; MHR10). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ReadResourceDirectoryRequestParams.with_meta_with_meta
    (self : model.ReadResourceDirectoryRequestParams)
    (meta₁ meta₂ : model.meta.RequestMetaObject) :
    (do
      let r ← with_meta self meta₁
      with_meta r meta₂) ⦃ (result : model.ReadResourceDirectoryRequestParams) =>
      result = { self with «meta» := some meta₂ } ⦄ :=
  rmcp.model.ReadResourceDirectoryRequestParams.with_meta_with_meta self meta₁ meta₂

/--
info: 'Theorems.model.ReadResourceDirectoryRequestParams.with_meta_with_meta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ReadResourceDirectoryRequestParams.with_meta_with_meta

end rmcp.model.ReadResourceDirectoryRequestParams

namespace rmcp.model.ServerResult

/-- **MH36 ∘ MH36**: stripping twice is stripping once (upstream lines 5068–5083: a stripped
discriminator is `None` and stays so; a kept one is not `"complete"`; MHR14). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.strip_result_type_for_legacy_peer_idem
    (self : model.ServerResult) :
    (do
      let r ← strip_result_type_for_legacy_peer self
      strip_result_type_for_legacy_peer r) ⦃ (result : model.ServerResult) =>
      result = legacyStripped self ⦄ :=
  rmcp.model.ServerResult.strip_result_type_for_legacy_peer_idem self

/--
info: 'Theorems.model.ServerResult.strip_result_type_for_legacy_peer_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.strip_result_type_for_legacy_peer_idem

/-- **MH37 ∘ MH37**: filling twice is filling once (upstream lines 5112–5140: after the first call
both hints of a cacheable result are set and the discriminator is unchanged; MHR15). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.fill_missing_cache_hints_idem
    (self : model.ServerResult) :
    (do
      let r ← fill_missing_cache_hints self
      fill_missing_cache_hints r) ⦃ (result : model.ServerResult) =>
      result = hintsFilled self ⦄ :=
  rmcp.model.ServerResult.fill_missing_cache_hints_idem self

/--
info: 'Theorems.model.ServerResult.fill_missing_cache_hints_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.fill_missing_cache_hints_idem

/-- **MH36 ∘ MH35**: the task acknowledgement keeps its `"complete"` discriminator when stripped
for a legacy peer (upstream lines 5043–5045, 5080: `TaskAckResult` is not among the ten variants;
MHR2). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.strip_result_type_for_legacy_peer_task_ack :
    (do
      let r ← task_ack ()
      strip_result_type_for_legacy_peer r) ⦃ (result : model.ServerResult) =>
      result = .TaskAckResult { result_type := model.ResultType.COMPLETE, «meta» := none } ⦄ :=
  rmcp.model.ServerResult.strip_result_type_for_legacy_peer_task_ack

/--
info: 'Theorems.model.ServerResult.strip_result_type_for_legacy_peer_task_ack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.strip_result_type_for_legacy_peer_task_ack

/-- **MH36 ∘ D02** (the doc example, upstream lines 5059–5067): stripping
`CallToolResult(CallToolResult::success(content))` removes its `"complete"` discriminator and keeps
the rest of D02's struct (`content`, `is_error: Some(false)`, no structured content, no meta). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.strip_result_type_for_legacy_peer_callToolResult_success
    (content : alloc.vec.Vec model.content.ContentBlock) :
    (do
      let c ← model.CallToolResult.success content
      strip_result_type_for_legacy_peer (.CallToolResult c)) ⦃ (result : model.ServerResult) =>
      result = .CallToolResult
        { result_type := none, content, structured_content := none, is_error := some false,
          «meta» := none } ⦄ :=
  rmcp.model.ServerResult.strip_result_type_for_legacy_peer_callToolResult_success content

/--
info: 'Theorems.model.ServerResult.strip_result_type_for_legacy_peer_callToolResult_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.strip_result_type_for_legacy_peer_callToolResult_success

/-- **MH37 ∘ RP05** (the doc example, upstream lines 5100–5111): filling
`ListResourcesResult(ListResourcesResult::default())` gives `ttl_ms: Some(0)` and `cache_scope:
Some(Private)`, every other field as RP05 (`Some(COMPLETE)`, no meta, no cursor, no resources). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.model.ServerResult.fill_missing_cache_hints_listResourcesResult_default :
    (do
      let r ← model.ListResourcesResult.Insts.CoreDefaultDefault.default
      fill_missing_cache_hints (.ListResourcesResult r)) ⦃ (result : model.ServerResult) =>
      result = .ListResourcesResult
        { result_type := some model.ResultType.COMPLETE, «meta» := none, next_cursor := none,
          ttl_ms := some 0#u64, cache_scope := some .Private,
          resources := alloc.vec.Vec.new model.resource.Resource } ⦄ :=
  rmcp.model.ServerResult.fill_missing_cache_hints_listResourcesResult_default

/--
info: 'Theorems.model.ServerResult.fill_missing_cache_hints_listResourcesResult_default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.model.ServerResult.fill_missing_cache_hints_listResourcesResult_default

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
