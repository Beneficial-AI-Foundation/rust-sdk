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

@[expose] public section

/-!
# Spec file for crates/rmcp/src/model.rs (M01–M05, M09–M14, C03; completion, subscription API)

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

Statements here, in Rust source order: M01 (819), M02 (825), M03 (831), M04 (837), M05 (843),
the 18 non-composition statements of the subscription filter API (section "Subscription filter
API (Z01–Z13)" below; Z01–Z13, lines 2261–2456, Z09 and Z10 each followed by their failure
companions), M09 (2926), M10 (2934), M11 (2942), M12 (2958), M13 (3741, with
`as_prompt_name_fail`), M14 (3749, with `as_resource_uri_fail`), with the 35 non-composition
statements of the completion API (section "Completion API (F01–F21)" below) at their place in the
source: F01–F17 (lines 3511–3733, each with its failure companions, corollaries and boundary
statements) between M12 and M13, and F18–F21 (lines 3765–3806) after M14. The compositions come
last: the joint lemmas of plan Section 16.1 (`SamplingContent.is_empty_eq_len_eq_zero`,
`SamplingContent.first_eq_head?_into_vec`, `SamplingContent.len_eq_len_into_vec`,
`JsonRpcMessage.exactly_one_some`), the composition theorem C03 `into_result_eq` (plan Section
16.4, proved in `Proofs/Model/JsonRpcMessage.lean`), the 8 top-level compositions of the
completion API and the 8 compositions of the subscription filter API.

Not translated (outside the Phase 2 scope, plan Section 13, "Not claimed"): every other item of
`model.rs` except the completion API (F01–F21, below) and the subscription filter API (Z01–Z13,
Z03a, below). Besides the thirteen `model.rs` targets
(M06/M07 are in `formal/proofs/Proofs/Internal/Model.lean`), the translation contains the derived
`PartialEq` of `NumberOrString` (line 304), which M07 calls; no statement is about it.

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
(`Rmcp/Funs.lean` line 7922, upstream line 1033), are discharged by the kernel-checked default
argument of `toStr`).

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
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs.JsonRpc
open Defs.CodecState (IterYields)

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
