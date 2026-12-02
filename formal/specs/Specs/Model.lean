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

@[expose] public section

/-!
# Spec file for crates/rmcp/src/model.rs (public API: M01–M05, M09–M14, C03; completion API)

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
M09 (2926), M10 (2934), M11 (2942), M12 (2958), M13 (3741, with `as_prompt_name_fail`), M14
(3749, with `as_resource_uri_fail`), with the 35 non-composition statements of the completion API
(section "Completion API (F01–F21)" below) at their place in the source: F01–F17 (lines
3511–3733, each with its failure companions, corollaries and boundary statements) between M12 and
M13, and F18–F21 (lines 3765–3806) after M14. The compositions come last: the joint lemmas of plan
Section 16.1 (`SamplingContent.is_empty_eq_len_eq_zero`, `SamplingContent.first_eq_head?_into_vec`,
`SamplingContent.len_eq_len_into_vec`, `JsonRpcMessage.exactly_one_some`), the composition theorem
C03 `into_result_eq` (plan Section 16.4, proved in `Proofs/Model/JsonRpcMessage.lean`) and the 8
top-level compositions of the completion API.

Not translated (outside the Phase 2 scope, plan Section 13, "Not claimed"): every other item of
`model.rs` except the completion API (F01–F21, below). Besides the thirteen `model.rs` targets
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
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs.JsonRpc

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

/-! ## Compositions: the joint lemmas, C03 and the completion API compositions -/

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
