/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Model.Capabilities

@[expose] public section

/-!
# Public API of `crates/rmcp/src/model/capabilities.rs`: the capability builders (J01–J47)

The 45 top-level statements of the capability builders, signed off by the spec owner on
2026-12-01 (decision JS1) and proved in `formal/proofs/Proofs/Model/Capabilities.lean`; the 14
statements about the intermediate J10, J32 `build` and the compositions that mention them are
restated in `formal/proofs/Proofs/Internal/Model/Capabilities.lean`. The theorem docstrings below
are the signed-off text, with the bug numbers of decision JS2 added.

## Targets and placement

The 47 targets of `crates/rmcp/src/model/capabilities.rs` (Rust source order, as in the
`start_from` block of `crates/rmcp/Cargo.toml` and `formal/trusted/evidence/README.md`, "Capability
builder externals"): J01–J06 the elicitation capability constructors and setters; J07, J08
`supports_tasks`; J09–J30 the `ServerCapabilities` builder; J31–J47 the `ClientCapabilities`
builder. J30 and J44 (`enable_tasks`) are translated through hunks C1 and C2 of translation patch
14 (linkage `patch-14`); the other 45 from the unmodified source (`ORIGINAL`).

Placement (computed from the bodies in `Rmcp/Funs.lean`): J10 `ServerCapabilitiesBuilder::build` is
called by J11 (the `From` impl, `builder!` line 304) and J32 `ClientCapabilitiesBuilder::build` by
J33, so J10 and J32 are **intermediate** (`Internal`). No other target is called by a translated
function (J07, J08, J30, J44 have no translated caller; `enable_elicitation_schema_validation`,
which writes `form` directly (lines 563–566) and calls no target, is not translated), so the other
45 are **top-level** (`Specs`). Every composition that mentions `build` (J10, J32) is `Internal`.

| ID | Function | Statement | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| J01 | `FormElicitationCapability::new` | `FormElicitationCapability.new_spec` | `{schema_validation: None}` | none | Specs |
| J02 | `FormElicitationCapability::with_schema_validation` | `FormElicitationCapability.with_schema_validation_spec` | `{schema_validation: Some(enabled)}` | none | Specs |
| J03 | `UrlElicitationCapability::new` | `UrlElicitationCapability.new_spec` | `()` | none | Specs |
| J04 | `ElicitationCapability::new` | `ElicitationCapability.new_spec` | `{form: None, url: None}` | none | Specs |
| J05 | `ElicitationCapability::with_form` | `ElicitationCapability.with_form_spec` | `form := Some(form)`, `url` kept | none | Specs |
| J06 | `ElicitationCapability::with_url` | `ElicitationCapability.with_url_spec` | `url := Some(url)`, `form` kept | none | Specs |
| J07 | `ClientCapabilities::supports_tasks` | `ClientCapabilities.supports_tasks_spec` | `true` iff `extensions` is `Some(m)` with the tasks key (R5) | sorted map, keys fit | Specs |
| J08 | `ServerCapabilities::supports_tasks` | `ServerCapabilities.supports_tasks_spec` | idem | sorted map, keys fit | Specs |
| J09 | `ServerCapabilities::builder` | `ServerCapabilities.builder_spec` | every field `None` | none | Specs |
| J10 | `ServerCapabilitiesBuilder::build` | `ServerCapabilitiesBuilder.build_spec` | the seven fields moved (R1, bug H43) | none | Internal |
| J11 | `From<ServerCapabilitiesBuilder<S>> for ServerCapabilities` | `ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from_spec` | the seven fields moved | none | Specs |
| J12–J25 | `ServerCapabilitiesBuilder::enable_<field>`, `enable_<field>_with` | `…enable_<field>_spec`, `…enable_<field>_with_spec` | the field `Some(default)` / `Some(v)`, others kept (R2) | none | Specs |
| J26 | `enable_tool_list_changed` | `…EEXTLCPRTrue.enable_tool_list_changed_spec` | `tools` mapped to `{list_changed: Some(true)}`, a no-op on `None` (R1, bug H43) | none | Specs |
| J27 | `enable_prompts_list_changed` | `…EEXTLCTrueRT.enable_prompts_list_changed_spec` | idem on `prompts` (R1, bug H43) | none | Specs |
| J28 | `enable_resources_list_changed` | `…EEXTLCPTrueT.enable_resources_list_changed_spec` | `list_changed := Some(true)` in `resources`, `subscribe` kept (R1, bug H43) | none | Specs |
| J29 | `enable_resources_subscribe` | `…EEXTLCPTrueT.enable_resources_subscribe_spec` | `subscribe := Some(true)` in `resources`, `list_changed` kept (R1, bug H43) | none | Specs |
| J30 | `ServerCapabilitiesBuilder::enable_tasks` | `ServerCapabilitiesBuilder.enable_tasks_spec` | `extensions` is the old map (or the empty one) with the tasks key set to `{}`, others kept (R3, bug H44, R4, bug H45) | none | Specs |
| J31 | `ClientCapabilities::builder` | `ClientCapabilities.builder_spec` | every field `None` | none | Specs |
| J32 | `ClientCapabilitiesBuilder::build` | `ClientCapabilitiesBuilder.build_spec` | the five fields moved (R1, bug H43) | none | Internal |
| J33 | `From<ClientCapabilitiesBuilder<S>> for ClientCapabilities` | `ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from_spec` | the five fields moved | none | Specs |
| J34–J43 | `ClientCapabilitiesBuilder::enable_<field>`, `enable_<field>_with` | `…enable_<field>_spec`, `…enable_<field>_with_spec` | the field `Some(default)` / `Some(v)`, others kept (R2) | none | Specs |
| J44 | `ClientCapabilitiesBuilder::enable_tasks` | `ClientCapabilitiesBuilder.enable_tasks_spec` | as J30 (R3, bug H44, R4, bug H45) | none | Specs |
| J45 | `enable_roots_list_changed` | `…EEXTTrueSEL.enable_roots_list_changed_spec` | `roots` mapped to `{list_changed: Some(true)}` (R1, bug H43) | none | Specs |
| J46 | `enable_sampling_tools` | `…EEXTRTrueEL.enable_sampling_tools_spec` | `tools := Some({})` in `sampling`, `context` kept (R1, bug H43) | none | Specs |
| J47 | `enable_sampling_context` | `…EEXTRTrueEL.enable_sampling_context_spec` | `context := Some({})` in `sampling`, `tools` kept (R1, bug H43) | none | Specs |
| J11 = J10 | `From::from(b)` vs `b.build()` | `ServerCapabilities.from_eq_build` | the same `Result` | none | Internal |
| J33 = J32 | idem, client | `ClientCapabilities.from_eq_build` | the same `Result` | none | Internal |
| J10 ∘ J09 | `ServerCapabilities::builder().build()` | `ServerCapabilities.builder_build` | `ok` of every field `None` | none | Internal |
| J32 ∘ J31 | `ClientCapabilities::builder().build()` | `ClientCapabilities.builder_build` | idem | none | Internal |
| doc example | server doc example (lines 212–218) | `ServerCapabilities.builder_doc_example` | `ok` of the expected struct | none | Internal |
| doc example | client doc example (lines 171–173) | `ClientCapabilities.builder_doc_example` | `ok` of the expected struct | none | Internal |
| J08 ∘ J10 ∘ J30 | `b.enable_tasks().build().supports_tasks()` | `ServerCapabilitiesBuilder.enable_tasks_build_supports_tasks` | `true` | sorted map, keys fit | Internal |
| J07 ∘ J32 ∘ J44 | idem, client | `ClientCapabilitiesBuilder.enable_tasks_build_supports_tasks` | `true` | sorted map, keys fit | Internal |
| J08 ∘ J10 ∘ J30 ∘ J09 | `builder().enable_tasks().build().supports_tasks()` | `ServerCapabilities.builder_enable_tasks_supports_tasks` | `ok true` | none | Internal |
| J07 ∘ J32 ∘ J44 ∘ J31 | idem, client | `ClientCapabilities.builder_enable_tasks_supports_tasks` | `ok true` | none | Internal |
| J08 ∘ J10 ∘ J14 ∘ J30 ∘ J09 | `builder().enable_tasks().enable_extensions().build().supports_tasks()` | `ServerCapabilities.builder_enable_tasks_enable_extensions_supports_tasks` | `ok false` (R4, bug H45) | none | Internal |
| J07 ∘ J32 ∘ J36 ∘ J44 ∘ J31 | idem, client | `ClientCapabilities.builder_enable_tasks_enable_extensions_supports_tasks` | `ok false` (R4, bug H45) | none | Internal |

So 47 targets (47 statements, no failure companion: no target can fail, see below) and 12
compositions: 59 statements; 14 `Internal` (J10, J32 and the 12 compositions), 45 `Specs`. Names
are relative to `rmcp.model.capabilities`; the restated theorem is
`Theorems.capabilities.<Statement>` without `_spec`.

## What the statements promise

`f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking in the Lean model
and that `result` satisfies `P` (plan Section 3). No target returns a Rust `Result`. Every
postcondition except J07, J08, J30, J44 is a whole-value equality. J07 and J08 determine the
`Bool` result by an `↔`. J30 and J44 give every field but `extensions` by equality, and the new
`extensions` map by its lookups and its sortedness (as K09 `with_field` of `skill.rs` and the
property inserts of `elicitation_schema.rs`): for a sorted map (`KeysSorted`, the Rust map
invariant) the lookups determine the entries, so the result is unique.

**No failure companion.** No target can fail in the model: J01–J06, J09–J29, J31–J43, J45–J47 are
`ok` of a struct after calls of `Option::default`, `BTreeMap::default`, `serde_json::Map::default`,
`PhantomData::default` and `Option::as_mut`, which are `ok`. J30 and J44 call
`Option::get_or_insert_with` with the closure of hunk C1 (`BTreeMap::new`, `ok`),
`str::to_owned` on the constant `TASKS_EXTENSION_ID` (it fails only on bytes that are not UTF-8;
the constant is valid UTF-8, `task.rs` line 14), `serde_json::Map::new` (`ok`) and
`BTreeMap::insert` with `Ord for String` (never fails), so every step succeeds whatever `self`
(no premise). J07 and J08 can fail in the model only where `Borrow<str>` of a key fails (a key
longer than `Usize.max` bytes, which no Rust `String` is), excluded by their premise.

**Typestate.** The const parameters of the typestate (`const E: bool`, …) are `Bool` arguments of
the translated functions, and the builder state types are reducible `Unit` definitions, so they
cannot be inferred from `self`: every statement quantifies them as implicit binders and passes them
explicitly with `@`. The `Bool` arguments passed with `@`, and the claims "flag X set" in the
docstrings, come from the binder order of the translated signatures; Lean does not check them (the
state types reduce to `Unit`, so any `Bool`s elaborate), they are documentation. In review round 2
they were checked mechanically against the translated binder order for the 31 single-call statements
(0 mismatches) and by hand for the compositions. The statements do not use the typestate as an
invariant: the builder fields are `pub` (`builder!` line 286) and the builders derive `Default` for
every state (lines 278, 283), so a builder in any state may hold any field values (R1, bug H43, R2).
`build`, `From` and `enable_tasks` are generic in the state `S` (lines 295, 302, 445, 499); their
statements quantify `S`.

**Maps.** A Rust `BTreeMap<String, JsonObject>` is its list of entries in the order of iteration
(`trusted/Rmcp/TypesExternal.lean`, `BTreeMap`): in Rust ascending by key with distinct keys, the
invariant `Defs.ElicitationSchema.KeysSorted` (strictly ascending UTF-8 bytes, generic in the
value type), which the Lean type does not carry. The lookup `Defs.ElicitationSchema.propertyLookup`
and the key list `Defs.ElicitationSchema.propertyNames` are reused as well (both generic in the
value type; their names come from the property maps of `elicitation_schema.rs`, their meaning is
`BTreeMap::get` and `keys()`). The key `"io.modelcontextprotocol/tasks"` is the Lean `String` whose
UTF-8 bytes are those of the translated global `model.task.TASKS_EXTENSION_ID` (`task.rs` line 14,
`toStr "io.modelcontextprotocol/tasks"`).

## Premises (caller must ensure)

* **sorted map, keys fit** (`h_extensions`, J07, J08 and the two general `enable_tasks`
  compositions): if `extensions` is `Some(m)`, then `m` is sorted with distinct keys
  (`KeysSorted m`) and each of its keys has at most `Usize.max` UTF-8 bytes
  (`Defs.Skill.UsizeFits`). Every Rust map meets both (the `BTreeMap` invariant; a Rust `String` has
  at most `isize::MAX` bytes). They are the conditions of the stated exception of the model of
  `BTreeMap::contains_key` (decision JD2; `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the
  external models"): the model is a linear walk that stops at the first key greater than the tasks
  key, exact only on sorted entries, and the model of `Borrow<str>` for `String` fails on a string
  longer than `Usize.max` bytes. The premise is stated as an implication on `self.extensions`, so
  `extensions = None` needs nothing. The maps the builders build meet it: `None` from J09/J31,
  the empty map from J14/J36 and from the closure of J30/J44, and J30/J44 keep sortedness (their
  postcondition) and add only the tasks key.
* No other premise.

## External models used

`Default` of `PhantomData` (J09, J31 through the derived `Default` of the builders);
`Option::as_ref` and `BTreeMap::contains_key` (`ExtModel.btreeContains`), `Borrow<str>` for `String`
and `Ord for str` (J07, J08); `Option::as_mut` (J26–J29, J45–J47, human decision JD5);
`Option::get_or_insert_with`, `BTreeMap::new`, `str::to_owned`, `serde_json::Map::new`,
`BTreeMap::insert` (`ExtModel.btreeInsert`) and `Ord for String` (J30, J44); `Default` of `BTreeMap`
(J12, J14, J34, J36) and of `serde_json::Map` (J16, J18, J46, J47); `Default` of `Option`
(`core.option.Option.Insts.CoreDefaultDefault.default`, `ok none`, an earlier model, exact by its
body; through the derived `Default` impls in J01, J04, J09, J20, J22, J24, J31, J38, J40, J42). All
are repository models in `formal/trusted/Rmcp/FunsExternal.lean` and exact (for the new ones
decision JD2, `formal/trusted/evidence/README.md`, "Capability builder externals"); only
`Option::is_some_and` (J07, J08) comes from the Aeneas library.

## Not covered

Stated exceptions (decision JD2, `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external
models"): drop glue is not modelled, so the drop of a replaced JSON object on the success path,
which recurses and may overflow the stack on a deeply nested value (`serde_json 1.0.157` has no
iterative `Drop`), is not stated: J12–J19 and J34–J37 (the previous value of `experimental`,
`extensions`, `logging`, `completions`, possible since the fields are `pub`), J40, J41 (the previous
`sampling`), J30, J44 (the previous settings of the tasks key, returned by `BTreeMap::insert` and
dropped) and J46, J47 (the previous `tools` or `context` object); as P05 (`prompt.rs`, decision PD1)
and V14 (`mrtr.rs`, decision VD1). Allocation failure (`BTreeMap::insert`, `to_owned`). The
`serde_json` feature `preserve_order` (a `JsonObject` is then an `IndexMap`; the statements only
move `JsonObject`s or build the empty one, so they hold either way). Out of scope (decision JD3):
`ServerCapabilities::{skills, supports_skills, supports_directory_read}`,
`ServerCapabilitiesBuilder::{enable_skills, enable_skills_with_directory_read, enable_skills_with}`;
`enable_elicitation_schema_validation` (feature `elicitation`, not translated); the derived
`Debug`, `Serialize`, `Deserialize`, `Clone`, `PartialEq`, `Default` (and `JsonSchema`) impls;
upstream's `mod test`.

## Bugs and recorded behaviours (decision JS2)

Stated exactly; signed off and proved 2026-12-01 (decision JS1). Classified on 2026-12-01
(decision JS2): R1 is bug **H43**, R3 is bug **H44** and R4 is bug **H45**, all three of low
severity (`formal/docs/FINDINGS.md`, "Bugs found"); R2 and R5 are recorded behaviours, not bugs.

* **R1** (bug H43, low severity; sub-capability setters do nothing when the sub-capability is
  absent; the typestate does not exclude it): `enable_tool_list_changed`,
  `enable_prompts_list_changed`, `enable_resources_list_changed`, `enable_resources_subscribe`
  (lines 405–441), `enable_roots_list_changed`, `enable_sampling_tools`, `enable_sampling_context`
  (lines 518–552) write only `if let Some(c) = self.<field>.as_mut()`; on `None` they return `self`
  unchanged, with no error and no panic. The typestate flag `true` (e.g. `TOOLS` in line 403) does
  not guarantee `Some`: the builder has no `#[non_exhaustive]` and all its fields,
  `state: PhantomData<S>` included, are `pub` (`builder!` lines 285–288), so the struct literal is
  allowed outside the crate (`#[expect(clippy::exhaustive_structs)]`, line 284, only silences a
  lint), and
  `#[derive(Default)]` on both the state (line 278) and the builder (line 283) makes
  `ServerCapabilitiesBuilder::<ServerCapabilitiesBuilderState<false, false, false, false, false,
  false, true>>::default()` a builder with the `TOOLS` flag set and `tools: None`; its
  `enable_tool_list_changed().build()` has `tools: None`, silently not declaring the `tools`
  capability the call names. Likewise `b.tools = None` after `enable_tools()`. The JD test
  `j14_sub_capability_setters` (patch 02) checks the no-op on such builders. `build` (J10, J32)
  ignores the state as well. J26–J29, J45–J47 (the `Option.map` form, `none ↦ none`), J10, J32.
* **R2** (recorded behaviour; `enable_<field>` and `enable_<field>_with` replace an existing value):
  each sets its field to `Some(default)` or `Some(v)` (`builder!` lines 339, 352), discarding a
  value already there. The typestate rejects a second `enable_<field>` on the same field, but not a
  field set directly (`pub`), e.g. `let mut b = ServerCapabilities::builder(); let mut t =
  ToolsCapability::default(); t.list_changed = Some(true); b.tools = Some(t);` then
  `b.enable_tools()` gives `tools: Some(ToolsCapability { list_changed: None })` (the struct
  literal `ToolsCapability { … }` does not compile outside the crate: `#[non_exhaustive]`, line 58,
  error E0639). J12–J25, J34–J43.
* **R3** (bug H44, low severity; `enable_tasks` overwrites the tasks settings, and is not guarded by
  the typestate): `insert(TASKS_EXTENSION_ID, JsonObject::new())` (lines 449–451, 503–505) replaces
  settings already declared for the tasks key by `{}` (`BTreeMap::insert` replaces the value); the
  impl is generic in `S` (lines 445, 499), so it can be called any number of times in any state
  (idempotent on sorted maps, which every Rust map is). The JD test `j14_enable_tasks` checks the
  replacement and the idempotence. J30, J44.
* **R4** (bug H45, low severity; `enable_extensions` / `enable_extensions_with` after `enable_tasks`
  silently drop the tasks declaration): `enable_tasks` does not set the `EXTENSIONS` flag (it
  returns `Self`, lines 448, 502), so `enable_extensions()` (`builder!` lines 332–343: `extensions:
  Some(Default::default())`) or `enable_extensions_with(m)` (lines 345–356: `Some(m)`) is still
  callable afterwards and replaces the whole map, losing the tasks key (and any other extension).
  The result depends on the call order: `builder().enable_extensions_with(m).enable_tasks()`
  declares tasks, `builder().enable_tasks().enable_extensions_with(m)` does not (unless `m` has the
  key), with no compile-time or run-time signal. The same holds for the skills extension (not a
  target). Compositions `ServerCapabilities.builder_enable_tasks_enable_extensions_supports_tasks`,
  `ClientCapabilities.builder_enable_tasks_enable_extensions_supports_tasks` (`ok false`); J14, J15,
  J36, J37 with J30, J44.
* **R5** (recorded behaviour; `supports_tasks` tests only the presence of the key): the result is
  `true` exactly when `extensions` is `Some(m)` and `m` has the key
  `"io.modelcontextprotocol/tasks"` (lines 202–204, 250–252), whatever its settings object; the key
  in `experimental` does not count, and an empty `extensions` map is `false`. The comparison is
  byte-exact (no case folding, no prefix match). J07, J08; JD test `j14_supports_tasks`.

## Rust tests

Upstream `mod test` (lines 572 onwards): `test_builder` runs J12, J16, J20, J22, J24, J26 on
`<ServerCapabilitiesBuilder>::default()` and J34, J38, J45, J40 on `<ClientCapabilitiesBuilder>` and
checks the fields (`builder_doc_example` is the same chain without `enable_logging`);
`test_tasks_extension_capability` runs `builder().enable_tasks().build().supports_tasks()` for both
sides (`…builder_enable_tasks_supports_tasks`) and the serialised key. Translation patch 02 adds the
JD tests `j14_enable_tasks` (J30, J44, R3, bug H44), `j14_supports_tasks` (J07, J08, R5, the
near-miss keys), `j14_builder_fields` (J09–J25, J31–J43, R2, J11/J33 against `build`),
`j14_sub_capability_setters` (J26–J29, J45–J47, R1, bug H43), `j14_elicitation_capabilities`
(J01–J06) and `j14_enable_tasks_then_enable_extensions_drops_tasks` (J14, J15, J36, J37 with J30,
J44; R4, bug H45, decision JS2). Upstream `test_client_extensions_capability` (lines 692–717) runs J31, J37, J40, J32
(`builder().enable_extensions_with(m).enable_sampling().build()`) and
`test_server_extensions_capability` (lines 719–737) runs J09, J15, J24, J10
(`builder().enable_extensions_with(m).enable_tools().build()`); both then check the serialised JSON,
which is not translated. Upstream `test_extensions_empty_settings` (lines 759–777) runs J31, J37,
J32 (`builder().enable_extensions_with(m).build()`) and checks the serialised JSON. Upstream
`supports_skills_is_false_without_the_extension` (lines 658–666) runs J09, J30, J10
(`builder().enable_tasks().build()`) before the out-of-scope `supports_skills`; the other skills
tests that run targets (lines 636–656, 668–672) run J09 and J10 around the out-of-scope
`enable_skills*`.

## Line citations

"line" is `crates/rmcp/src/model/capabilities.rs` at upstream `7caec76` (blob `4efb7a5`). "patched"
is the copy with translation patches 01–14 (blob `26fd7bc`; the 01–13 copy is blob `f512f15`), whose lines are the `Source:` lines of
`Rmcp/Funs.lean`: hunk `@@ -445,10 +445,14 @@` inserts four lines after upstream line 447 and hunk
`@@ -499,10 +503,14 @@` four lines after upstream line 501, so the patched copy equals upstream up
to line 447, upstream lines 448–501 are patched +4 (server `enable_tasks` 448–453 is patched
452–457; the client `builder!` invocation 480–496 is patched 484–500) and upstream lines 502 onwards
are patched +8 (client `enable_tasks` 502–507 is patched 510–515, `enable_roots_list_changed`
518–523 is patched 526–531, `enable_sampling_tools` 535–540 is patched 543–548,
`enable_sampling_context` 547–552 is patched 555–560). The targets generated by `builder!` cite its
body (lines 275–382: `builder` 291–293, `build` 296–300, `From` 303–305, `enable_<field>` 332–343,
`enable_<field>_with` 345–356) and the invocation (server 385–399, client 480–496).

## Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.capabilities.<Statement>` (the name of
its statement without `_spec`), proved by its spec theorem `rmcp.model.capabilities.<Statement>` in
`formal/proofs/Proofs/Model/Capabilities.lean`, and followed by the assumptions its proof depends
on, checked by `#print axioms` under `#guard_msgs`. The restated text is that of the signed-off
statements; the restatements stay in the namespace of the draft (`rmcp.model.capabilities`;
`theorem _root_.Theorems.…`), so that the statement text is unchanged. J07 and J08 are proved
through the lemma `Proofs.Model.Capabilities.btreeContains_str_eq` (the `contains_key` model with
`Borrow<str>` and `Ord for str` decides key membership on sorted entries whose keys fit), J30 and
J44 through `Proofs.Model.Capabilities.insert_tasks_props` (lookups and sortedness after
`BTreeMap::insert` of the tasks key, from the `mapInsert` lemmas of `skill.rs` and
`elicitation_schema.rs`).

*Sign-off.* The 59 statements (45 here, 14 in
`formal/proofs/Proofs/Internal/Model/Capabilities.lean`): signed off by the spec owner (Hoang Le
Truong) on 2026-12-01 (decision JS1) and proved; drafted by AI (Claude Code `mcp-spec`,
`claude-opus-5-5`), text revised in spec rounds 1–2. R1, R3 and R4 are bugs H43, H44, H45, all of
low severity; R2 and R5 are recorded behaviours (decision JS2).

*Definitions:* `Defs.ElicitationSchema.KeysSorted`, `propertyLookup`, `propertyNames` and
`Defs.Skill.UsizeFits` (existing, signed off with `elicitation_schema.rs` and `skill.rs`).
*External models used*: see above. No statement reaches a native-code assumption.

*Linkage.* J30 and J44 are translated through hunks C1 and C2 of translation patch 14 (linkage
`patch-14`); the other 45 targets from the unmodified source (`ORIGINAL`), certified by the
linkage check.

*Translated configuration* (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan
Section 15), with `overflow-checks=true` and `debug-assertions=true` (plan Section 1); the
working-tree translation of upstream `7caec76` with translation patches 01–14 applied in order.
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs.ElicitationSchema (KeysSorted propertyLookup propertyNames)
open Defs.Skill (UsizeFits)

namespace rmcp.model.capabilities

/-! ## J01–J06: elicitation capabilities (lines 94–147) -/

/-- **Spec theorem for `rmcp::model::capabilities::FormElicitationCapability::new`** (J01)

Exactly `FormElicitationCapability { schema_validation: None }`: `Self::default()` (lines 95–97),
the derived `Default` (line 82) of the one field `schema_validation: Option<bool>` (line 91). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.FormElicitationCapability.new :
    FormElicitationCapability.new ⦃ (result : FormElicitationCapability) =>
      result = { schema_validation := none } ⦄ :=
  rmcp.model.capabilities.FormElicitationCapability.new_spec

/--
info: 'Theorems.capabilities.FormElicitationCapability.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.FormElicitationCapability.new

/-- **Spec theorem for
`rmcp::model::capabilities::FormElicitationCapability::with_schema_validation`** (J02)

Exactly `{ schema_validation: Some(enabled) }` (line 100), whatever `self.schema_validation` was
(replaced; `Some(false)` for `enabled = false`, not `None`). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.capabilities.FormElicitationCapability.with_schema_validation
    (self : FormElicitationCapability) (enabled : Bool) :
    FormElicitationCapability.with_schema_validation self enabled ⦃
      (result : FormElicitationCapability) =>
      result = { schema_validation := some enabled } ⦄ :=
  rmcp.model.capabilities.FormElicitationCapability.with_schema_validation_spec self enabled

/--
info: 'Theorems.capabilities.FormElicitationCapability.with_schema_validation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.FormElicitationCapability.with_schema_validation

/-- **Spec theorem for `rmcp::model::capabilities::UrlElicitationCapability::new`** (J03)

The unit value: `Self::default()` (lines 112–114) of the field-less struct (line 109). No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.UrlElicitationCapability.new :
    UrlElicitationCapability.new ⦃ (result : UrlElicitationCapability) =>
      result = () ⦄ :=
  rmcp.model.capabilities.UrlElicitationCapability.new_spec

/--
info: 'Theorems.capabilities.UrlElicitationCapability.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.UrlElicitationCapability.new

/-- **Spec theorem for `rmcp::model::capabilities::ElicitationCapability::new`** (J04)

Exactly `ElicitationCapability { form: None, url: None }`: `Self::default()` (lines 134–136), the
derived `Default` (line 120) of the fields `form`, `url` (lines 127, 130). Neither mode is declared.
No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ElicitationCapability.new :
    ElicitationCapability.new ⦃ (result : ElicitationCapability) =>
      result = { form := none, url := none } ⦄ :=
  rmcp.model.capabilities.ElicitationCapability.new_spec

/--
info: 'Theorems.capabilities.ElicitationCapability.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ElicitationCapability.new

/-- **Spec theorem for `rmcp::model::capabilities::ElicitationCapability::with_form`** (J05)

`form := Some(form)` (line 139), replacing an existing form; `url` unchanged. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ElicitationCapability.with_form (self : ElicitationCapability)
    (form : FormElicitationCapability) :
    ElicitationCapability.with_form self form ⦃ (result : ElicitationCapability) =>
      result = { form := some form, url := self.url } ⦄ :=
  rmcp.model.capabilities.ElicitationCapability.with_form_spec self form

/--
info: 'Theorems.capabilities.ElicitationCapability.with_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ElicitationCapability.with_form

/-- **Spec theorem for `rmcp::model::capabilities::ElicitationCapability::with_url`** (J06)

`url := Some(url)` (line 144), replacing an existing url capability; `form` unchanged. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ElicitationCapability.with_url (self : ElicitationCapability)
    (url : UrlElicitationCapability) :
    ElicitationCapability.with_url self url ⦃ (result : ElicitationCapability) =>
      result = { form := self.form, url := some url } ⦄ :=
  rmcp.model.capabilities.ElicitationCapability.with_url_spec self url

/--
info: 'Theorems.capabilities.ElicitationCapability.with_url' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ElicitationCapability.with_url

/-! ## J07, J08: `supports_tasks` (lines 198–206, 246–253) -/

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilities::supports_tasks`** (J07)

`true` exactly when `extensions` is `Some(m)` and `m` has the key `"io.modelcontextprotocol/tasks"`
(`self.extensions.as_ref().is_some_and(|e| e.contains_key(TASKS_EXTENSION_ID))`, lines 202–204;
`TASKS_EXTENSION_ID`, `task.rs` line 14), whatever the settings stored under it; `experimental` is
not read (R5).

Premise: sorted map, keys fit (`h_extensions`; on `Some(m)` only, the conditions of the
`contains_key` model, decision JD2). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilities.supports_tasks (self : ClientCapabilities)
    (h_extensions : ∀ m, self.extensions = some m →
      KeysSorted m ∧ ∀ k ∈ propertyNames m, UsizeFits k) :
    ClientCapabilities.supports_tasks self ⦃ (result : Bool) =>
      (result = true ↔ ∃ m, self.extensions = some m ∧
        "io.modelcontextprotocol/tasks" ∈ propertyNames m) ⦄ :=
  rmcp.model.capabilities.ClientCapabilities.supports_tasks_spec self h_extensions

/--
info: 'Theorems.capabilities.ClientCapabilities.supports_tasks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilities.supports_tasks

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilities::supports_tasks`** (J08)

`true` exactly when `extensions` is `Some(m)` and `m` has the key `"io.modelcontextprotocol/tasks"`
(lines 250–252, the same body as J07), whatever the settings stored under it; `experimental` is not
read (R5).

Premise: sorted map, keys fit (`h_extensions`, as J07). Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilities.supports_tasks (self : ServerCapabilities)
    (h_extensions : ∀ m, self.extensions = some m →
      KeysSorted m ∧ ∀ k ∈ propertyNames m, UsizeFits k) :
    ServerCapabilities.supports_tasks self ⦃ (result : Bool) =>
      (result = true ↔ ∃ m, self.extensions = some m ∧
        "io.modelcontextprotocol/tasks" ∈ propertyNames m) ⦄ :=
  rmcp.model.capabilities.ServerCapabilities.supports_tasks_spec self h_extensions

/--
info: 'Theorems.capabilities.ServerCapabilities.supports_tasks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilities.supports_tasks

/-! ## J09–J11: `ServerCapabilities::builder`, `build`, `From` (`builder!` lines 289–306, invocation
lines 385–399) -/

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilities::builder`** (J09)

The builder in the all-`false` state with every field `None`:
`<ServerCapabilitiesBuilder>::default()` (`builder!` lines 291–293), the derived `Default` (line
283) of seven `Option` fields (line 286) and `PhantomData` (line 287). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilities.builder :
    ServerCapabilities.builder ⦃ (result : ServerCapabilitiesBuilder
        (ServerCapabilitiesBuilderState false false false false false false false)) =>
      result = {
        experimental := none, extensions := none, logging := none,
        completions := none, prompts := none, resources := none, tools := none,
        state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilities.builder_spec

/--
info: 'Theorems.capabilities.ServerCapabilities.builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilities.builder

/-- **Spec theorem for
`<rmcp::model::capabilities::ServerCapabilities as From<ServerCapabilitiesBuilder<S>>>::from`**
(J11)

The seven fields of `builder` moved unchanged (`builder.build()`, `builder!` lines 303–305, then
lines 296–300), for every state `S` (line 302). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from {S : Type}
    (builder : ServerCapabilitiesBuilder S) :
    ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from builder ⦃
      (result : ServerCapabilities) =>
      result = {
        experimental := builder.experimental, extensions := builder.extensions,
        logging := builder.logging, completions := builder.completions,
        prompts := builder.prompts, resources := builder.resources, tools := builder.tools } ⦄ :=
  rmcp.model.capabilities.ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from_spec
    builder

/--
info: 'Theorems.capabilities.ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from

/-! ## J12–J25: `ServerCapabilitiesBuilder::enable_<field>`, `enable_<field>_with` (`builder!` lines
321–357, invocation lines 385–399; one const-generic impl per field) -/

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_experimental`**
(J12)

`experimental := Some(ExperimentalCapabilities::default())`, the empty map (`builder!` line 339; the
field type, line 387), replacing an existing value (R2; its drop is not modelled, "Not covered");
the other six fields unchanged (lines 338, 340), the flag `EXPERIMENTAL` set (lines 332–336). For
every value of the other flags. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental
    {EXTENSIONS LOGGING COMPLETIONS PROMPTS RESOURCES TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState false EXTENSIONS LOGGING
      COMPLETIONS PROMPTS RESOURCES TOOLS)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental
      EXTENSIONS LOGGING COMPLETIONS PROMPTS RESOURCES TOOLS self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState true EXTENSIONS LOGGING
        COMPLETIONS PROMPTS RESOURCES TOOLS)) =>
      result = {
        experimental := some ⟨[]⟩, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_experimental_with`** (J13)

`experimental := Some(experimental)` (`builder!` line 352), replacing an existing value (R2; drop
not modelled); the other six fields unchanged (lines 351, 353), the flag `EXPERIMENTAL` set (lines
345–349). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_with
    {EXTENSIONS LOGGING COMPLETIONS PROMPTS RESOURCES TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState false EXTENSIONS LOGGING
      COMPLETIONS PROMPTS RESOURCES TOOLS))
    (experimental : alloc.collections.btree.map.BTreeMap String
      (serde_json.map.Map String serde_json.value.Value) alloc.alloc.Global) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_with
      EXTENSIONS LOGGING COMPLETIONS PROMPTS RESOURCES TOOLS self experimental ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState true EXTENSIONS LOGGING
        COMPLETIONS PROMPTS RESOURCES TOOLS)) =>
      result = {
        experimental := some experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_with_spec
    self experimental

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_with

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_extensions`**
(J14)

`extensions := Some(ExtensionCapabilities::default())`, the empty map (`builder!` line 339; line
388), replacing an existing map, including one holding the tasks key set by J30 (R2, R4, bug H45;
drop not modelled); the other six fields unchanged, the flag `EXTENSIONS` set. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions
    {EXPERIMENTAL LOGGING COMPLETIONS PROMPTS RESOURCES TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL false LOGGING
      COMPLETIONS PROMPTS RESOURCES TOOLS)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions
      EXPERIMENTAL LOGGING COMPLETIONS PROMPTS RESOURCES TOOLS self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL true LOGGING
        COMPLETIONS PROMPTS RESOURCES TOOLS)) =>
      result = {
        experimental := self.experimental, extensions := some ⟨[]⟩,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_extensions_with`** (J15)

`extensions := Some(extensions)` (`builder!` line 352), replacing an existing map, including one
holding the tasks key (R2, R4, bug H45; drop not modelled); the other six fields unchanged, the flag
`EXTENSIONS` set. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_with
    {EXPERIMENTAL LOGGING COMPLETIONS PROMPTS RESOURCES TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL false LOGGING
      COMPLETIONS PROMPTS RESOURCES TOOLS))
    (extensions : alloc.collections.btree.map.BTreeMap String
      (serde_json.map.Map String serde_json.value.Value) alloc.alloc.Global) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_with
      EXPERIMENTAL LOGGING COMPLETIONS PROMPTS RESOURCES TOOLS self extensions ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL true LOGGING
        COMPLETIONS PROMPTS RESOURCES TOOLS)) =>
      result = {
        experimental := self.experimental, extensions := some extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_with_spec
    self extensions

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_with

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_logging`**
(J16)

`logging := Some(JsonObject::default())`, the empty object (`builder!` line 339; line 393),
replacing an existing object (R2; drop not modelled); the other six fields unchanged, the flag
`LOGGING` set. Deprecated (lines 389–392), still functional. No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging
    {EXPERIMENTAL EXTENSIONS COMPLETIONS PROMPTS RESOURCES TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS false
      COMPLETIONS PROMPTS RESOURCES TOOLS)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging
      EXPERIMENTAL EXTENSIONS COMPLETIONS PROMPTS RESOURCES TOOLS self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        true COMPLETIONS PROMPTS RESOURCES TOOLS)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := some ⟨[]⟩, completions := self.completions, prompts := self.prompts,
        resources := self.resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_logging_with`**
(J17)

`logging := Some(logging)` (`builder!` line 352), replacing an existing object (R2; drop not
modelled); the other six fields unchanged, the flag `LOGGING` set. Deprecated (lines 389–392). No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_with
    {EXPERIMENTAL EXTENSIONS COMPLETIONS PROMPTS RESOURCES TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS false
      COMPLETIONS PROMPTS RESOURCES TOOLS))
    (logging : serde_json.map.Map String serde_json.value.Value) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_with
      EXPERIMENTAL EXTENSIONS COMPLETIONS PROMPTS RESOURCES TOOLS self logging ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        true COMPLETIONS PROMPTS RESOURCES TOOLS)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := some logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_with_spec
    self logging

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_with

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_completions`**
(J18)

`completions := Some(JsonObject::default())`, the empty object (`builder!` line 339; line 394),
replacing an existing object (R2; drop not modelled); the other six fields unchanged, the flag
`COMPLETIONS` set. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions
    {EXPERIMENTAL EXTENSIONS LOGGING PROMPTS RESOURCES TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
      LOGGING false PROMPTS RESOURCES TOOLS)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions
      EXPERIMENTAL EXTENSIONS LOGGING PROMPTS RESOURCES TOOLS self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        LOGGING true PROMPTS RESOURCES TOOLS)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := some ⟨[]⟩, prompts := self.prompts,
        resources := self.resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_completions_with`** (J19)

`completions := Some(completions)` (`builder!` line 352), replacing an existing object (R2; drop not
modelled); the other six fields unchanged, the flag `COMPLETIONS` set. No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_with
    {EXPERIMENTAL EXTENSIONS LOGGING PROMPTS RESOURCES TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
      LOGGING false PROMPTS RESOURCES TOOLS))
    (completions : serde_json.map.Map String serde_json.value.Value) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_with
      EXPERIMENTAL EXTENSIONS LOGGING PROMPTS RESOURCES TOOLS self completions ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        LOGGING true PROMPTS RESOURCES TOOLS)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := some completions, prompts := self.prompts,
        resources := self.resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_with_spec
    self completions

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_with

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_prompts`**
(J20)

`prompts := Some(PromptsCapability::default())`, i.e. `{ list_changed: None }` (`builder!` line 339;
line 395; derived `Default`, line 35), replacing an existing value (R2); the other six fields
unchanged, the flag `PROMPTS` set. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts
    {EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS RESOURCES TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
      LOGGING COMPLETIONS false RESOURCES TOOLS)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts
      EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS RESOURCES TOOLS self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        LOGGING COMPLETIONS true RESOURCES TOOLS)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions,
        prompts := some { list_changed := none }, resources := self.resources,
        tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_prompts_with`**
(J21)

`prompts := Some(prompts)` (`builder!` line 352), replacing an existing value (R2); the other six
fields unchanged, the flag `PROMPTS` set. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_with
    {EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS RESOURCES TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
      LOGGING COMPLETIONS false RESOURCES TOOLS))
    (prompts : PromptsCapability) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_with
      EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS RESOURCES TOOLS self prompts ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        LOGGING COMPLETIONS true RESOURCES TOOLS)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := some prompts,
        resources := self.resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_with_spec
    self prompts

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_with

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_resources`**
(J22)

`resources := Some(ResourcesCapability::default())`, i.e. `{ subscribe: None, list_changed: None }`
(`builder!` line 339; line 396; derived `Default`, line 44), replacing an existing value (R2); the
other six fields unchanged, the flag `RESOURCES` set. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources
    {EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS PROMPTS TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
      LOGGING COMPLETIONS PROMPTS false TOOLS)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources
      EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS PROMPTS TOOLS self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        LOGGING COMPLETIONS PROMPTS true TOOLS)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := some { subscribe := none, list_changed := none }, tools := self.tools,
        state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_resources_with`** (J23)

`resources := Some(resources)` (`builder!` line 352), replacing an existing value (R2); the other
six fields unchanged, the flag `RESOURCES` set. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_with
    {EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS PROMPTS TOOLS : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
      LOGGING COMPLETIONS PROMPTS false TOOLS))
    (resources : ResourcesCapability) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_with
      EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS PROMPTS TOOLS self resources ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        LOGGING COMPLETIONS PROMPTS true TOOLS)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := some resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_with_spec
    self resources

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_with

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_tools`**
(J24)

`tools := Some(ToolsCapability::default())`, i.e. `{ list_changed: None }` (`builder!` line 339;
line 397; derived `Default`, line 55), replacing an existing value (R2); the other six fields
unchanged, the flag `TOOLS` set. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools
    {EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS PROMPTS RESOURCES : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
      LOGGING COMPLETIONS PROMPTS RESOURCES false)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools
      EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS PROMPTS RESOURCES self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        LOGGING COMPLETIONS PROMPTS RESOURCES true)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources, tools := some { list_changed := none },
        state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_tools_with`**
(J25)

`tools := Some(tools)` (`builder!` line 352), replacing an existing value (R2); the other six fields
unchanged, the flag `TOOLS` set. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_with
    {EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS PROMPTS RESOURCES : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
      LOGGING COMPLETIONS PROMPTS RESOURCES false))
    (tools : ToolsCapability) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_with
      EXPERIMENTAL EXTENSIONS LOGGING COMPLETIONS PROMPTS RESOURCES self tools ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        LOGGING COMPLETIONS PROMPTS RESOURCES true)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources, tools := some tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_with_spec
    self tools

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_with

/-! ## J26–J29: sub-capability setters of `ServerCapabilitiesBuilder` (lines 401–442) -/

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_tool_list_changed`** (J26)

On `tools = Some(c)`: `tools := Some(ToolsCapability { list_changed: Some(true) })` (`c.list_changed
= Some(true)`, line 407; `list_changed` is the only field, line 61). On `tools = None`: nothing
changes, no error (lines 406–409; R1, bug H43, reachable although the flag `TOOLS` is `true`, since
the fields are `pub`). The other fields unchanged. For every value of the other flags. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed
    {E EXT L C P R : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C P R true)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed
      E EXT L C P R self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C P R true)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources,
        tools := self.tools.map fun _ => { list_changed := some true },
        state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_prompts_list_changed`** (J27)

On `prompts = Some(c)`: `prompts := Some(PromptsCapability { list_changed: Some(true) })` (line
419; the only field, line 41). On `prompts = None`: nothing changes (lines 418–421; R1, bug H43).
The other fields unchanged. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCTrueRT.enable_prompts_list_changed
    {E EXT L C R T : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C true R T)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCTrueRT.enable_prompts_list_changed
      E EXT L C R T self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C true R T)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions,
        prompts := self.prompts.map fun _ => { list_changed := some true },
        resources := self.resources, tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCTrueRT.enable_prompts_list_changed_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCTrueRT.enable_prompts_list_changed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCTrueRT.enable_prompts_list_changed

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_resources_list_changed`** (J28)

On `resources = Some(c)`: `list_changed := Some(true)` in `c`, `subscribe` kept (line 431). On
`resources = None`: nothing changes (lines 430–433; R1, bug H43). The other fields unchanged. No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_list_changed
    {E EXT L C P T : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C P true T)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_list_changed
      E EXT L C P T self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C P true T)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources.map fun c => { c with list_changed := some true },
        tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_list_changed_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_list_changed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_list_changed

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_resources_subscribe`** (J29)

On `resources = Some(c)`: `subscribe := Some(true)` in `c`, `list_changed` kept (line 438). On
`resources = None`: nothing changes (lines 437–440; R1, bug H43). The other fields unchanged. No
premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_subscribe
    {E EXT L C P T : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C P true T)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_subscribe
      E EXT L C P T self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C P true T)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources.map fun c => { c with subscribe := some true },
        tools := self.tools, state := () } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_subscribe_spec
    self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_subscribe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_subscribe

/-! ## J30: `ServerCapabilitiesBuilder::enable_tasks` (lines 444–453, translation patch 14) -/

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_tasks`** (J30)

`extensions` becomes `Some(m)` where `m` is the previous map (the empty map if `extensions` was
`None`) with the key `"io.modelcontextprotocol/tasks"` set to the empty object: the lookup of that
key in `m` is `{}`, replacing settings already there (R3, bug H44; their drop is not modelled), and
every other lookup is that of the previous map (`None` if there was none). `m` is sorted if the
previous map was, so (on sorted maps, every Rust map) the lookups determine `m`. Every other field
unchanged; the state `S` unchanged (it does not set the `EXTENSIONS` flag, R4, bug H45).

Upstream lines 448–453: `self.extensions.get_or_insert_with(ExtensionCapabilities::new)
.insert(TASKS_EXTENSION_ID.to_string(), JsonObject::new())` (`TASKS_EXTENSION_ID`, `task.rs` line
14). Translated through translation patch 14 (patched lines 452–457): hunk C1 passes the closure
`|| ExtensionCapabilities::new()` (one call of `BTreeMap::new()`, only on `None`, as the function
item), hunk C2 `to_owned` instead of `to_string` (the same `String`); the behaviour is unchanged
(patch 14, "Why the behaviour is unchanged"; as P01/P02 of `prompt.rs` through patch 13). No step
fails (see the file header). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilder.enable_tasks {S : Type}
    (self : ServerCapabilitiesBuilder S) :
    ServerCapabilitiesBuilder.enable_tasks self ⦃ (result : ServerCapabilitiesBuilder S) =>
      result.experimental = self.experimental ∧
      result.logging = self.logging ∧
      result.completions = self.completions ∧
      result.prompts = self.prompts ∧
      result.resources = self.resources ∧
      result.tools = self.tools ∧
      ∃ m, result.extensions = some m ∧
        (∀ k, propertyLookup m k =
          if k = "io.modelcontextprotocol/tasks" then some ⟨[]⟩
          else self.extensions.bind fun old => propertyLookup old k) ∧
        ((∀ old, self.extensions = some old → KeysSorted old) → KeysSorted m) ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilder.enable_tasks_spec self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilder.enable_tasks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilder.enable_tasks

/-! ## J31–J33: `ClientCapabilities::builder`, `build`, `From` (`builder!` lines 289–306, invocation
lines 480–496) -/

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilities::builder`** (J31)

The builder in the all-`false` state with every field `None`:
`<ClientCapabilitiesBuilder>::default()` (`builder!` lines 291–293), the derived `Default` (line
283) of five `Option` fields (line 286) and `PhantomData` (line 287). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilities.builder :
    ClientCapabilities.builder ⦃ (result : ClientCapabilitiesBuilder
        (ClientCapabilitiesBuilderState false false false false false)) =>
      result = {
        experimental := none, extensions := none, roots := none, sampling := none,
        elicitation := none, state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilities.builder_spec

/--
info: 'Theorems.capabilities.ClientCapabilities.builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilities.builder

/-- **Spec theorem for
`<rmcp::model::capabilities::ClientCapabilities as From<ClientCapabilitiesBuilder<S>>>::from`**
(J33)

The five fields of `builder` moved unchanged (`builder.build()`, `builder!` lines 303–305, then
lines 296–300), for every state `S` (line 302). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from {S : Type}
    (builder : ClientCapabilitiesBuilder S) :
    ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from builder ⦃
      (result : ClientCapabilities) =>
      result = {
        experimental := builder.experimental, extensions := builder.extensions,
        roots := builder.roots, sampling := builder.sampling,
        elicitation := builder.elicitation } ⦄ :=
  rmcp.model.capabilities.ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from_spec
    builder

/--
info: 'Theorems.capabilities.ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from

/-! ## J34–J43: `ClientCapabilitiesBuilder::enable_<field>`, `enable_<field>_with` (`builder!` lines
321–357, invocation lines 480–496) -/

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_experimental`**
(J34)

`experimental := Some(ExperimentalCapabilities::default())`, the empty map (`builder!` line 339;
line 482), replacing an existing value (R2; drop not modelled); the other four fields unchanged, the
flag `EXPERIMENTAL` set. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental
    {EXTENSIONS ROOTS SAMPLING ELICITATION : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState false EXTENSIONS ROOTS
      SAMPLING ELICITATION)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental
      EXTENSIONS ROOTS SAMPLING ELICITATION self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState true EXTENSIONS ROOTS
        SAMPLING ELICITATION)) =>
      result = {
        experimental := some ⟨[]⟩, extensions := self.extensions, roots := self.roots,
        sampling := self.sampling, elicitation := self.elicitation, state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_spec
    self

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_experimental_with`** (J35)

`experimental := Some(experimental)` (`builder!` line 352), replacing an existing value (R2; drop
not modelled); the other four fields unchanged, the flag `EXPERIMENTAL` set. No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_with
    {EXTENSIONS ROOTS SAMPLING ELICITATION : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState false EXTENSIONS ROOTS
      SAMPLING ELICITATION))
    (experimental : alloc.collections.btree.map.BTreeMap String
      (serde_json.map.Map String serde_json.value.Value) alloc.alloc.Global) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_with
      EXTENSIONS ROOTS SAMPLING ELICITATION self experimental ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState true EXTENSIONS ROOTS
        SAMPLING ELICITATION)) =>
      result = {
        experimental := some experimental, extensions := self.extensions,
        roots := self.roots, sampling := self.sampling, elicitation := self.elicitation,
        state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_with_spec
    self experimental

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_with

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_extensions`**
(J36)

`extensions := Some(ExtensionCapabilities::default())`, the empty map (`builder!` line 339; line
483), replacing an existing map, including one holding the tasks key set by J44 (R2, R4, bug H45;
drop not modelled); the other four fields unchanged, the flag `EXTENSIONS` set. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions
    {EXPERIMENTAL ROOTS SAMPLING ELICITATION : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL false ROOTS
      SAMPLING ELICITATION)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions
      EXPERIMENTAL ROOTS SAMPLING ELICITATION self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL true ROOTS
        SAMPLING ELICITATION)) =>
      result = {
        experimental := self.experimental, extensions := some ⟨[]⟩, roots := self.roots,
        sampling := self.sampling, elicitation := self.elicitation, state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_spec
    self

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_extensions_with`** (J37)

`extensions := Some(extensions)` (`builder!` line 352), replacing an existing map, including one
holding the tasks key (R2, R4, bug H45; drop not modelled); the other four fields unchanged, the
flag `EXTENSIONS` set. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_with
    {EXPERIMENTAL ROOTS SAMPLING ELICITATION : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL false ROOTS
      SAMPLING ELICITATION))
    (extensions : alloc.collections.btree.map.BTreeMap String
      (serde_json.map.Map String serde_json.value.Value) alloc.alloc.Global) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_with
      EXPERIMENTAL ROOTS SAMPLING ELICITATION self extensions ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL true ROOTS
        SAMPLING ELICITATION)) =>
      result = {
        experimental := self.experimental, extensions := some extensions,
        roots := self.roots, sampling := self.sampling, elicitation := self.elicitation,
        state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_with_spec
    self extensions

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_with

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_roots`**
(J38)

`roots := Some(RootsCapabilities::default())`, i.e. `{ list_changed: None }` (`builder!` line 339;
line 488; derived `Default`, line 67), replacing an existing value (R2); the other four fields
unchanged, the flag `ROOTS` set. Deprecated (lines 484–487), still functional. No premise.
Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots
    {EXPERIMENTAL EXTENSIONS SAMPLING ELICITATION : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS false
      SAMPLING ELICITATION)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots
      EXPERIMENTAL EXTENSIONS SAMPLING ELICITATION self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        true SAMPLING ELICITATION)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := some { list_changed := none }, sampling := self.sampling,
        elicitation := self.elicitation, state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_spec
    self

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_roots_with`**
(J39)

`roots := Some(roots)` (`builder!` line 352), replacing an existing value (R2); the other four
fields unchanged, the flag `ROOTS` set. Deprecated (lines 484–487). No premise. Placement:
top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_with
    {EXPERIMENTAL EXTENSIONS SAMPLING ELICITATION : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS false
      SAMPLING ELICITATION))
    (roots : RootsCapabilities) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_with
      EXPERIMENTAL EXTENSIONS SAMPLING ELICITATION self roots ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        true SAMPLING ELICITATION)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := some roots, sampling := self.sampling, elicitation := self.elicitation,
        state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_with_spec
    self roots

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_with

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_sampling`**
(J40)

`sampling := Some(SamplingCapability::default())`, i.e. `{ tools: None, context: None }` (`builder!`
line 339; line 493; derived `Default`, line 154), replacing an existing value (R2; the drop of its
JSON objects is not modelled); the other four fields unchanged, the flag `SAMPLING` set. Deprecated
(lines 489–492). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling
    {EXPERIMENTAL EXTENSIONS ROOTS ELICITATION : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS ROOTS
      false ELICITATION)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling
      EXPERIMENTAL EXTENSIONS ROOTS ELICITATION self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        ROOTS true ELICITATION)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots, sampling := some { tools := none, context := none },
        elicitation := self.elicitation, state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_spec
    self

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_sampling_with`** (J41)

`sampling := Some(sampling)` (`builder!` line 352), replacing an existing value (R2; drop not
modelled); the other four fields unchanged, the flag `SAMPLING` set. Deprecated (lines 489–492).
No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_with
    {EXPERIMENTAL EXTENSIONS ROOTS ELICITATION : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS ROOTS
      false ELICITATION))
    (sampling : SamplingCapability) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_with
      EXPERIMENTAL EXTENSIONS ROOTS ELICITATION self sampling ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        ROOTS true ELICITATION)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots, sampling := some sampling, elicitation := self.elicitation,
        state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_with_spec
    self sampling

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_with

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_elicitation`**
(J42)

`elicitation := Some(ElicitationCapability::default())`, i.e. `{ form: None, url: None }`
(`builder!` line 339; line 494; derived `Default`, line 120), replacing an existing value (R2); the
other four fields unchanged, the flag `ELICITATION` set. No premise. Placement: top-level, `Specs`.
-/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation
    {EXPERIMENTAL EXTENSIONS ROOTS SAMPLING : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS ROOTS
      SAMPLING false)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation
      EXPERIMENTAL EXTENSIONS ROOTS SAMPLING self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        ROOTS SAMPLING true)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots, sampling := self.sampling,
        elicitation := some { form := none, url := none }, state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_spec
    self

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_elicitation_with`** (J43)

`elicitation := Some(elicitation)` (`builder!` line 352), replacing an existing value (R2); the
other four fields unchanged, the flag `ELICITATION` set. No premise. Placement: top-level, `Specs`.
-/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_with
    {EXPERIMENTAL EXTENSIONS ROOTS SAMPLING : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS ROOTS
      SAMPLING false))
    (elicitation : ElicitationCapability) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_with
      EXPERIMENTAL EXTENSIONS ROOTS SAMPLING self elicitation ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL EXTENSIONS
        ROOTS SAMPLING true)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots, sampling := self.sampling, elicitation := some elicitation,
        state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_with_spec
    self elicitation

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_with

/-! ## J44: `ClientCapabilitiesBuilder::enable_tasks` (lines 498–508, translation patch 14) -/

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_tasks`** (J44)

As J30: `extensions` becomes `Some(m)` where `m` is the previous map (the empty map if
`extensions` was `None`) with the key `"io.modelcontextprotocol/tasks"` set to the empty object
(replacing settings already there, R3, bug H44; their drop is not modelled), every other lookup that
of the previous map, `m` sorted if the previous map was; every other field and the state `S`
unchanged (R4, bug H45).

Upstream lines 502–507 (the same body as J30); translated through hunks C1 and C2 of translation
patch 14 (patched lines 510–515), behaviour unchanged (patch 14, "Why the behaviour is
unchanged"). No step fails. No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilder.enable_tasks {S : Type}
    (self : ClientCapabilitiesBuilder S) :
    ClientCapabilitiesBuilder.enable_tasks self ⦃ (result : ClientCapabilitiesBuilder S) =>
      result.experimental = self.experimental ∧
      result.roots = self.roots ∧
      result.sampling = self.sampling ∧
      result.elicitation = self.elicitation ∧
      ∃ m, result.extensions = some m ∧
        (∀ k, propertyLookup m k =
          if k = "io.modelcontextprotocol/tasks" then some ⟨[]⟩
          else self.extensions.bind fun old => propertyLookup old k) ∧
        ((∀ old, self.extensions = some old → KeysSorted old) → KeysSorted m) ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilder.enable_tasks_spec self

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilder.enable_tasks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilder.enable_tasks

/-! ## J45–J47: sub-capability setters of `ClientCapabilitiesBuilder` (lines 510–553) -/

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_roots_list_changed`** (J45)

On `roots = Some(c)`: `roots := Some(RootsCapabilities { list_changed: Some(true) })` (line 520,
patched 528; the only field, line 73). On `roots = None`: nothing changes (lines 519–522; R1, bug
H43). The other fields unchanged. Deprecated (lines 514–517). No premise. Placement: top-level,
`Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTTrueSEL.enable_roots_list_changed
    {E EXT S EL : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT true S EL)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTTrueSEL.enable_roots_list_changed
      E EXT S EL self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT true S EL)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots.map fun _ => { list_changed := some true },
        sampling := self.sampling, elicitation := self.elicitation, state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTTrueSEL.enable_roots_list_changed_spec
    self

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTTrueSEL.enable_roots_list_changed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTTrueSEL.enable_roots_list_changed

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_sampling_tools`** (J46)

On `sampling = Some(c)`: `tools := Some(JsonObject::default())`, the empty object, in `c`
(replacing an existing object, its drop not modelled), `context` kept (line 537, patched 545). On
`sampling = None`: nothing changes (lines 536–539; R1, bug H43). The other fields unchanged.
Deprecated (lines 531–534). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_tools
    {E EXT R EL : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT R true EL)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_tools
      E EXT R EL self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT R true EL)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots,
        sampling := self.sampling.map fun c => { c with tools := some ⟨[]⟩ },
        elicitation := self.elicitation, state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_tools_spec
    self

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_tools' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_tools

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_sampling_context`** (J47)

On `sampling = Some(c)`: `context := Some(JsonObject::default())`, the empty object, in `c`
(replacing an existing object, its drop not modelled), `tools` kept (line 549, patched 557). On
`sampling = None`: nothing changes (lines 548–551; R1, bug H43). The other fields unchanged.
Deprecated (lines 543–546). No premise. Placement: top-level, `Specs`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_context
    {E EXT R EL : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT R true EL)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_context
      E EXT R EL self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT R true EL)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots,
        sampling := self.sampling.map fun c => { c with context := some ⟨[]⟩ },
        elicitation := self.elicitation, state := () } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_context_spec
    self

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_context

end rmcp.model.capabilities
