/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Model.Capabilities

@[expose] public section

/-!
# Internal spec file for `capabilities.rs` (the intermediate `build` and the compositions)

The public API of `capabilities.rs` that `formal/specs/` states is its **top-level** public
functions only: those that no other verified function calls
(`formal/specs/Specs/Model/Capabilities.lean`). J10 `ServerCapabilitiesBuilder::build` is called by
J11 (the `From` impl, `builder!` line 304) and J32 `ClientCapabilitiesBuilder::build` by J33, so
they are **intermediate public functions**; this file holds their spec theorems and the 12
compositions, all of which mention `build`.

| ID | Function | Statement | Guarantee | Premises | Class |
|---|---|---|---|---|---|
| J10 | `ServerCapabilitiesBuilder::build` | `ServerCapabilitiesBuilder.build_spec` | the seven fields moved (R1, bug H43) | none | intermediate |
| J32 | `ClientCapabilitiesBuilder::build` | `ClientCapabilitiesBuilder.build_spec` | the five fields moved (R1, bug H43) | none | intermediate |
| J11 = J10 | `From::from(b)` vs `b.build()` | `ServerCapabilities.from_eq_build` | the same `Result` | none | internal composition |
| J33 = J32 | idem, client | `ClientCapabilities.from_eq_build` | the same `Result` | none | internal composition |
| J10 ∘ J09 | `ServerCapabilities::builder().build()` | `ServerCapabilities.builder_build` | `ok` of every field `None` | none | internal composition |
| J32 ∘ J31 | `ClientCapabilities::builder().build()` | `ClientCapabilities.builder_build` | idem | none | internal composition |
| doc example | server doc example (lines 212–218) | `ServerCapabilities.builder_doc_example` | `ok` of the expected struct | none | internal composition |
| doc example | client doc example (lines 171–173) | `ClientCapabilities.builder_doc_example` | `ok` of the expected struct | none | internal composition |
| J08 ∘ J10 ∘ J30 | `b.enable_tasks().build().supports_tasks()` | `ServerCapabilitiesBuilder.enable_tasks_build_supports_tasks` | `true` | sorted map, keys fit | internal composition |
| J07 ∘ J32 ∘ J44 | idem, client | `ClientCapabilitiesBuilder.enable_tasks_build_supports_tasks` | `true` | sorted map, keys fit | internal composition |
| J08 ∘ J10 ∘ J30 ∘ J09 | `builder().enable_tasks().build().supports_tasks()` | `ServerCapabilities.builder_enable_tasks_supports_tasks` | `ok true` | none | internal composition |
| J07 ∘ J32 ∘ J44 ∘ J31 | idem, client | `ClientCapabilities.builder_enable_tasks_supports_tasks` | `ok true` | none | internal composition |
| J08 ∘ J10 ∘ J14 ∘ J30 ∘ J09 | `builder().enable_tasks().enable_extensions().build().supports_tasks()` | `ServerCapabilities.builder_enable_tasks_enable_extensions_supports_tasks` | `ok false` (R4, bug H45) | none | internal composition |
| J07 ∘ J32 ∘ J36 ∘ J44 ∘ J31 | idem, client | `ClientCapabilities.builder_enable_tasks_enable_extensions_supports_tasks` | `ok false` (R4, bug H45) | none | internal composition |

Their text, IDs, proofs and sign-off (spec owner, 2026-12-01, decision JS1) are those of the
signed-off statements; only their place differs. The premise keys, the external models, the
exceptions not covered, the bugs and recorded behaviours, the Rust tests, the translated
configuration, line citations and linkage are as stated in
`formal/specs/Specs/Model/Capabilities.lean` ("Premises", "External models used", "Not covered",
"Bugs and recorded behaviours (decision JS2)", "Rust tests", "Line citations", "Provenance"). J10
and J32 are translated from the unmodified source (`ORIGINAL`); the compositions with J30, J44 go
through translation patch 14.

## Provenance

*Proofs.* Each statement is restated as the theorem `Theorems.capabilities.<Statement>` (`build`
for `build_spec`), proved by `rmcp.model.capabilities.<Statement>` in
`formal/proofs/Proofs/Model/Capabilities.lean`, and followed by the assumptions its proof depends
on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace of the
draft (`theorem _root_.Theorems.…`), so that the statement text is unchanged.
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs.ElicitationSchema (KeysSorted propertyLookup propertyNames)
open Defs.Skill (UsizeFits)

namespace rmcp.model.capabilities

/-! ## J09–J11: `ServerCapabilities::builder`, `build`, `From` (`builder!` lines 289–306, invocation
lines 385–399) -/

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::build`** (J10)

The seven fields moved unchanged into `ServerCapabilities` (`builder!` lines 296–300), for every
state `S` (line 295): the state is not checked (R1, bug H43). No premise. Placement: called by J11
(`builder!` line 304), intermediate, `Internal`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilder.build {S : Type} (self : ServerCapabilitiesBuilder S) :
    ServerCapabilitiesBuilder.build self ⦃ (result : ServerCapabilities) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources, tools := self.tools } ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilder.build_spec self

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilder.build' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilder.build

/-! ## J31–J33: `ClientCapabilities::builder`, `build`, `From` (`builder!` lines 289–306, invocation
lines 480–496) -/

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::build`** (J32)

The five fields moved unchanged into `ClientCapabilities` (`builder!` lines 296–300), for every
state `S` (line 295): the state is not checked (R1, bug H43). No premise. Placement: called by J33
(`builder!` line 304), intermediate, `Internal`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilder.build {S : Type} (self : ClientCapabilitiesBuilder S) :
    ClientCapabilitiesBuilder.build self ⦃ (result : ClientCapabilities) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots, sampling := self.sampling, elicitation := self.elicitation } ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilder.build_spec self

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilder.build' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilder.build

/-! ## Compositions (all mention `build`, J10 or J32: `Internal`) -/

/-- **J11 = J10**: `ServerCapabilities::from(builder)` and `builder.build()` are the same `Result`
(`builder!` lines 303–305), for every state `S`. No premise. Placement: mentions the intermediate
J10, `Internal`. -/
theorem _root_.Theorems.capabilities.ServerCapabilities.from_eq_build {S : Type} (builder : ServerCapabilitiesBuilder S) :
    ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from builder =
      ServerCapabilitiesBuilder.build builder :=
  rmcp.model.capabilities.ServerCapabilities.from_eq_build builder

/--
info: 'Theorems.capabilities.ServerCapabilities.from_eq_build' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilities.from_eq_build

/-- **J33 = J32**: `ClientCapabilities::from(builder)` and `builder.build()` are the same `Result`
(`builder!` lines 303–305), for every state `S`. No premise. Placement: mentions the intermediate
J32, `Internal`. -/
theorem _root_.Theorems.capabilities.ClientCapabilities.from_eq_build {S : Type} (builder : ClientCapabilitiesBuilder S) :
    ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from builder =
      ClientCapabilitiesBuilder.build builder :=
  rmcp.model.capabilities.ClientCapabilities.from_eq_build builder

/--
info: 'Theorems.capabilities.ClientCapabilities.from_eq_build' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilities.from_eq_build

/-- **J10 after J09**: `ServerCapabilities::builder().build()` is `ok` of the capabilities with
every field `None` (`builder!` lines 291–300; the value of the derived `Default`, line 220). No
premise. Placement: mentions J10, `Internal`. -/
theorem _root_.Theorems.capabilities.ServerCapabilities.builder_build :
    (do
      let b ← ServerCapabilities.builder
      ServerCapabilitiesBuilder.build b) =
      ok {
        experimental := none, extensions := none, logging := none, completions := none,
        prompts := none, resources := none, tools := none } :=
  rmcp.model.capabilities.ServerCapabilities.builder_build

/--
info: 'Theorems.capabilities.ServerCapabilities.builder_build' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilities.builder_build

/-- **J32 after J31**: `ClientCapabilities::builder().build()` is `ok` of the capabilities with
every field `None` (`builder!` lines 291–300; the value of the derived `Default`, line 175). No
premise. Placement: mentions J32, `Internal`. -/
theorem _root_.Theorems.capabilities.ClientCapabilities.builder_build :
    (do
      let b ← ClientCapabilities.builder
      ClientCapabilitiesBuilder.build b) =
      ok {
        experimental := none, extensions := none, roots := none, sampling := none,
        elicitation := none } :=
  rmcp.model.capabilities.ClientCapabilities.builder_build

/--
info: 'Theorems.capabilities.ClientCapabilities.builder_build' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilities.builder_build

/-- **The server doc example** (lines 212–218): `ServerCapabilities::builder()
.enable_experimental().enable_prompts().enable_resources().enable_tools()
.enable_tool_list_changed().build()` (J09, J12, J20, J22, J24, J26, J10) is `ok` of the
capabilities with the empty `experimental` map, `prompts` and `resources` with every flag `None`,
`tools` with `list_changed: Some(true)`, and `extensions`, `logging`, `completions` `None`. No
premise. Placement: mentions J10, `Internal`. -/
theorem _root_.Theorems.capabilities.ServerCapabilities.builder_doc_example :
    (do
      let b ← ServerCapabilities.builder
      let b ← @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental
        false false false false false false b
      let b ← @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts
        true false false false false false b
      let b ← @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources
        true false false false true false b
      let b ← @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools
        true false false false true true b
      let b ← @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed
        true false false false true true b
      ServerCapabilitiesBuilder.build b) =
      ok {
        experimental := some ⟨[]⟩, extensions := none, logging := none, completions := none,
        prompts := some { list_changed := none },
        resources := some { subscribe := none, list_changed := none },
        tools := some { list_changed := some true } } :=
  rmcp.model.capabilities.ServerCapabilities.builder_doc_example

/--
info: 'Theorems.capabilities.ServerCapabilities.builder_doc_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilities.builder_doc_example

/-- **The client doc example** (lines 171–173): `ClientCapabilities::builder()
.enable_experimental().build()` (J31, J34, J32) is `ok` of the capabilities with the empty
`experimental` map and every other field `None`. No premise. Placement: mentions J32,
`Internal`. -/
theorem _root_.Theorems.capabilities.ClientCapabilities.builder_doc_example :
    (do
      let b ← ClientCapabilities.builder
      let b ← @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental
        false false false false b
      ClientCapabilitiesBuilder.build b) =
      ok {
        experimental := some ⟨[]⟩, extensions := none, roots := none, sampling := none,
        elicitation := none } :=
  rmcp.model.capabilities.ClientCapabilities.builder_doc_example

/--
info: 'Theorems.capabilities.ClientCapabilities.builder_doc_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilities.builder_doc_example

/-- **J08 after J10 after J30, any builder**: for every builder whose `extensions` map, if any, is
sorted with keys that fit (the premise of J08), `b.enable_tasks().build().supports_tasks()`
succeeds with `true` (lines 448–453, 296–300, 250–252), whatever the state and the other fields.

Premise: sorted map, keys fit (`h_extensions`, on `self.extensions`). Placement: mentions J10,
`Internal`. -/
theorem _root_.Theorems.capabilities.ServerCapabilitiesBuilder.enable_tasks_build_supports_tasks {S : Type}
    (self : ServerCapabilitiesBuilder S)
    (h_extensions : ∀ m, self.extensions = some m →
      KeysSorted m ∧ ∀ k ∈ propertyNames m, UsizeFits k) :
    (do
      let b ← ServerCapabilitiesBuilder.enable_tasks self
      let c ← ServerCapabilitiesBuilder.build b
      ServerCapabilities.supports_tasks c) ⦃ (result : Bool) =>
      result = true ⦄ :=
  rmcp.model.capabilities.ServerCapabilitiesBuilder.enable_tasks_build_supports_tasks
    self h_extensions

/--
info: 'Theorems.capabilities.ServerCapabilitiesBuilder.enable_tasks_build_supports_tasks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilitiesBuilder.enable_tasks_build_supports_tasks

/-- **J07 after J32 after J44, any builder**: for every builder whose `extensions` map, if any, is
sorted with keys that fit, `b.enable_tasks().build().supports_tasks()` succeeds with `true` (lines
502–507, 296–300, 202–204).

Premise: sorted map, keys fit (`h_extensions`). Placement: mentions J32, `Internal`. -/
theorem _root_.Theorems.capabilities.ClientCapabilitiesBuilder.enable_tasks_build_supports_tasks {S : Type}
    (self : ClientCapabilitiesBuilder S)
    (h_extensions : ∀ m, self.extensions = some m →
      KeysSorted m ∧ ∀ k ∈ propertyNames m, UsizeFits k) :
    (do
      let b ← ClientCapabilitiesBuilder.enable_tasks self
      let c ← ClientCapabilitiesBuilder.build b
      ClientCapabilities.supports_tasks c) ⦃ (result : Bool) =>
      result = true ⦄ :=
  rmcp.model.capabilities.ClientCapabilitiesBuilder.enable_tasks_build_supports_tasks
    self h_extensions

/--
info: 'Theorems.capabilities.ClientCapabilitiesBuilder.enable_tasks_build_supports_tasks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilitiesBuilder.enable_tasks_build_supports_tasks

/-- **J08 after J10 after J30 after J09**: `ServerCapabilities::builder().enable_tasks().build()
.supports_tasks()` is `ok true` (lines 448–453, 250–252; upstream test
`test_tasks_extension_capability`). No premise (the map is built by the closure of hunk C1, so the
premise of J08 holds). Placement: mentions J10, `Internal`. -/
theorem _root_.Theorems.capabilities.ServerCapabilities.builder_enable_tasks_supports_tasks :
    (do
      let b ← ServerCapabilities.builder
      let b ← ServerCapabilitiesBuilder.enable_tasks b
      let c ← ServerCapabilitiesBuilder.build b
      ServerCapabilities.supports_tasks c) = ok true :=
  rmcp.model.capabilities.ServerCapabilities.builder_enable_tasks_supports_tasks

/--
info: 'Theorems.capabilities.ServerCapabilities.builder_enable_tasks_supports_tasks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilities.builder_enable_tasks_supports_tasks

/-- **J07 after J32 after J44 after J31**: `ClientCapabilities::builder().enable_tasks().build()
.supports_tasks()` is `ok true` (lines 502–507, 202–204; upstream test
`test_tasks_extension_capability`). No premise. Placement: mentions J32, `Internal`. -/
theorem _root_.Theorems.capabilities.ClientCapabilities.builder_enable_tasks_supports_tasks :
    (do
      let b ← ClientCapabilities.builder
      let b ← ClientCapabilitiesBuilder.enable_tasks b
      let c ← ClientCapabilitiesBuilder.build b
      ClientCapabilities.supports_tasks c) = ok true :=
  rmcp.model.capabilities.ClientCapabilities.builder_enable_tasks_supports_tasks

/--
info: 'Theorems.capabilities.ClientCapabilities.builder_enable_tasks_supports_tasks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilities.builder_enable_tasks_supports_tasks

/-- **R4, bug H45, server**:
`ServerCapabilities::builder().enable_tasks().enable_extensions().build() .supports_tasks()` is `ok
false`: `enable_tasks` leaves the `EXTENSIONS` flag `false` (lines
445–453), so `enable_extensions` is still callable and replaces the map holding the tasks key by
the empty map (`builder!` line 339). No premise. Placement: mentions J10, `Internal`.

The `enable_extensions_with(m)` case (`builder!` lines 345–356, `Some(m)`) follows from J09, J30,
J15, J10 and J08 (`builder().enable_tasks().enable_extensions_with(m).build().supports_tasks()`):
`supports_tasks` is then `true` exactly when `m` has the tasks key (for a sorted `m` whose keys
fit). In the other order, `enable_extensions*` then `enable_tasks`, the result is `true` (for a
sorted map whose keys fit; the general composition
`ServerCapabilitiesBuilder.enable_tasks_build_supports_tasks`). -/
theorem _root_.Theorems.capabilities.ServerCapabilities.builder_enable_tasks_enable_extensions_supports_tasks :
    (do
      let b ← ServerCapabilities.builder
      let b ← ServerCapabilitiesBuilder.enable_tasks b
      let b ← @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions
        false false false false false false b
      let c ← ServerCapabilitiesBuilder.build b
      ServerCapabilities.supports_tasks c) = ok false :=
  rmcp.model.capabilities.ServerCapabilities.builder_enable_tasks_enable_extensions_supports_tasks

/--
info: 'Theorems.capabilities.ServerCapabilities.builder_enable_tasks_enable_extensions_supports_tasks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ServerCapabilities.builder_enable_tasks_enable_extensions_supports_tasks

/-- **R4, bug H45, client**:
`ClientCapabilities::builder().enable_tasks().enable_extensions().build() .supports_tasks()` is `ok
false` (lines 499–507; `builder!` line 339). No premise. Placement: mentions
J32, `Internal`.

The `enable_extensions_with(m)` case (`builder!` lines 345–356) follows from J31, J44, J37, J32 and
J07 (`builder().enable_tasks().enable_extensions_with(m).build().supports_tasks()`):
`supports_tasks` is then `true` exactly when `m` has the tasks key (for a sorted `m` whose keys
fit). In the other order, `enable_extensions*` then `enable_tasks`, the result is `true` (for a
sorted map whose keys fit; the general composition
`ClientCapabilitiesBuilder.enable_tasks_build_supports_tasks`). -/
theorem _root_.Theorems.capabilities.ClientCapabilities.builder_enable_tasks_enable_extensions_supports_tasks :
    (do
      let b ← ClientCapabilities.builder
      let b ← ClientCapabilitiesBuilder.enable_tasks b
      let b ← @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions
        false false false false b
      let c ← ClientCapabilitiesBuilder.build b
      ClientCapabilities.supports_tasks c) = ok false :=
  rmcp.model.capabilities.ClientCapabilities.builder_enable_tasks_enable_extensions_supports_tasks

/--
info: 'Theorems.capabilities.ClientCapabilities.builder_enable_tasks_enable_extensions_supports_tasks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.capabilities.ClientCapabilities.builder_enable_tasks_enable_extensions_supports_tasks

end rmcp.model.capabilities
