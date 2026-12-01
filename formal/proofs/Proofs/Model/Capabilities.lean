/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.ElicitationSchema
public import Defs.Skill
public import Proofs.External.ElicitationSchema
public import Proofs.External.String
public import Proofs.External.WP
public import Proofs.Model.Skill.Verify
public import Proofs.Model.ElicitationSchema.Common

@[expose] public section

/-!
# Spec theorems for the capability builders of `capabilities.rs` (J01–J47)

The elicitation capability constructors and setters (J01–J06), `supports_tasks` of both
capability types (J07, J08), the `ServerCapabilities` builder (J09–J30) and the
`ClientCapabilities` builder (J31–J47), with 12 compositions. Statements as signed off on
2026-12-01 (decision JS1); the 45 top-level ones are restated in
`formal/specs/Specs/Model/Capabilities.lean`, the 14 that mention the intermediate J10, J32
`build` in `formal/proofs/Proofs/Internal/Model/Capabilities.lean`.

Proved by unfolding the translated bodies with `simp` and the external models (the derived
`Default` impls, `Option::as_mut`); the sub-capability setters J26–J29, J45–J47 by a case split on
the field. J07 and J08 by a case on `extensions` and `btreeContains_str_eq`: on entries sorted by
key (`KeysSorted` as `SortedByKey`, `Proofs.Model.ElicitationSchema.keysSorted_iff_sortedByKey`)
whose keys fit in a `usize` (`deref_spec`), the `contains_key` model with `Borrow<str>` and
`Ord for str` returns the membership of the key. J30 and J44 by an equation of `enable_tasks`
(the `to_owned` of the irreducible global `TASKS_EXTENSION_ID`, `to_owned_tasksExtensionId`, and
`BTreeMap::insert` as `ExtModel.mapInsert`, `insert_string_eq`) and `insert_tasks_props` (the
lookups by `Proofs.Model.Skill.map_snd_find?_mapInsert`, sortedness by
`Proofs.External.Skill.sortedByKey_mapInsert`). The compositions chain the spec theorems with
`Proofs.External.WP.exists_ok_of_spec`; the general `enable_tasks_build_supports_tasks` rebuilds
the premise of J07/J08 from the lookups of J30/J44 (`mem_propertyNames_iff`, `usizeFits_tasks`).

Source: "crates/rmcp/src/model/capabilities.rs", lines 82–147, 198–253 and 275–553 at upstream
`7caec76`; J30 and J44 through translation patch 14 (hunks C1, C2), the other targets from the
unmodified source (`ORIGINAL`). The per-function lines in the theorem docstrings are upstream lines.
Bugs H43, H44, H45 (all of low severity) and the recorded behaviours R2, R5 (decision JS2): see
`formal/specs/Specs/Model/Capabilities.lean`, "Bugs and recorded behaviours (decision JS2)".
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs.ElicitationSchema (KeysSorted propertyLookup propertyNames)
open Defs.Skill (UsizeFits)

namespace Proofs.Model.Capabilities

open ExtModel Proofs.External.Utf8 Proofs.External.Skill Proofs.External.ElicitationSchema
open Defs.ElicitationSchema

/-- The tasks key, as the `String` of the translated global `TASKS_EXTENSION_ID`. -/
theorem tasksExtensionId_val :
    rmcp.model.task.TASKS_EXTENSION_ID.val = utf8 "io.modelcontextprotocol/tasks" := by
  unfold rmcp.model.task.TASKS_EXTENSION_ID
  exact toStr_val _ _

/-- `str::to_owned` of `TASKS_EXTENSION_ID` is the tasks key. -/
theorem to_owned_tasksExtensionId :
    _root_.Str.Insts.AllocBorrowToOwnedString.to_owned rmcp.model.task.TASKS_EXTENSION_ID =
      ok "io.modelcontextprotocol/tasks" := by
  unfold rmcp.model.task.TASKS_EXTENSION_ID
  exact to_owned_toStr _ _

/-- The tasks key fits in a `usize`. -/
theorem usizeFits_tasks : Defs.Skill.UsizeFits "io.modelcontextprotocol/tasks" := by
  unfold Defs.Skill.UsizeFits
  have h : ("io.modelcontextprotocol/tasks").utf8ByteSize = 29 := by decide
  rw [h]
  simp only [Usize.max, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- The `BTreeMap::contains_key` model with `Borrow<str>` for `String` and `Ord for str`: on
sorted entries whose keys fit in a `usize`, `ok` of the membership of the key. -/
theorem btreeContains_str_eq {V : Type} (q : Str) (s : String) (hq : q.val = utf8 s) :
    ∀ l : List (String × V), SortedByKey l → (∀ e ∈ l, e.1.utf8ByteSize ≤ Usize.max) →
      btreeContains rmcp.alloc.string.String.Insts.CoreBorrowBorrowStr rmcp.Str.Insts.CoreCmpOrd
        q l = ok (decide (s ∈ l.map Prod.fst))
  | [], _, _ => rfl
  | (k, v) :: rest, hs, hfit => by
    unfold SortedByKey at hs
    rw [List.pairwise_cons] at hs
    obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec
      (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec k
        (hfit (k, v) List.mem_cons_self))
    have hstep : btreeContains rmcp.alloc.string.String.Insts.CoreBorrowBorrowStr
        rmcp.Str.Insts.CoreCmpOrd q ((k, v) :: rest) =
        match bytesCmp (utf8 s) (utf8 k) with
        | .lt => ok false
        | .eq => ok true
        | .gt => btreeContains rmcp.alloc.string.String.Insts.CoreBorrowBorrowStr
            rmcp.Str.Insts.CoreCmpOrd q rest := by
      rw [btreeContains]
      have hb : (rmcp.alloc.string.String.Insts.CoreBorrowBorrowStr).borrow k = ok r := hr
      have hc : ∀ x : Str, (rmcp.Str.Insts.CoreCmpOrd).cmp q x = ok (bytesCmp q.val x.val) :=
        fun _ => rfl
      rw [hb, bind_ok, hc, bind_ok, hq, hrv]
      rfl
    rw [hstep]
    simp only [List.map_cons, List.mem_cons]
    cases hc : bytesCmp (utf8 s) (utf8 k) with
    | lt =>
      rw [bytesCmp_eq_lt_iff] at hc
      simp only [ok.injEq, Bool.false_eq, decide_eq_false_iff_not, not_or]
      refine ⟨fun he => ?_, fun hm => ?_⟩
      · rw [he, bytesLt_self] at hc; exact Bool.false_ne_true hc
      · obtain ⟨e, he, hes⟩ := List.mem_map.1 hm
        have := bytesLt_trans hc (hs.1 e he)
        rw [hes, bytesLt_self] at this; exact Bool.false_ne_true this
    | eq =>
      rw [bytesCmp_utf8_eq_eq_iff] at hc
      simp [hc]
    | gt =>
      have hne : s ≠ k := by
        rintro rfl; rw [(bytesCmp_eq_eq_iff _ _).2 rfl] at hc; exact absurd hc (by decide)
      rw [btreeContains_str_eq q s hq rest hs.2
        (fun e he => hfit e (List.mem_cons_of_mem _ he))]
      simp [hne]

/-- A key is a property name exactly when its lookup is `some`. -/
theorem mem_propertyNames_iff {V A : Type} (m : alloc.collections.btree.map.BTreeMap String V A)
    (k : String) : k ∈ propertyNames m ↔ (propertyLookup m k).isSome := by
  unfold propertyNames propertyLookup
  simp only [Option.isSome_map, List.find?_isSome, beq_iff_eq, List.mem_map]

/-- The extensions map after the insertion of the tasks key: lookups and sortedness. -/
theorem insert_tasks_props
    (old : alloc.collections.btree.map.BTreeMap String
      (serde_json.map.Map String serde_json.value.Value) alloc.alloc.Global) :
    (∀ k, propertyLookup
        ({ entries := (mapInsert "io.modelcontextprotocol/tasks" ⟨[]⟩ old.entries).2 } :
          alloc.collections.btree.map.BTreeMap String
            (serde_json.map.Map String serde_json.value.Value) alloc.alloc.Global) k =
        if k = "io.modelcontextprotocol/tasks" then some ⟨[]⟩ else propertyLookup old k) ∧
      (KeysSorted old →
        KeysSorted ({ entries := (mapInsert "io.modelcontextprotocol/tasks" ⟨[]⟩
          old.entries).2 } : alloc.collections.btree.map.BTreeMap String
            (serde_json.map.Map String serde_json.value.Value) alloc.alloc.Global)) := by
  refine ⟨fun k => ?_, fun h => ?_⟩
  · exact Proofs.Model.Skill.map_snd_find?_mapInsert _ _ k old.entries
  · rw [Proofs.Model.ElicitationSchema.keysSorted_iff_sortedByKey] at h ⊢
    exact sortedByKey_mapInsert _ _ _ h

end Proofs.Model.Capabilities

namespace rmcp.model.capabilities

/-! ## J01–J06: elicitation capabilities (lines 94–147) -/

/-- **Spec theorem for `rmcp::model::capabilities::FormElicitationCapability::new`** (J01)

Exactly `FormElicitationCapability { schema_validation: None }`: `Self::default()` (lines 95–97),
the derived `Default` (line 82) of the one field `schema_validation: Option<bool>` (line 91). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem FormElicitationCapability.new_spec :
    FormElicitationCapability.new ⦃ (result : FormElicitationCapability) =>
      result = { schema_validation := none } ⦄ := by
  simp [FormElicitationCapability.new,
      model.capabilities.FormElicitationCapability.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::FormElicitationCapability::with_schema_validation`** (J02)

Exactly `{ schema_validation: Some(enabled) }` (line 100), whatever `self.schema_validation` was
(replaced; `Some(false)` for `enabled = false`, not `None`). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem FormElicitationCapability.with_schema_validation_spec
    (self : FormElicitationCapability) (enabled : Bool) :
    FormElicitationCapability.with_schema_validation self enabled ⦃
      (result : FormElicitationCapability) =>
      result = { schema_validation := some enabled } ⦄ := by
  simp [FormElicitationCapability.with_schema_validation, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::UrlElicitationCapability::new`** (J03)

The unit value: `Self::default()` (lines 112–114) of the field-less struct (line 109). No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem UrlElicitationCapability.new_spec :
    UrlElicitationCapability.new ⦃ (result : UrlElicitationCapability) =>
      result = () ⦄ := by
  simp [UrlElicitationCapability.new,
      model.capabilities.UrlElicitationCapability.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ElicitationCapability::new`** (J04)

Exactly `ElicitationCapability { form: None, url: None }`: `Self::default()` (lines 134–136), the
derived `Default` (line 120) of the fields `form`, `url` (lines 127, 130). Neither mode is declared.
No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ElicitationCapability.new_spec :
    ElicitationCapability.new ⦃ (result : ElicitationCapability) =>
      result = { form := none, url := none } ⦄ := by
  simp [ElicitationCapability.new,
      model.capabilities.ElicitationCapability.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ElicitationCapability::with_form`** (J05)

`form := Some(form)` (line 139), replacing an existing form; `url` unchanged. No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem ElicitationCapability.with_form_spec (self : ElicitationCapability)
    (form : FormElicitationCapability) :
    ElicitationCapability.with_form self form ⦃ (result : ElicitationCapability) =>
      result = { form := some form, url := self.url } ⦄ := by
  simp [ElicitationCapability.with_form, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ElicitationCapability::with_url`** (J06)

`url := Some(url)` (line 144), replacing an existing url capability; `form` unchanged. No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem ElicitationCapability.with_url_spec (self : ElicitationCapability)
    (url : UrlElicitationCapability) :
    ElicitationCapability.with_url self url ⦃ (result : ElicitationCapability) =>
      result = { form := self.form, url := some url } ⦄ := by
  simp [ElicitationCapability.with_url, WP.spec_ok]

/-! ## J07, J08: `supports_tasks` (lines 198–206, 246–253) -/

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilities::supports_tasks`** (J07)

`true` exactly when `extensions` is `Some(m)` and `m` has the key `"io.modelcontextprotocol/tasks"`
(`self.extensions.as_ref().is_some_and(|e| e.contains_key(TASKS_EXTENSION_ID))`, lines 202–204;
`TASKS_EXTENSION_ID`, `task.rs` line 14), whatever the settings stored under it; `experimental` is
not read (R5).

Premise: sorted map, keys fit (`h_extensions`; on `Some(m)` only, the conditions of the
`contains_key` model, decision JD2). Placement: top-level, `Specs`. -/
@[step]
theorem ClientCapabilities.supports_tasks_spec (self : ClientCapabilities)
    (h_extensions : ∀ m, self.extensions = some m →
      KeysSorted m ∧ ∀ k ∈ propertyNames m, UsizeFits k) :
    ClientCapabilities.supports_tasks self ⦃ (result : Bool) =>
      (result = true ↔ ∃ m, self.extensions = some m ∧
        "io.modelcontextprotocol/tasks" ∈ propertyNames m) ⦄ := by
  unfold ClientCapabilities.supports_tasks
  simp only [core.option.Option.as_ref, bind_ok]
  cases h : self.extensions with
  | none =>
    rw [core.option.Option.is_some_and_none]
    simp [WP.spec_ok]
  | some m =>
    obtain ⟨hs, hfit⟩ := h_extensions m h
    rw [core.option.Option.is_some_and_some]
    simp only [ClientCapabilities.supports_tasks.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BTreeMapStringMapStringValueGlobalBool.call_once,
      alloc.collections.btree.map.BTreeMap.contains_key]
    rw [Proofs.Model.Capabilities.btreeContains_str_eq _ _
      Proofs.Model.Capabilities.tasksExtensionId_val _
      ((Proofs.Model.ElicitationSchema.keysSorted_iff_sortedByKey m).1 hs)
      (fun e he => hfit e.1 (List.mem_map_of_mem he))]
    simp [WP.spec_ok, propertyNames]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilities::supports_tasks`** (J08)

`true` exactly when `extensions` is `Some(m)` and `m` has the key `"io.modelcontextprotocol/tasks"`
(lines 250–252, the same body as J07), whatever the settings stored under it; `experimental` is not
read (R5).

Premise: sorted map, keys fit (`h_extensions`, as J07). Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilities.supports_tasks_spec (self : ServerCapabilities)
    (h_extensions : ∀ m, self.extensions = some m →
      KeysSorted m ∧ ∀ k ∈ propertyNames m, UsizeFits k) :
    ServerCapabilities.supports_tasks self ⦃ (result : Bool) =>
      (result = true ↔ ∃ m, self.extensions = some m ∧
        "io.modelcontextprotocol/tasks" ∈ propertyNames m) ⦄ := by
  unfold ServerCapabilities.supports_tasks
  simp only [core.option.Option.as_ref, bind_ok]
  cases h : self.extensions with
  | none =>
    rw [core.option.Option.is_some_and_none]
    simp [WP.spec_ok]
  | some m =>
    obtain ⟨hs, hfit⟩ := h_extensions m h
    rw [core.option.Option.is_some_and_some]
    simp only [ServerCapabilities.supports_tasks.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BTreeMapStringMapStringValueGlobalBool.call_once,
      alloc.collections.btree.map.BTreeMap.contains_key]
    rw [Proofs.Model.Capabilities.btreeContains_str_eq _ _
      Proofs.Model.Capabilities.tasksExtensionId_val _
      ((Proofs.Model.ElicitationSchema.keysSorted_iff_sortedByKey m).1 hs)
      (fun e he => hfit e.1 (List.mem_map_of_mem he))]
    simp [WP.spec_ok, propertyNames]

/-! ## J09–J11: `ServerCapabilities::builder`, `build`, `From` (`builder!` lines 289–306, invocation
lines 385–399) -/

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilities::builder`** (J09)

The builder in the all-`false` state with every field `None`:
`<ServerCapabilitiesBuilder>::default()` (`builder!` lines 291–293), the derived `Default` (line
283) of seven `Option` fields (line 286) and `PhantomData` (line 287). No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem ServerCapabilities.builder_spec :
    ServerCapabilities.builder ⦃ (result : ServerCapabilitiesBuilder
        (ServerCapabilitiesBuilderState false false false false false false false)) =>
      result = {
        experimental := none, extensions := none, logging := none,
        completions := none, prompts := none, resources := none, tools := none,
        state := () } ⦄ := by
  simp [ServerCapabilities.builder,
      model.capabilities.ServerCapabilitiesBuilder.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default,
      core.marker.PhantomData.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::build`** (J10)

The seven fields moved unchanged into `ServerCapabilities` (`builder!` lines 296–300), for every
state `S` (line 295): the state is not checked (R1, bug H43). No premise. Placement: called by J11
(`builder!` line 304), intermediate, `Internal`. -/
@[step]
theorem ServerCapabilitiesBuilder.build_spec {S : Type} (self : ServerCapabilitiesBuilder S) :
    ServerCapabilitiesBuilder.build self ⦃ (result : ServerCapabilities) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources, tools := self.tools } ⦄ := by
  simp [ServerCapabilitiesBuilder.build, WP.spec_ok]

/-- **Spec theorem for
`<rmcp::model::capabilities::ServerCapabilities as From<ServerCapabilitiesBuilder<S>>>::from`**
(J11)

The seven fields of `builder` moved unchanged (`builder.build()`, `builder!` lines 303–305, then
lines 296–300), for every state `S` (line 302). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from_spec {S : Type}
    (builder : ServerCapabilitiesBuilder S) :
    ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from builder ⦃
      (result : ServerCapabilities) =>
      result = {
        experimental := builder.experimental, extensions := builder.extensions,
        logging := builder.logging, completions := builder.completions,
        prompts := builder.prompts, resources := builder.resources, tools := builder.tools } ⦄ := by
  simp [ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from,
      ServerCapabilitiesBuilder.build, WP.spec_ok]

/-! ## J12–J25: `ServerCapabilitiesBuilder::enable_<field>`, `enable_<field>_with` (`builder!` lines
321–357, invocation lines 385–399; one const-generic impl per field) -/

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_experimental`**
(J12)

`experimental := Some(ExperimentalCapabilities::default())`, the empty map (`builder!` line 339; the
field type, line 387), replacing an existing value (R2; its drop is not modelled, "Not covered");
the other six fields unchanged (lines 338, 340), the flag `EXPERIMENTAL` set (lines 332–336). For
every value of the other flags. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_spec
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
        resources := self.resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental,
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_experimental_with`** (J13)

`experimental := Some(experimental)` (`builder!` line 352), replacing an existing value (R2; drop
not modelled); the other six fields unchanged (lines 351, 353), the flag `EXPERIMENTAL` set (lines
345–349). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_with_spec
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
        resources := self.resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_with,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_extensions`**
(J14)

`extensions := Some(ExtensionCapabilities::default())`, the empty map (`builder!` line 339; line
388), replacing an existing map, including one holding the tasks key set by J30 (R2, R4, bug H45;
drop not modelled); the other six fields unchanged, the flag `EXTENSIONS` set. No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_spec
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
        resources := self.resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions,
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_extensions_with`** (J15)

`extensions := Some(extensions)` (`builder!` line 352), replacing an existing map, including one
holding the tasks key (R2, R4, bug H45; drop not modelled); the other six fields unchanged, the flag
`EXTENSIONS` set. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_with_spec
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
        resources := self.resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_with,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_logging`**
(J16)

`logging := Some(JsonObject::default())`, the empty object (`builder!` line 339; line 393),
replacing an existing object (R2; drop not modelled); the other six fields unchanged, the flag
`LOGGING` set. Deprecated (lines 389–392), still functional. No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_spec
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
        resources := self.resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging,
      serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_logging_with`**
(J17)

`logging := Some(logging)` (`builder!` line 352), replacing an existing object (R2; drop not
modelled); the other six fields unchanged, the flag `LOGGING` set. Deprecated (lines 389–392). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_with_spec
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
        resources := self.resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_with,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_completions`**
(J18)

`completions := Some(JsonObject::default())`, the empty object (`builder!` line 339; line 394),
replacing an existing object (R2; drop not modelled); the other six fields unchanged, the flag
`COMPLETIONS` set. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_spec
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
        resources := self.resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions,
      serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_completions_with`** (J19)

`completions := Some(completions)` (`builder!` line 352), replacing an existing object (R2; drop not
modelled); the other six fields unchanged, the flag `COMPLETIONS` set. No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_with_spec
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
        resources := self.resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_with,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_prompts`**
(J20)

`prompts := Some(PromptsCapability::default())`, i.e. `{ list_changed: None }` (`builder!` line 339;
line 395; derived `Default`, line 35), replacing an existing value (R2); the other six fields
unchanged, the flag `PROMPTS` set. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_spec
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
        tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts,
      model.capabilities.PromptsCapability.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_prompts_with`**
(J21)

`prompts := Some(prompts)` (`builder!` line 352), replacing an existing value (R2); the other six
fields unchanged, the flag `PROMPTS` set. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_with_spec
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
        resources := self.resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_with,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_resources`**
(J22)

`resources := Some(ResourcesCapability::default())`, i.e. `{ subscribe: None, list_changed: None }`
(`builder!` line 339; line 396; derived `Default`, line 44), replacing an existing value (R2); the
other six fields unchanged, the flag `RESOURCES` set. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_spec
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
        state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources,
      model.capabilities.ResourcesCapability.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_resources_with`** (J23)

`resources := Some(resources)` (`builder!` line 352), replacing an existing value (R2); the other
six fields unchanged, the flag `RESOURCES` set. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_with_spec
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
        resources := some resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_with,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_tools`**
(J24)

`tools := Some(ToolsCapability::default())`, i.e. `{ list_changed: None }` (`builder!` line 339;
line 397; derived `Default`, line 55), replacing an existing value (R2); the other six fields
unchanged, the flag `TOOLS` set. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_spec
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
        state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools,
      model.capabilities.ToolsCapability.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_tools_with`**
(J25)

`tools := Some(tools)` (`builder!` line 352), replacing an existing value (R2); the other six fields
unchanged, the flag `TOOLS` set. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_with_spec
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
        resources := self.resources, tools := some tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_with,
      WP.spec_ok]

/-! ## J26–J29: sub-capability setters of `ServerCapabilitiesBuilder` (lines 401–442) -/

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_tool_list_changed`** (J26)

On `tools = Some(c)`: `tools := Some(ToolsCapability { list_changed: Some(true) })` (`c.list_changed
= Some(true)`, line 407; `list_changed` is the only field, line 61). On `tools = None`: nothing
changes, no error (lines 406–409; R1, bug H43, reachable although the flag `TOOLS` is `true`, since
the fields are `pub`). The other fields unchanged. For every value of the other flags. No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed_spec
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
        state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed,
      core.option.Option.as_mut]
  split <;> simp_all [WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_prompts_list_changed`** (J27)

On `prompts = Some(c)`: `prompts := Some(PromptsCapability { list_changed: Some(true) })` (line
419; the only field, line 41). On `prompts = None`: nothing changes (lines 418–421; R1, bug H43).
The other fields unchanged. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCTrueRT.enable_prompts_list_changed_spec
    {E EXT L C R T : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C true R T)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCTrueRT.enable_prompts_list_changed
      E EXT L C R T self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C true R T)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions,
        prompts := self.prompts.map fun _ => { list_changed := some true },
        resources := self.resources, tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCTrueRT.enable_prompts_list_changed,
      core.option.Option.as_mut]
  split <;> simp_all [WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_resources_list_changed`** (J28)

On `resources = Some(c)`: `list_changed := Some(true)` in `c`, `subscribe` kept (line 431). On
`resources = None`: nothing changes (lines 430–433; R1, bug H43). The other fields unchanged. No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_list_changed_spec
    {E EXT L C P T : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C P true T)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_list_changed
      E EXT L C P T self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C P true T)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources.map fun c => { c with list_changed := some true },
        tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_list_changed,
      core.option.Option.as_mut]
  split <;> simp_all [WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ServerCapabilitiesBuilder::enable_resources_subscribe`** (J29)

On `resources = Some(c)`: `subscribe := Some(true)` in `c`, `list_changed` kept (line 438). On
`resources = None`: nothing changes (lines 437–440; R1, bug H43). The other fields unchanged. No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_subscribe_spec
    {E EXT L C P T : Bool}
    (self : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C P true T)) :
    @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_subscribe
      E EXT L C P T self ⦃
      (result : ServerCapabilitiesBuilder (ServerCapabilitiesBuilderState E EXT L C P true T)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        logging := self.logging, completions := self.completions, prompts := self.prompts,
        resources := self.resources.map fun c => { c with subscribe := some true },
        tools := self.tools, state := () } ⦄ := by
  simp [ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_subscribe,
      core.option.Option.as_mut]
  split <;> simp_all [WP.spec_ok]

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
@[step]
theorem ServerCapabilitiesBuilder.enable_tasks_spec {S : Type}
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
        ((∀ old, self.extensions = some old → KeysSorted old) → KeysSorted m) ⦄ := by
  have heq : ∀ old, self.extensions = some old ∨ (self.extensions = none ∧ old = ⟨[]⟩) →
      ServerCapabilitiesBuilder.enable_tasks self = ok { self with extensions := some ⟨(ExtModel.mapInsert
        "io.modelcontextprotocol/tasks" ⟨[]⟩ old.entries).2⟩ } := by
    intro old hold
    unfold ServerCapabilitiesBuilder.enable_tasks
    rcases hold with hold | ⟨hold, rfl⟩ <;>
    simp [hold, core.option.Option.get_or_insert_with,
      ServerCapabilitiesBuilder.enable_tasks.closure.Insts.CoreOpsFunctionFnOnceTupleBTreeMapStringMapStringValueGlobal.call_once,
      alloc.collections.btree.map.BTreeMapKVGlobal.new,
      Proofs.Model.Capabilities.to_owned_tasksExtensionId, serde_json.map.MapStringValue.new,
      Proofs.External.ElicitationSchema.insert_string_eq]
  cases h : self.extensions with
  | none =>
    rw [heq ⟨[]⟩ (Or.inr ⟨h, rfl⟩), WP.spec_ok]
    have hp := Proofs.Model.Capabilities.insert_tasks_props ⟨[]⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, fun k => ?_, fun _ => hp.2 ?_⟩
    · rw [hp.1 k]; simp [propertyLookup]
    · simp [KeysSorted]
  | some old =>
    rw [heq old (Or.inl h), WP.spec_ok]
    have hp := Proofs.Model.Capabilities.insert_tasks_props old
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, fun k => ?_, fun hs => hp.2 (hs old rfl)⟩
    rw [hp.1 k]; simp

/-! ## J31–J33: `ClientCapabilities::builder`, `build`, `From` (`builder!` lines 289–306, invocation
lines 480–496) -/

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilities::builder`** (J31)

The builder in the all-`false` state with every field `None`:
`<ClientCapabilitiesBuilder>::default()` (`builder!` lines 291–293), the derived `Default` (line
283) of five `Option` fields (line 286) and `PhantomData` (line 287). No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem ClientCapabilities.builder_spec :
    ClientCapabilities.builder ⦃ (result : ClientCapabilitiesBuilder
        (ClientCapabilitiesBuilderState false false false false false)) =>
      result = {
        experimental := none, extensions := none, roots := none, sampling := none,
        elicitation := none, state := () } ⦄ := by
  simp [ClientCapabilities.builder,
      model.capabilities.ClientCapabilitiesBuilder.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default,
      core.marker.PhantomData.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::build`** (J32)

The five fields moved unchanged into `ClientCapabilities` (`builder!` lines 296–300), for every
state `S` (line 295): the state is not checked (R1, bug H43). No premise. Placement: called by J33
(`builder!` line 304), intermediate, `Internal`. -/
@[step]
theorem ClientCapabilitiesBuilder.build_spec {S : Type} (self : ClientCapabilitiesBuilder S) :
    ClientCapabilitiesBuilder.build self ⦃ (result : ClientCapabilities) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots, sampling := self.sampling, elicitation := self.elicitation } ⦄ := by
  simp [ClientCapabilitiesBuilder.build, WP.spec_ok]

/-- **Spec theorem for
`<rmcp::model::capabilities::ClientCapabilities as From<ClientCapabilitiesBuilder<S>>>::from`**
(J33)

The five fields of `builder` moved unchanged (`builder.build()`, `builder!` lines 303–305, then
lines 296–300), for every state `S` (line 302). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from_spec {S : Type}
    (builder : ClientCapabilitiesBuilder S) :
    ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from builder ⦃
      (result : ClientCapabilities) =>
      result = {
        experimental := builder.experimental, extensions := builder.extensions,
        roots := builder.roots, sampling := builder.sampling,
        elicitation := builder.elicitation } ⦄ := by
  simp [ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from,
      ClientCapabilitiesBuilder.build, WP.spec_ok]

/-! ## J34–J43: `ClientCapabilitiesBuilder::enable_<field>`, `enable_<field>_with` (`builder!` lines
321–357, invocation lines 480–496) -/

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_experimental`**
(J34)

`experimental := Some(ExperimentalCapabilities::default())`, the empty map (`builder!` line 339;
line 482), replacing an existing value (R2; drop not modelled); the other four fields unchanged, the
flag `EXPERIMENTAL` set. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_spec
    {EXTENSIONS ROOTS SAMPLING ELICITATION : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState false EXTENSIONS ROOTS
      SAMPLING ELICITATION)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental
      EXTENSIONS ROOTS SAMPLING ELICITATION self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState true EXTENSIONS ROOTS
        SAMPLING ELICITATION)) =>
      result = {
        experimental := some ⟨[]⟩, extensions := self.extensions, roots := self.roots,
        sampling := self.sampling, elicitation := self.elicitation, state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental,
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_experimental_with`** (J35)

`experimental := Some(experimental)` (`builder!` line 352), replacing an existing value (R2; drop
not modelled); the other four fields unchanged, the flag `EXPERIMENTAL` set. No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_with_spec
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
        state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_with,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_extensions`**
(J36)

`extensions := Some(ExtensionCapabilities::default())`, the empty map (`builder!` line 339; line
483), replacing an existing map, including one holding the tasks key set by J44 (R2, R4, bug H45;
drop not modelled); the other four fields unchanged, the flag `EXTENSIONS` set. No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_spec
    {EXPERIMENTAL ROOTS SAMPLING ELICITATION : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL false ROOTS
      SAMPLING ELICITATION)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions
      EXPERIMENTAL ROOTS SAMPLING ELICITATION self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState EXPERIMENTAL true ROOTS
        SAMPLING ELICITATION)) =>
      result = {
        experimental := self.experimental, extensions := some ⟨[]⟩, roots := self.roots,
        sampling := self.sampling, elicitation := self.elicitation, state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions,
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_extensions_with`** (J37)

`extensions := Some(extensions)` (`builder!` line 352), replacing an existing map, including one
holding the tasks key (R2, R4, bug H45; drop not modelled); the other four fields unchanged, the
flag `EXTENSIONS` set. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_with_spec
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
        state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_with,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_roots`**
(J38)

`roots := Some(RootsCapabilities::default())`, i.e. `{ list_changed: None }` (`builder!` line 339;
line 488; derived `Default`, line 67), replacing an existing value (R2); the other four fields
unchanged, the flag `ROOTS` set. Deprecated (lines 484–487), still functional. No premise.
Placement: top-level, `Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_spec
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
        elicitation := self.elicitation, state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots,
      model.capabilities.RootsCapabilities.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_roots_with`**
(J39)

`roots := Some(roots)` (`builder!` line 352), replacing an existing value (R2); the other four
fields unchanged, the flag `ROOTS` set. Deprecated (lines 484–487). No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_with_spec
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
        state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_with,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_sampling`**
(J40)

`sampling := Some(SamplingCapability::default())`, i.e. `{ tools: None, context: None }` (`builder!`
line 339; line 493; derived `Default`, line 154), replacing an existing value (R2; the drop of its
JSON objects is not modelled); the other four fields unchanged, the flag `SAMPLING` set. Deprecated
(lines 489–492). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_spec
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
        elicitation := self.elicitation, state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling,
      model.capabilities.SamplingCapability.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_sampling_with`** (J41)

`sampling := Some(sampling)` (`builder!` line 352), replacing an existing value (R2; drop not
modelled); the other four fields unchanged, the flag `SAMPLING` set. Deprecated (lines 489–492).
No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_with_spec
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
        state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_with,
      WP.spec_ok]

/-- **Spec theorem for `rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_elicitation`**
(J42)

`elicitation := Some(ElicitationCapability::default())`, i.e. `{ form: None, url: None }`
(`builder!` line 339; line 494; derived `Default`, line 120), replacing an existing value (R2); the
other four fields unchanged, the flag `ELICITATION` set. No premise. Placement: top-level, `Specs`.
-/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_spec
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
        elicitation := some { form := none, url := none }, state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation,
      model.capabilities.ElicitationCapability.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_elicitation_with`** (J43)

`elicitation := Some(elicitation)` (`builder!` line 352), replacing an existing value (R2); the
other four fields unchanged, the flag `ELICITATION` set. No premise. Placement: top-level, `Specs`.
-/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_with_spec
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
        state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_with,
      WP.spec_ok]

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
@[step]
theorem ClientCapabilitiesBuilder.enable_tasks_spec {S : Type}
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
        ((∀ old, self.extensions = some old → KeysSorted old) → KeysSorted m) ⦄ := by
  have heq : ∀ old, self.extensions = some old ∨ (self.extensions = none ∧ old = ⟨[]⟩) →
      ClientCapabilitiesBuilder.enable_tasks self = ok { self with extensions := some ⟨(ExtModel.mapInsert
        "io.modelcontextprotocol/tasks" ⟨[]⟩ old.entries).2⟩ } := by
    intro old hold
    unfold ClientCapabilitiesBuilder.enable_tasks
    rcases hold with hold | ⟨hold, rfl⟩ <;>
    simp [hold, core.option.Option.get_or_insert_with,
      ClientCapabilitiesBuilder.enable_tasks.closure.Insts.CoreOpsFunctionFnOnceTupleBTreeMapStringMapStringValueGlobal.call_once,
      alloc.collections.btree.map.BTreeMapKVGlobal.new,
      Proofs.Model.Capabilities.to_owned_tasksExtensionId, serde_json.map.MapStringValue.new,
      Proofs.External.ElicitationSchema.insert_string_eq]
  cases h : self.extensions with
  | none =>
    rw [heq ⟨[]⟩ (Or.inr ⟨h, rfl⟩), WP.spec_ok]
    have hp := Proofs.Model.Capabilities.insert_tasks_props ⟨[]⟩
    refine ⟨rfl, rfl, rfl, rfl, _, rfl, fun k => ?_, fun _ => hp.2 ?_⟩
    · rw [hp.1 k]; simp [propertyLookup]
    · simp [KeysSorted]
  | some old =>
    rw [heq old (Or.inl h), WP.spec_ok]
    have hp := Proofs.Model.Capabilities.insert_tasks_props old
    refine ⟨rfl, rfl, rfl, rfl, _, rfl, fun k => ?_, fun hs => hp.2 (hs old rfl)⟩
    rw [hp.1 k]; simp

/-! ## J45–J47: sub-capability setters of `ClientCapabilitiesBuilder` (lines 510–553) -/

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_roots_list_changed`** (J45)

On `roots = Some(c)`: `roots := Some(RootsCapabilities { list_changed: Some(true) })` (line 520,
patched 528; the only field, line 73). On `roots = None`: nothing changes (lines 519–522; R1, bug
H43). The other fields unchanged. Deprecated (lines 514–517). No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTTrueSEL.enable_roots_list_changed_spec
    {E EXT S EL : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT true S EL)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTTrueSEL.enable_roots_list_changed
      E EXT S EL self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT true S EL)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots.map fun _ => { list_changed := some true },
        sampling := self.sampling, elicitation := self.elicitation, state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTTrueSEL.enable_roots_list_changed,
      core.option.Option.as_mut]
  split <;> simp_all [WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_sampling_tools`** (J46)

On `sampling = Some(c)`: `tools := Some(JsonObject::default())`, the empty object, in `c`
(replacing an existing object, its drop not modelled), `context` kept (line 537, patched 545). On
`sampling = None`: nothing changes (lines 536–539; R1, bug H43). The other fields unchanged.
Deprecated (lines 531–534). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_tools_spec
    {E EXT R EL : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT R true EL)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_tools
      E EXT R EL self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT R true EL)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots,
        sampling := self.sampling.map fun c => { c with tools := some ⟨[]⟩ },
        elicitation := self.elicitation, state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_tools,
      serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default, core.option.Option.as_mut]
  split <;> simp_all [WP.spec_ok]

/-- **Spec theorem for
`rmcp::model::capabilities::ClientCapabilitiesBuilder::enable_sampling_context`** (J47)

On `sampling = Some(c)`: `context := Some(JsonObject::default())`, the empty object, in `c`
(replacing an existing object, its drop not modelled), `tools` kept (line 549, patched 557). On
`sampling = None`: nothing changes (lines 548–551; R1, bug H43). The other fields unchanged.
Deprecated (lines 543–546). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_context_spec
    {E EXT R EL : Bool}
    (self : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT R true EL)) :
    @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_context
      E EXT R EL self ⦃
      (result : ClientCapabilitiesBuilder (ClientCapabilitiesBuilderState E EXT R true EL)) =>
      result = {
        experimental := self.experimental, extensions := self.extensions,
        roots := self.roots,
        sampling := self.sampling.map fun c => { c with context := some ⟨[]⟩ },
        elicitation := self.elicitation, state := () } ⦄ := by
  simp [ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_context,
      serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default, core.option.Option.as_mut]
  split <;> simp_all [WP.spec_ok]

/-! ## Compositions (all mention `build`, J10 or J32: `Internal`) -/

/-- **J11 = J10**: `ServerCapabilities::from(builder)` and `builder.build()` are the same `Result`
(`builder!` lines 303–305), for every state `S`. No premise. Placement: mentions the intermediate
J10, `Internal`. -/
theorem ServerCapabilities.from_eq_build {S : Type} (builder : ServerCapabilitiesBuilder S) :
    ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from builder =
      ServerCapabilitiesBuilder.build builder := by
  rfl

/-- **J33 = J32**: `ClientCapabilities::from(builder)` and `builder.build()` are the same `Result`
(`builder!` lines 303–305), for every state `S`. No premise. Placement: mentions the intermediate
J32, `Internal`. -/
theorem ClientCapabilities.from_eq_build {S : Type} (builder : ClientCapabilitiesBuilder S) :
    ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from builder =
      ClientCapabilitiesBuilder.build builder := by
  rfl

/-- **J10 after J09**: `ServerCapabilities::builder().build()` is `ok` of the capabilities with
every field `None` (`builder!` lines 291–300; the value of the derived `Default`, line 220). No
premise. Placement: mentions J10, `Internal`. -/
theorem ServerCapabilities.builder_build :
    (do
      let b ← ServerCapabilities.builder
      ServerCapabilitiesBuilder.build b) =
      ok {
        experimental := none, extensions := none, logging := none, completions := none,
        prompts := none, resources := none, tools := none } := by
  obtain ⟨b0, hb0, hb0v⟩ := Proofs.External.WP.exists_ok_of_spec ServerCapabilities.builder_spec
  obtain ⟨c, hc, hcv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ServerCapabilitiesBuilder.build_spec b0)
  rw [hb0, bind_ok, hc, hcv, hb0v]

/-- **J32 after J31**: `ClientCapabilities::builder().build()` is `ok` of the capabilities with
every field `None` (`builder!` lines 291–300; the value of the derived `Default`, line 175). No
premise. Placement: mentions J32, `Internal`. -/
theorem ClientCapabilities.builder_build :
    (do
      let b ← ClientCapabilities.builder
      ClientCapabilitiesBuilder.build b) =
      ok {
        experimental := none, extensions := none, roots := none, sampling := none,
        elicitation := none } := by
  obtain ⟨b0, hb0, hb0v⟩ := Proofs.External.WP.exists_ok_of_spec ClientCapabilities.builder_spec
  obtain ⟨c, hc, hcv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ClientCapabilitiesBuilder.build_spec b0)
  rw [hb0, bind_ok, hc, hcv, hb0v]

/-- **The server doc example** (lines 212–218): `ServerCapabilities::builder()
.enable_experimental().enable_prompts().enable_resources().enable_tools()
.enable_tool_list_changed().build()` (J09, J12, J20, J22, J24, J26, J10) is `ok` of the
capabilities with the empty `experimental` map, `prompts` and `resources` with every flag `None`,
`tools` with `list_changed: Some(true)`, and `extensions`, `logging`, `completions` `None`. No
premise. Placement: mentions J10, `Internal`. -/
theorem ServerCapabilities.builder_doc_example :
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
        tools := some { list_changed := some true } } := by
  simp [ServerCapabilities.builder, ServerCapabilitiesBuilder.build,
      ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental,
      ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts,
      ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources,
      ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools,
      ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed,
      model.capabilities.ServerCapabilitiesBuilder.Insts.CoreDefaultDefault.default,
      model.capabilities.PromptsCapability.Insts.CoreDefaultDefault.default,
      model.capabilities.ResourcesCapability.Insts.CoreDefaultDefault.default,
      model.capabilities.ToolsCapability.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default,
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default,
      core.marker.PhantomData.Insts.CoreDefaultDefault.default, core.option.Option.as_mut]

/-- **The client doc example** (lines 171–173): `ClientCapabilities::builder()
.enable_experimental().build()` (J31, J34, J32) is `ok` of the capabilities with the empty
`experimental` map and every other field `None`. No premise. Placement: mentions J32,
`Internal`. -/
theorem ClientCapabilities.builder_doc_example :
    (do
      let b ← ClientCapabilities.builder
      let b ← @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental
        false false false false b
      ClientCapabilitiesBuilder.build b) =
      ok {
        experimental := some ⟨[]⟩, extensions := none, roots := none, sampling := none,
        elicitation := none } := by
  simp [ClientCapabilities.builder, ClientCapabilitiesBuilder.build,
      ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental,
      model.capabilities.ClientCapabilitiesBuilder.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default,
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default,
      core.marker.PhantomData.Insts.CoreDefaultDefault.default]

/-- **J08 after J10 after J30, any builder**: for every builder whose `extensions` map, if any, is
sorted with keys that fit (the premise of J08), `b.enable_tasks().build().supports_tasks()`
succeeds with `true` (lines 448–453, 296–300, 250–252), whatever the state and the other fields.

Premise: sorted map, keys fit (`h_extensions`, on `self.extensions`). Placement: mentions J10,
`Internal`. -/
theorem ServerCapabilitiesBuilder.enable_tasks_build_supports_tasks {S : Type}
    (self : ServerCapabilitiesBuilder S)
    (h_extensions : ∀ m, self.extensions = some m →
      KeysSorted m ∧ ∀ k ∈ propertyNames m, UsizeFits k) :
    (do
      let b ← ServerCapabilitiesBuilder.enable_tasks self
      let c ← ServerCapabilitiesBuilder.build b
      ServerCapabilities.supports_tasks c) ⦃ (result : Bool) =>
      result = true ⦄ := by
  obtain ⟨b, hb, hfields⟩ := Proofs.External.WP.exists_ok_of_spec
    (ServerCapabilitiesBuilder.enable_tasks_spec self)
  obtain ⟨m, hm, hlook, hsort⟩ := hfields.2.2.2.2.2.2
  obtain ⟨c, hc, hcv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ServerCapabilitiesBuilder.build_spec b)
  rw [hb, bind_ok, hc, bind_ok]
  have hext : c.extensions = some m := by rw [hcv]; exact hm
  have hpre : ∀ m', c.extensions = some m' →
      KeysSorted m' ∧ ∀ k ∈ propertyNames m', UsizeFits k := by
    intro m' hm'
    rw [hext] at hm'
    cases hm'
    refine ⟨hsort (fun old hold => (h_extensions old hold).1), fun k hk => ?_⟩
    rw [Proofs.Model.Capabilities.mem_propertyNames_iff, hlook k] at hk
    by_cases hkt : k = "io.modelcontextprotocol/tasks"
    · rw [hkt]; exact Proofs.Model.Capabilities.usizeFits_tasks
    · simp only [hkt, ↓reduceIte] at hk
      cases hold : self.extensions with
      | none => rw [hold] at hk; simp at hk
      | some old =>
        rw [hold] at hk
        exact (h_extensions old hold).2 k
          ((Proofs.Model.Capabilities.mem_propertyNames_iff old k).2 hk)
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ServerCapabilities.supports_tasks_spec c hpre)
  rw [hr, WP.spec_ok]
  refine hrv.2 ⟨m, hext, ?_⟩
  rw [Proofs.Model.Capabilities.mem_propertyNames_iff, hlook]
  simp

/-- **J07 after J32 after J44, any builder**: for every builder whose `extensions` map, if any, is
sorted with keys that fit, `b.enable_tasks().build().supports_tasks()` succeeds with `true` (lines
502–507, 296–300, 202–204).

Premise: sorted map, keys fit (`h_extensions`). Placement: mentions J32, `Internal`. -/
theorem ClientCapabilitiesBuilder.enable_tasks_build_supports_tasks {S : Type}
    (self : ClientCapabilitiesBuilder S)
    (h_extensions : ∀ m, self.extensions = some m →
      KeysSorted m ∧ ∀ k ∈ propertyNames m, UsizeFits k) :
    (do
      let b ← ClientCapabilitiesBuilder.enable_tasks self
      let c ← ClientCapabilitiesBuilder.build b
      ClientCapabilities.supports_tasks c) ⦃ (result : Bool) =>
      result = true ⦄ := by
  obtain ⟨b, hb, hfields⟩ := Proofs.External.WP.exists_ok_of_spec
    (ClientCapabilitiesBuilder.enable_tasks_spec self)
  obtain ⟨m, hm, hlook, hsort⟩ := hfields.2.2.2.2
  obtain ⟨c, hc, hcv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ClientCapabilitiesBuilder.build_spec b)
  rw [hb, bind_ok, hc, bind_ok]
  have hext : c.extensions = some m := by rw [hcv]; exact hm
  have hpre : ∀ m', c.extensions = some m' →
      KeysSorted m' ∧ ∀ k ∈ propertyNames m', UsizeFits k := by
    intro m' hm'
    rw [hext] at hm'
    cases hm'
    refine ⟨hsort (fun old hold => (h_extensions old hold).1), fun k hk => ?_⟩
    rw [Proofs.Model.Capabilities.mem_propertyNames_iff, hlook k] at hk
    by_cases hkt : k = "io.modelcontextprotocol/tasks"
    · rw [hkt]; exact Proofs.Model.Capabilities.usizeFits_tasks
    · simp only [hkt, ↓reduceIte] at hk
      cases hold : self.extensions with
      | none => rw [hold] at hk; simp at hk
      | some old =>
        rw [hold] at hk
        exact (h_extensions old hold).2 k
          ((Proofs.Model.Capabilities.mem_propertyNames_iff old k).2 hk)
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ClientCapabilities.supports_tasks_spec c hpre)
  rw [hr, WP.spec_ok]
  refine hrv.2 ⟨m, hext, ?_⟩
  rw [Proofs.Model.Capabilities.mem_propertyNames_iff, hlook]
  simp

/-- **J08 after J10 after J30 after J09**: `ServerCapabilities::builder().enable_tasks().build()
.supports_tasks()` is `ok true` (lines 448–453, 250–252; upstream test
`test_tasks_extension_capability`). No premise (the map is built by the closure of hunk C1, so the
premise of J08 holds). Placement: mentions J10, `Internal`. -/
theorem ServerCapabilities.builder_enable_tasks_supports_tasks :
    (do
      let b ← ServerCapabilities.builder
      let b ← ServerCapabilitiesBuilder.enable_tasks b
      let c ← ServerCapabilitiesBuilder.build b
      ServerCapabilities.supports_tasks c) = ok true := by
  obtain ⟨b0, hb0, hb0v⟩ := Proofs.External.WP.exists_ok_of_spec ServerCapabilities.builder_spec
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ServerCapabilitiesBuilder.enable_tasks_build_supports_tasks b0
      (by rw [hb0v]; intro m hm; cases hm))
  rw [hb0, bind_ok, hr, hrv]

/-- **J07 after J32 after J44 after J31**: `ClientCapabilities::builder().enable_tasks().build()
.supports_tasks()` is `ok true` (lines 502–507, 202–204; upstream test
`test_tasks_extension_capability`). No premise. Placement: mentions J32, `Internal`. -/
theorem ClientCapabilities.builder_enable_tasks_supports_tasks :
    (do
      let b ← ClientCapabilities.builder
      let b ← ClientCapabilitiesBuilder.enable_tasks b
      let c ← ClientCapabilitiesBuilder.build b
      ClientCapabilities.supports_tasks c) = ok true := by
  obtain ⟨b0, hb0, hb0v⟩ := Proofs.External.WP.exists_ok_of_spec ClientCapabilities.builder_spec
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ClientCapabilitiesBuilder.enable_tasks_build_supports_tasks b0
      (by rw [hb0v]; intro m hm; cases hm))
  rw [hb0, bind_ok, hr, hrv]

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
theorem ServerCapabilities.builder_enable_tasks_enable_extensions_supports_tasks :
    (do
      let b ← ServerCapabilities.builder
      let b ← ServerCapabilitiesBuilder.enable_tasks b
      let b ← @ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions
        false false false false false false b
      let c ← ServerCapabilitiesBuilder.build b
      ServerCapabilities.supports_tasks c) = ok false := by
  obtain ⟨b0, hb0, -⟩ := Proofs.External.WP.exists_ok_of_spec ServerCapabilities.builder_spec
  obtain ⟨b1, hb1, -⟩ := Proofs.External.WP.exists_ok_of_spec
    (ServerCapabilitiesBuilder.enable_tasks_spec b0)
  obtain ⟨b2, hb2, hb2v⟩ := Proofs.External.WP.exists_ok_of_spec
    (ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_spec b1)
  obtain ⟨c, hc, hcv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ServerCapabilitiesBuilder.build_spec b2)
  have hce : c.extensions = some ⟨[]⟩ := by rw [hcv, hb2v]
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ServerCapabilities.supports_tasks_spec c (by
      rw [hce]; intro m hm; cases hm; simp [KeysSorted, propertyNames]))
  rw [hb0, bind_ok, hb1, bind_ok, hb2, bind_ok, hc, bind_ok, hr]
  cases r
  · rfl
  · obtain ⟨m, hm, hk⟩ := hrv.1 rfl
    rw [hce] at hm
    cases hm
    simp [propertyNames] at hk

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
theorem ClientCapabilities.builder_enable_tasks_enable_extensions_supports_tasks :
    (do
      let b ← ClientCapabilities.builder
      let b ← ClientCapabilitiesBuilder.enable_tasks b
      let b ← @ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions
        false false false false b
      let c ← ClientCapabilitiesBuilder.build b
      ClientCapabilities.supports_tasks c) = ok false := by
  obtain ⟨b0, hb0, -⟩ := Proofs.External.WP.exists_ok_of_spec ClientCapabilities.builder_spec
  obtain ⟨b1, hb1, -⟩ := Proofs.External.WP.exists_ok_of_spec
    (ClientCapabilitiesBuilder.enable_tasks_spec b0)
  obtain ⟨b2, hb2, hb2v⟩ := Proofs.External.WP.exists_ok_of_spec
    (ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_spec b1)
  obtain ⟨c, hc, hcv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ClientCapabilitiesBuilder.build_spec b2)
  have hce : c.extensions = some ⟨[]⟩ := by rw [hcv, hb2v]
  obtain ⟨r, hr, hrv⟩ := Proofs.External.WP.exists_ok_of_spec
    (ClientCapabilities.supports_tasks_spec c (by
      rw [hce]; intro m hm; cases hm; simp [KeysSorted, propertyNames]))
  rw [hb0, bind_ok, hb1, bind_ok, hb2, bind_ok, hc, bind_ok, hr]
  cases r
  · rfl
  · obtain ⟨m, hm, hk⟩ := hrv.1 rfl
    rw [hce] at hm
    cases hm
    simp [propertyNames] at hk

end rmcp.model.capabilities
