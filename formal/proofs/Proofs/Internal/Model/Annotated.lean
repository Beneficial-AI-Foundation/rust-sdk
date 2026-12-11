/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Model.Annotated

@[expose] public section

/-!
# Internal spec file for `annotated.rs` (the intermediate `with_timestamp`)

The public API of `annotated.rs` that `formal/specs/` states is its **top-level** public functions
only: those that no other verified function calls (`formal/specs/Specs/Model/Annotated.lean`). AN03
`Annotations::with_timestamp` (upstream lines 59–62) is called by AN04 `with_timestamp_now` (in the
body of `model.annotated.Annotations.with_timestamp_now` in `Rmcp/Funs.lean`, upstream line 66), so
it is an **intermediate public function**; this file holds its spec theorem and the two compositions
that name it.

| ID | Function | Statement | Guarantee | Premises | Class |
|---|---|---|---|---|---|
| AN03 | `Annotations::with_timestamp` | `with_timestamp_spec` | `last_modified := Some(rfc3339 ts.dtUtc 0)` (ANR4, bug H66; ANR5, ANR7) | none | intermediate |
| AN03 ∘ AN03 | `with_timestamp(a).with_timestamp(b)` | `with_timestamp_with_timestamp` | later call replaces | none | internal composition |
| AN05 then AN03 | `Annotations::default().with_timestamp(ts)` | `with_timestamp_default` | `{None, None, Some(rfc3339 ts.dtUtc 0)}` | none | internal composition |

Their text, IDs, proofs and sign-off (spec owner, 2026-12-06) are those of the signed-off
statements; only their place differs. The definitions, the external models and their lemmas, the
clock rule, the exceptions not covered, the recorded behaviours, the translated configuration and
the line citations are as stated in `formal/specs/Specs/Model/Annotated.lean` ("Statements", "Clock
rule", "Recorded behaviours", "Not covered", "Provenance"). AN03 is translated from the unmodified
source (`ORIGINAL`).

AN03's theorem docstring is the signed-off text, except that the chrono version of its citation
became 0.4.46 (decision CP1, 2026-12-11; the cited lines are the same in 0.4.45 and 0.4.46) and that
its call by AN04 is cited by function name instead of a line of `Rmcp/Funs.lean` (owner decision
CP1F-6 of 2026-12-11); it keeps the pre-classification label "recorded behaviour ANR4": ANR4 is now
the low-severity bug H66 (decision ANS2), whose scope is the signed years outside `0..=9999`; the
offset `+00:00` it also lists is valid RFC 3339 and descriptive only.

## Provenance

*Proofs.* Each statement is restated as the theorem `Theorems.annotated.Annotations.<name>`
(`with_timestamp` for `with_timestamp_spec`; the compositions keep their names), proved by
`rmcp.model.annotated.Annotations.<statement>` in `formal/proofs/Proofs/Model/Annotated.lean`, and
followed by the assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`.
The restatements stay in the namespace of the function (`theorem _root_.Theorems.…`), so that the
statement text is unchanged.

*External models used:* `Option::default` (through AN05, in `with_timestamp_default`), the chrono
`DateTime::to_rfc3339` and `Offset::fix` of `Utc` (`formal/trusted/Rmcp/FunsExternal.lean`, section
"`annotated.rs` builders"), with the opaque `ExtModel.rfc3339`, of which no statement states a law
(AND7). No statement reaches a native-code assumption.
-/

open Aeneas Aeneas.Std Result

namespace rmcp.model.annotated.Annotations

/-- **Spec theorem for `rmcp::model::annotated::Annotations::with_timestamp`** (AN03)

`self` with `last_modified := Some(timestamp.to_rfc3339())`, every other field unchanged (upstream
lines 59–62). In the model `to_rfc3339` of a `DateTime<Utc>` is
`ExtModel.rfc3339 timestamp.dtUtc off` with `off` the `fix` of the `Utc` offset, the offset `0`
(`DateTime::to_rfc3339`, `chrono-0.4.46/src/datetime/mod.rs` lines 634–642; `Utc::fix`,
`offset/utc.rs` lines 136–140; models in `formal/trusted/Rmcp/FunsExternal.lean`; model lemmas
`to_rfc3339_spec` and `fix_spec`). The text is the opaque `ExtModel.rfc3339`: no law of it is stated
(no injectivity, length or format fact; human decision AND7); this statement concludes only the
exact result (AND7c). `timestamp` ranges over the model's superset of chrono values (stated
exception "Clock", `formal/docs/TRUSTED_BASE.md`; AND5): the statement also holds for model values
no Rust `DateTime<Utc>` has. The text's form (`+00:00`, never `Z`; 0, 3, 6 or 9 fraction digits;
leap second `60`; signed years outside `0..=9999`, not RFC 3339 although the method doc, line 58,
says "serialized as RFC 3339") is recorded behaviour ANR4, Rust-evidenced only. An earlier
`last_modified` is overwritten whatever it held, including a verbatim date-only or invalid string
kept by `Deserialize` (ANR5; composition `with_timestamp_with_timestamp`); the field is never
cleared (ANR7). No premise. Placement: intermediate (called by AN04, in the body of
`model.annotated.Annotations.with_timestamp_now` in `Rmcp/Funs.lean`),
`formal/proofs/Proofs/Internal/Model/Annotated.lean`; restated as
`Theorems.annotated.Annotations.with_timestamp`. -/
theorem _root_.Theorems.annotated.Annotations.with_timestamp (self : model.annotated.Annotations)
    (timestamp : chrono.datetime.DateTime chrono.offset.utc.Utc chrono.offset.utc.Utc) :
    with_timestamp self timestamp ⦃ (result : model.annotated.Annotations) =>
      result =
        { self with
          last_modified :=
            some (ExtModel.rfc3339 timestamp.dtUtc { offsetLocalMinusUtc := 0#i32 }) } ⦄ :=
  rmcp.model.annotated.Annotations.with_timestamp_spec self timestamp

/--
info: 'Theorems.annotated.Annotations.with_timestamp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_timestamp

/-- **AN03 ∘ AN03**: `with_timestamp(a).with_timestamp(b)` has
`last_modified: Some(b.to_rfc3339())`, every other field unchanged (upstream lines 59–62; precedent:
decision MHD11 of `model.rs`; recorded behaviour ANR5). In the model the text is
`ExtModel.rfc3339 b.dtUtc` at the offset `0` (as AN03); no law of `rfc3339` (AND7). No premise.
Placement: names the intermediate AN03, so internal (decision MHD9),
`formal/proofs/Proofs/Internal/Model/Annotated.lean`; restated as
`Theorems.annotated.Annotations.with_timestamp_with_timestamp`. -/
theorem _root_.Theorems.annotated.Annotations.with_timestamp_with_timestamp
    (self : model.annotated.Annotations)
    (timestamp₁ timestamp₂ :
      chrono.datetime.DateTime chrono.offset.utc.Utc chrono.offset.utc.Utc) :
    (do
      let r ← with_timestamp self timestamp₁
      with_timestamp r timestamp₂) ⦃ (result : model.annotated.Annotations) =>
      result =
        { self with
          last_modified :=
            some (ExtModel.rfc3339 timestamp₂.dtUtc { offsetLocalMinusUtc := 0#i32 }) } ⦄ :=
  rmcp.model.annotated.Annotations.with_timestamp_with_timestamp self timestamp₁ timestamp₂

/--
info: 'Theorems.annotated.Annotations.with_timestamp_with_timestamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_timestamp_with_timestamp

/-- **AN05 then AN03**: `Annotations::default().with_timestamp(timestamp)` is
`Annotations { audience: None, priority: None, last_modified: Some(timestamp.to_rfc3339()) }`
(upstream lines 13 and 59–62; the construction of upstream's test
`timestamp_round_trips_as_rfc3339_string`, lines 112–122), the text
`ExtModel.rfc3339 timestamp.dtUtc` at the offset `0` (as AN03; no law of `rfc3339`, AND7). Lead
decision ANSD3. No premise. Placement: names the intermediate AN03, so internal (decision MHD9),
`formal/proofs/Proofs/Internal/Model/Annotated.lean`; restated as
`Theorems.annotated.Annotations.with_timestamp_default`. -/
theorem _root_.Theorems.annotated.Annotations.with_timestamp_default
    (timestamp : chrono.datetime.DateTime chrono.offset.utc.Utc chrono.offset.utc.Utc) :
    (do
      let a ← Insts.CoreDefaultDefault.default
      with_timestamp a timestamp) ⦃ (result : model.annotated.Annotations) =>
      result =
        { audience := none, priority := none,
          last_modified :=
            some (ExtModel.rfc3339 timestamp.dtUtc { offsetLocalMinusUtc := 0#i32 }) } ⦄ :=
  rmcp.model.annotated.Annotations.with_timestamp_default timestamp

/--
info: 'Theorems.annotated.Annotations.with_timestamp_default' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_timestamp_default

end rmcp.model.annotated.Annotations
