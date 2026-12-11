/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.External.Chrono

@[expose] public section

/-!
# Spec theorems for `model/annotated.rs` (AN01–AN05)

The derived `Default for Annotations` (AN05) and the setters `Annotations::with_audience` (AN01),
`with_priority` (AN02), `with_timestamp` (AN03) and `with_timestamp_now` (AN04), with the corollary
`with_audience_vec_new` and six compositions. Statements as signed off by the spec owner on
2026-12-06; the 9 top-level ones are restated in `formal/specs/Specs/Model/Annotated.lean`, the 3
that name the intermediate AN03 (`with_timestamp_spec`, `with_timestamp_with_timestamp`,
`with_timestamp_default`) in `formal/proofs/Proofs/Internal/Model/Annotated.lean`. The theorem
docstrings below are the signed-off text, except that the chrono version of the citations of AN03
and AN04 became 0.4.46 (decision CP1, 2026-12-11; the cited lines are the same in 0.4.45 and 0.4.46)
and that AN03's call by AN04 is cited by function name instead of a line of `Rmcp/Funs.lean` (owner
decision CP1F-6 of 2026-12-11). Definitions: `Defs.Annotated` (`utcNow`, the value of the `Utc::now`
model).

Proved by unfolding the translated bodies with the external models (`Option::default`, the chrono
`to_rfc3339` and `Offset::fix` of `Utc`); AN03 applies the model lemma
`chrono.datetime.DateTime.to_rfc3339_spec` explicitly at the instance `TimeZone for Utc`, its
premise on `fix` by `rfl` (the lemma has no `@[step]`, decision ANSD6); AN04 goes through the step
lemma `chrono.offset.utc.Utc.now_spec` and the spec theorem of AN03 (`step`). The model lemmas are
in `formal/proofs/Proofs/External/Chrono.lean`.

Source: "crates/rmcp/src/model/annotated.rs", lines 13 and 48–67 at upstream `7caec76`; all five
targets `ORIGINAL`. The per-function lines in the theorem docstrings are upstream lines.
-/

open Aeneas Aeneas.Std Result

namespace rmcp.model.annotated.Annotations

/-- **Spec theorem for `rmcp::model::annotated::Annotations::default`** (AN05, derived `Default`)

`Annotations { audience: None, priority: None, last_modified: None }`: the derived `Default`
(`#[derive(..., Default)]`, upstream line 13) sets each field to `Default::default()` of its type,
and each field is an `Option` (lines 17–28: `audience: Option<Vec<Role>>` line 19,
`priority: Option<f32>` line 25, `last_modified: Option<String>` line 27), whose `Default` is `None`
(`core/src/option.rs` lines 2314–2316). No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.Insts.CoreDefaultDefault.default`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.annotated.Annotations) =>
      result = { audience := none, priority := none, last_modified := none } ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default,
    bind_ok, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::annotated::Annotations::with_audience`** (AN01)

`self` with `audience := Some(audience)`, every other field unchanged (upstream lines 48–51:
`self.audience = Some(audience); self`). Any vector: the empty one gives `Some([])`, not `None`
(recorded behaviour ANR3; corollary `with_audience_vec_new`), duplicates are kept, and an earlier
audience is replaced (composition `with_audience_with_audience`); the field is never cleared (ANR7).
No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_audience`. -/
@[step]
theorem with_audience_spec (self : model.annotated.Annotations)
    (audience : alloc.vec.Vec model.Role) :
    with_audience self audience ⦃ (result : model.annotated.Annotations) =>
      result = { self with audience := some audience } ⦄ := by
  simp only [with_audience, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::annotated::Annotations::with_priority`** (AN02)

`self` with `priority := Some(priority)`, the `f32` stored unchanged and unchecked, every other
field unchanged (upstream lines 53–56: `self.priority = Some(priority); self`). Any value: NaN,
`±inf` and values outside `0.0..=1.0` included, which `for_resource` (lines 36–46, the `assert!` at
37–40; not a target, AND2) rejects, and `-0.0`, which both accept (recorded behaviours ANR1, ANR2).
`F32` is abstract (float rule, decision XD3; `formal/docs/TRUSTED_BASE.md`, "Review rules"): the
statement says which field is set to which value, the whole value equality, nothing about the float.
An earlier priority is replaced (composition `with_priority_with_priority`); the field is never
cleared (ANR7). No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_priority`. -/
@[step]
theorem with_priority_spec (self : model.annotated.Annotations) (priority : F32) :
    with_priority self priority ⦃ (result : model.annotated.Annotations) =>
      result = { self with priority := some priority } ⦄ := by
  simp only [with_priority, WP.spec_ok]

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
@[step]
theorem with_timestamp_spec (self : model.annotated.Annotations)
    (timestamp : chrono.datetime.DateTime chrono.offset.utc.Utc chrono.offset.utc.Utc) :
    with_timestamp self timestamp ⦃ (result : model.annotated.Annotations) =>
      result =
        { self with
          last_modified :=
            some (ExtModel.rfc3339 timestamp.dtUtc { offsetLocalMinusUtc := 0#i32 }) } ⦄ := by
  unfold with_timestamp
  step with chrono.datetime.DateTime.to_rfc3339_spec
    chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc timestamp
    { offsetLocalMinusUtc := 0#i32 } rfl as ⟨s, h_s⟩
  rw [h_s]

/-- **Spec theorem for `rmcp::model::annotated::Annotations::with_timestamp_now`** (AN04)

`self` with `last_modified := Some(Utc::now().to_rfc3339())`, every other field unchanged (upstream
lines 65–67: `self.with_timestamp(Utc::now())`): in the model, the RFC 3339 text `ExtModel.rfc3339`
of the date and time of the `Utc::now` model value `Defs.Annotated.utcNow` at the offset `0` (the
value of `with_timestamp` at that value, written through the `Defs` definition so that the statement
names no intermediate function; human decision AND7b).

**One-reading caveat.** In Rust each call of `with_timestamp_now` reads the wall clock anew
(`Utc::now`, `SystemTime::now()`, not monotonic; `chrono-0.4.46/src/offset/utc.rs` lines 95–99). The
model has one clock reading (`ExtModel.nowMs` with `ExtModel.nowSubmilliNanos`), so
`Defs.Annotated.utcNow` stands for every call; no statement relates two calls, and none has a
premise or conclusion about the reading's value (clock rule extended by human decisions AND7, AND7a,
AND7b, AND7c; `formal/docs/TRUSTED_BASE.md`, "Review rules"). **Inherited exception (K)** (not a
premise): `Utc::now` panics if the system clock is before 1970 or outside chrono's range (lines
96–98, `expect("system time before Unix epoch")` and `from_timestamp(..).unwrap()`); the model of
`Utc::now` always returns, so in such an environment this statement promises a result where Rust
panics (exception (K) of the `request_state.rs` table of `formal/specs/README.md`; stated exception
"Clock", `formal/docs/TRUSTED_BASE.md`; recorded behaviour ANR6). No law of `ExtModel.rfc3339` is
stated (AND7). No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_timestamp_now`. -/
@[step]
theorem with_timestamp_now_spec (self : model.annotated.Annotations) :
    with_timestamp_now self ⦃ (result : model.annotated.Annotations) =>
      result =
        { self with
          last_modified :=
            some (ExtModel.rfc3339 Defs.Annotated.utcNow.dtUtc
              { offsetLocalMinusUtc := 0#i32 }) } ⦄ := by
  unfold with_timestamp_now
  step as ⟨dt, h_dt⟩
  step as ⟨r, h_r⟩
  rw [h_r, h_dt]

/-! ## Corollary -/

/-- **AN01, the empty audience**: `with_audience(vec![])` has `audience: Some([])`, not `None`
(upstream lines 48–51; recorded behaviour ANR3: it serializes as `"audience": []`, distinct from an
absent audience, as `skip_serializing_if` at line 18 skips only `None`; Rust evidence only), every
other field unchanged. The instance of `with_audience_spec` at `Vec::new()`, stated so that the
recorded behaviour is a statement (kept by lead decision ANSD1). No premise. Placement: top-level,
`Specs`; restated as `Theorems.annotated.Annotations.with_audience_vec_new`. -/
theorem with_audience_vec_new (self : model.annotated.Annotations) :
    with_audience self (alloc.vec.Vec.new model.Role) ⦃ (result : model.annotated.Annotations) =>
      result = { self with audience := some (alloc.vec.Vec.new model.Role) } ⦄ := by
  simp only [with_audience, WP.spec_ok]

/-! ## Compositions (precedent MHD11; setters on `Default`: ANSD3) -/

/-- **AN01 ∘ AN01**: `with_audience(a).with_audience(b)` has `audience: Some(b)`, every other field
unchanged (upstream lines 48–51; precedent: decision MHD11 of `model.rs`). No premise. Placement:
top-level, `Specs`; restated as `Theorems.annotated.Annotations.with_audience_with_audience`. -/
theorem with_audience_with_audience (self : model.annotated.Annotations)
    (audience₁ audience₂ : alloc.vec.Vec model.Role) :
    (do
      let r ← with_audience self audience₁
      with_audience r audience₂) ⦃ (result : model.annotated.Annotations) =>
      result = { self with audience := some audience₂ } ⦄ := by
  simp only [with_audience, bind_ok, WP.spec_ok]

/-- **AN02 ∘ AN02**: `with_priority(a).with_priority(b)` has `priority: Some(b)`, every other field
unchanged (upstream lines 53–56; precedent: decision MHD11 of `model.rs`). `F32` abstract:
whole-value equality only (float rule, XD3). No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_priority_with_priority`. -/
theorem with_priority_with_priority (self : model.annotated.Annotations)
    (priority₁ priority₂ : F32) :
    (do
      let r ← with_priority self priority₁
      with_priority r priority₂) ⦃ (result : model.annotated.Annotations) =>
      result = { self with priority := some priority₂ } ⦄ := by
  simp only [with_priority, bind_ok, WP.spec_ok]

/-- **AN03 ∘ AN03**: `with_timestamp(a).with_timestamp(b)` has
`last_modified: Some(b.to_rfc3339())`, every other field unchanged (upstream lines 59–62; precedent:
decision MHD11 of `model.rs`; recorded behaviour ANR5). In the model the text is
`ExtModel.rfc3339 b.dtUtc` at the offset `0` (as AN03); no law of `rfc3339` (AND7). No premise.
Placement: names the intermediate AN03, so internal (decision MHD9),
`formal/proofs/Proofs/Internal/Model/Annotated.lean`; restated as
`Theorems.annotated.Annotations.with_timestamp_with_timestamp`. -/
theorem with_timestamp_with_timestamp (self : model.annotated.Annotations)
    (timestamp₁ timestamp₂ :
      chrono.datetime.DateTime chrono.offset.utc.Utc chrono.offset.utc.Utc) :
    (do
      let r ← with_timestamp self timestamp₁
      with_timestamp r timestamp₂) ⦃ (result : model.annotated.Annotations) =>
      result =
        { self with
          last_modified :=
            some (ExtModel.rfc3339 timestamp₂.dtUtc { offsetLocalMinusUtc := 0#i32 }) } ⦄ := by
  simp only [with_timestamp, chrono.datetime.DateTime.to_rfc3339,
    chrono.offset.utc.Utc.Insts.ChronoOffsetOffset.fix, bind_ok, WP.spec_ok]

/-- **AN05 then AN01**: `Annotations::default().with_audience(audience)` is
`Annotations { audience: Some(audience), priority: None, last_modified: None }` (upstream lines 13
and 48–51), for every vector, the empty one included (`Some([])`, ANR3). Lead decision ANSD3. No
premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_audience_default`. -/
theorem with_audience_default (audience : alloc.vec.Vec model.Role) :
    (do
      let a ← Insts.CoreDefaultDefault.default
      with_audience a audience) ⦃ (result : model.annotated.Annotations) =>
      result = { audience := some audience, priority := none, last_modified := none } ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default,
    with_audience, bind_ok, WP.spec_ok]

/-- **AN05 then AN02**: `Annotations::default().with_priority(priority)` is
`Annotations { audience: None, priority: Some(priority), last_modified: None }` (upstream lines 13
and 53–56), for every `f32`, unchecked (ANR1). `F32` abstract: whole-value equality only (float
rule, XD3). Lead decision ANSD3. No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_priority_default`. -/
theorem with_priority_default (priority : F32) :
    (do
      let a ← Insts.CoreDefaultDefault.default
      with_priority a priority) ⦃ (result : model.annotated.Annotations) =>
      result = { audience := none, priority := some priority, last_modified := none } ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default,
    with_priority, bind_ok, WP.spec_ok]

/-- **AN05 then AN03**: `Annotations::default().with_timestamp(timestamp)` is
`Annotations { audience: None, priority: None, last_modified: Some(timestamp.to_rfc3339()) }`
(upstream lines 13 and 59–62; the construction of upstream's test
`timestamp_round_trips_as_rfc3339_string`, lines 112–122), the text
`ExtModel.rfc3339 timestamp.dtUtc` at the offset `0` (as AN03; no law of `rfc3339`, AND7). Lead
decision ANSD3. No premise. Placement: names the intermediate AN03, so internal (decision MHD9),
`formal/proofs/Proofs/Internal/Model/Annotated.lean`; restated as
`Theorems.annotated.Annotations.with_timestamp_default`. -/
theorem with_timestamp_default
    (timestamp : chrono.datetime.DateTime chrono.offset.utc.Utc chrono.offset.utc.Utc) :
    (do
      let a ← Insts.CoreDefaultDefault.default
      with_timestamp a timestamp) ⦃ (result : model.annotated.Annotations) =>
      result =
        { audience := none, priority := none,
          last_modified :=
            some (ExtModel.rfc3339 timestamp.dtUtc { offsetLocalMinusUtc := 0#i32 }) } ⦄ := by
  simp only [Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default,
    with_timestamp, chrono.datetime.DateTime.to_rfc3339,
    chrono.offset.utc.Utc.Insts.ChronoOffsetOffset.fix, bind_ok, WP.spec_ok]

end rmcp.model.annotated.Annotations
