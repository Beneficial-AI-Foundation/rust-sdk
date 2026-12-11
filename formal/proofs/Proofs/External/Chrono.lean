/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.FunsExternal

@[expose] public section

/-!
# Laws of the chrono external models reached by `model/annotated.rs`

The ten model lemmas of the `annotated.rs` specification (signed off by the spec owner on
2026-12-06), one `_spec` for each chrono external that AN03 `Annotations::with_timestamp` and AN04
`with_timestamp_now` reach (the models in `formal/trusted/Rmcp/FunsExternal.lean`, section
"`annotated.rs` builders"). **Not restated** as `Theorems.*` statements, and not part of the public
or internal statement count: human decision AND7b allows `chrono.offset.utc.Utc.now_spec` as "the
unrestated step lemma"; human decision ANSD2 adds one `_spec` for each of the nine other chrono
externals, in the style of `model.request_state.RequestStateCodec.now_ms_spec`
(`proofs/Proofs/External/Std.lean`): each concludes exactly the model's result, nothing else. All
but `chrono.datetime.DateTime.to_rfc3339_spec` are step lemmas (decision ANSD6). Only `now_spec`
mentions a restricted clock name (clock rule, AND7–AND7c); no lemma states a law of
`ExtModel.rfc3339` (AND7). Each name is the generated name of the model plus `_spec`. Chrono line
citations are to `chrono-0.4.46/src/` (pinned in `PINNED_DEPS`). The theorem docstrings below are
the signed-off text.

Each is proved by unfolding its model (`simp only`); `to_rfc3339_spec` also rewrites with its
premise on `fix`.
-/

open Aeneas Aeneas.Std Result

/-- **Spec theorem for the model of `chrono::Utc::now`** (step lemma for AN04, not restated)

The model `chrono.offset.utc.Utc.now` returns `Defs.Annotated.utcNow`, the `DateTime<Utc>` of the
one clock reading (timestamp `nowMs / 1000`, sub-second nanoseconds
`(nowMs % 1000) * 1_000_000 + nowSubmilliNanos`, offset `Utc`; chrono `offset/utc.rs` lines 95–99,
`datetime/mod.rs` lines 231–234; human decision AND4). Nothing else: no fact about the value of the
reading. **One-reading caveat:** in Rust each call reads the clock anew; the model has one reading,
and no statement relates two calls (clock rule, AND7–AND7c, `formal/docs/TRUSTED_BASE.md`, "Review
rules"). **Inherited exception (K)** (not a premise): `Utc::now` panics if the system clock is
before 1970 or outside chrono's range (lines 96–98); the model always returns, so this lemma
promises a result where Rust panics (exception (K) of the `request_state.rs` table of
`formal/specs/README.md`; stated exception "Clock" of `formal/docs/TRUSTED_BASE.md`). -/
@[step]
theorem chrono.offset.utc.Utc.now_spec :
    chrono.offset.utc.Utc.now ⦃ (result :
      chrono.datetime.DateTime chrono.offset.utc.Utc chrono.offset.utc.Utc) =>
      result = Defs.Annotated.utcNow ⦄ := by
  simp only [chrono.offset.utc.Utc.now, Defs.Annotated.utcNow, WP.spec_ok]

/-- **Spec theorem for the model of `chrono::DateTime::to_rfc3339`** (lemma for AN03, not a step
lemma, not restated)

For any time zone instance whose `Offset::fix` model returns `ok off` on the stored offset, the
model returns `ExtModel.rfc3339 self.dtUtc off` (the model in `FunsExternal.lean`: `fix` of
`self.dtOffset` through the instance, then `ok (ExtModel.rfc3339 self.dtUtc off)`; Rust
`datetime/mod.rs` lines 634–642, `self.offset.fix()` at lines 590 and 638). Nothing else: no law of
`ExtModel.rfc3339` (no injectivity, length or format fact; human decision AND7).

**The premise** (lead decisions ANSD4, generic over the instance, and ANSD5, the equation premise
kept). The model's only failure is a failing `fix`. In Rust `Offset::fix` returns a `FixedOffset`,
but `Offset` is a public trait that is not sealed (`offset/mod.rs` line 291), so the `fix` of a
user's implementation may panic; chrono's own offsets cannot, nor can the instance AN03 passes,
`Offset for Utc` (`FixedOffset::east_opt(0).unwrap()`, `offset/utc.rs` lines 136–140; `east_opt`
accepts `0`, `offset/fixed.rs` lines 62–68), whose model returns `ok 0` (`fix_spec`). The premise is
the weakest only among premises that need no law of `ExtModel.rfc3339` (AND7): the exact condition
for this conclusion would be `∃ off', offsetTimeZoneInst.OffsetInst.fix self.dtOffset = ok off' ∧`
`ExtModel.rfc3339 self.dtUtc off' = ExtModel.rfc3339 self.dtUtc off`.

**Not a step lemma** (lead decision ANSD6; no `@[step]`): it takes the instance's behaviour as a
hypothesis, as the generic lemmas of `formal/proofs/Proofs/External/Std.lean` do (the behaviour of a
trait instance is a hypothesis), so `step*` could not discharge it automatically. A prover applies
it by hand, e.g. for the `Utc` instance of AN03 with `h_fix := rfl` (the `fix` model of `Utc`
reduces to `ok { offsetLocalMinusUtc := 0#i32 }`) or with `fix_spec`.

Stated exceptions of the model: the text is the opaque `ExtModel.rfc3339`, and the allocation of the
`String` (capacity 32, line 636) is not modelled. -/
theorem chrono.datetime.DateTime.to_rfc3339_spec {Tz Clause0_Offset : Type}
    (offsetTimeZoneInst : rmcp.chrono.offset.TimeZone Tz Clause0_Offset)
    (self : chrono.datetime.DateTime Tz Clause0_Offset) (off : chrono.offset.fixed.FixedOffset)
    (h_fix : offsetTimeZoneInst.OffsetInst.fix self.dtOffset = ok off) :
    chrono.datetime.DateTime.to_rfc3339 offsetTimeZoneInst self ⦃ (result : String) =>
      result = ExtModel.rfc3339 self.dtUtc off ⦄ := by
  simp only [chrono.datetime.DateTime.to_rfc3339, h_fix, bind_ok, WP.spec_ok]

/-- **Spec theorem for the model of `Offset::fix` of `chrono::Utc`** (step lemma for AN03, not
restated)

The offset `0`: `FixedOffset::east_opt(0).unwrap()` (`offset/utc.rs` lines 136–140; `east_opt`
accepts `0`, `offset/fixed.rs` lines 62–68, so the `unwrap` never panics). The model is exact. -/
@[step]
theorem chrono.offset.utc.Utc.Insts.ChronoOffsetOffset.fix_spec (self : chrono.offset.utc.Utc) :
    chrono.offset.utc.Utc.Insts.ChronoOffsetOffset.fix self ⦃
      (result : chrono.offset.fixed.FixedOffset) =>
      result = { offsetLocalMinusUtc := 0#i32 } ⦄ := by
  simp only [chrono.offset.utc.Utc.Insts.ChronoOffsetOffset.fix, WP.spec_ok]

/-- **Spec theorem for the model of `Clone` of `chrono::Utc`** (step lemma, not restated)

The value itself: the derived `Clone` of the unit struct `Utc` (`offset/utc.rs` lines 43–52).
Reached as a field of the instances `Offset for Utc` and `TimeZone for Utc`. The model is exact. As
`Utc` has one value, the conclusion `result = self` holds of every value of the type: the lemma's
only content is that the model returns `ok` (no failure). -/
@[step]
theorem chrono.offset.utc.Utc.Insts.CoreCloneClone.clone_spec (self : chrono.offset.utc.Utc) :
    chrono.offset.utc.Utc.Insts.CoreCloneClone.clone self ⦃ (result : chrono.offset.utc.Utc) =>
      result = self ⦄ := by
  simp only [chrono.offset.utc.Utc.Insts.CoreCloneClone.clone, WP.spec_ok]

/-- **Spec theorem for the model of `Debug::fmt` of `chrono::Utc`** (step lemma, not restated)

The model returns `Ok(())` and the formatter unchanged. **The model is total, not exact** (a stated
exception of the trusted base, "`Debug` of `chrono::Utc`", `formal/docs/TRUSTED_BASE.md`): chrono
writes the text `Z` (`write!(f, "Z")`, `offset/utc.rs` lines 142–146), which the model does not (the
Aeneas `core::fmt::Formatter` is opaque); and Rust's `write!` returns `Err(fmt::Error)` when the
formatter's sink fails, whereas the model always returns `Ok(())`. This lemma states what the model
returns, not what Rust writes. Reached only as a field of the instance `Offset for Utc` (the `Debug`
supertrait); no target calls it. -/
@[step]
theorem chrono.offset.utc.Utc.Insts.CoreFmtDebug.fmt_spec (self : chrono.offset.utc.Utc)
    (f : core.fmt.Formatter) :
    chrono.offset.utc.Utc.Insts.CoreFmtDebug.fmt self f ⦃
      (result : (core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) =>
      result = (core.result.Result.Ok (), f) ⦄ := by
  simp only [chrono.offset.utc.Utc.Insts.CoreFmtDebug.fmt, WP.spec_ok]

/-- **Spec theorem for the model of `TimeZone::from_offset` of `chrono::Utc`** (step lemma, not
restated)

`Utc` (`offset/utc.rs` lines 117–119). Reached as a field of the instance `TimeZone for Utc`. The
model is exact. As `Utc` has one value, the lemma's only content is that the model returns `ok` (no
failure). Binder `_state`: the Rust parameter name exactly (`fn from_offset(_state: &Utc)`, line
117; the model's binder is `_state`; lead decision ANSD7). -/
@[step]
theorem chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.from_offset_spec
    (_state : chrono.offset.utc.Utc) :
    chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.from_offset _state ⦃
      (result : chrono.offset.utc.Utc) => result = {} ⦄ := by
  simp only [chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.from_offset, WP.spec_ok]

/-- **Spec theorem for the model of `TimeZone::offset_from_local_date` of `chrono::Utc`** (step
lemma, not restated)

`LocalResult::Single(Utc)` (`offset/utc.rs` lines 121–123; `MappedLocalTime` is an alias of
`LocalResult`, `offset/mod.rs` line 77). Reached as a field of the instance `TimeZone for Utc`. The
model is exact. Binder `_local`: the Rust parameter name (`local` is a Lean keyword; lead decision
ANSD7). -/
@[step]
theorem chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_local_date_spec
    (self : chrono.offset.utc.Utc) (_local : chrono.naive.date.NaiveDate) :
    chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_local_date self _local ⦃
      (result : chrono.offset.LocalResult chrono.offset.utc.Utc) =>
      result = chrono.offset.LocalResult.Single {} ⦄ := by
  simp only [chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_local_date,
    WP.spec_ok]

/-- **Spec theorem for the model of `TimeZone::offset_from_local_datetime` of `chrono::Utc`** (step
lemma, not restated)

`LocalResult::Single(Utc)` (`offset/utc.rs` lines 124–126). Reached as a field of the instance
`TimeZone for Utc`. The model is exact. Binder `_local`: the Rust parameter name (`local` is a Lean
keyword; lead decision ANSD7). -/
@[step]
theorem chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_local_datetime_spec
    (self : chrono.offset.utc.Utc) (_local : chrono.naive.datetime.NaiveDateTime) :
    chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_local_datetime self _local ⦃
      (result : chrono.offset.LocalResult chrono.offset.utc.Utc) =>
      result = chrono.offset.LocalResult.Single {} ⦄ := by
  simp only [chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_local_datetime,
    WP.spec_ok]

/-- **Spec theorem for the model of `TimeZone::offset_from_utc_date` of `chrono::Utc`** (step lemma,
not restated)

`Utc` (`offset/utc.rs` lines 128–130). Reached as a field of the instance `TimeZone for Utc`. The
model is exact. As `Utc` has one value, the lemma's only content is that the model returns `ok` (no
failure). Binder `_utc`: the Rust parameter name exactly, as `_local` in the two
`offset_from_local_*` lemmas (lead decision ANSD7). -/
@[step]
theorem chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_utc_date_spec
    (self : chrono.offset.utc.Utc) (_utc : chrono.naive.date.NaiveDate) :
    chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_utc_date self _utc ⦃
      (result : chrono.offset.utc.Utc) => result = {} ⦄ := by
  simp only [chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_utc_date,
    WP.spec_ok]

/-- **Spec theorem for the model of `TimeZone::offset_from_utc_datetime` of `chrono::Utc`** (step
lemma, not restated)

`Utc` (`offset/utc.rs` lines 131–133). Reached as a field of the instance `TimeZone for Utc`. The
model is exact. As `Utc` has one value, the lemma's only content is that the model returns `ok` (no
failure). Binder `_utc`: the Rust parameter name exactly, as `_local` in the two
`offset_from_local_*` lemmas (lead decision ANSD7). -/
@[step]
theorem chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_utc_datetime_spec
    (self : chrono.offset.utc.Utc) (_utc : chrono.naive.datetime.NaiveDateTime) :
    chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_utc_datetime self _utc ⦃
      (result : chrono.offset.utc.Utc) => result = {} ⦄ := by
  simp only [chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_utc_datetime,
    WP.spec_ok]
