/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal

@[expose] public section

/-!
# Definitions for the statements of `model/annotated.rs` (AN01–AN05)

Signed off by the spec owner (Hoang Le Truong) on 2026-12-06 (decision ANS1) together with the 22
statements (the signed-off file had sha256
`47df327fde80a7ea0e0a6492e3388120c9604ff6cfbebd864ab80571ea54d9bd`; only this paragraph and, by
decision CP1 (2026-12-11), the chrono version in "Line citations" have changed since); drafted by AI
(Claude Code `mcp-spec`, `claude-opus-5-5`) for the specification stage of
`crates/rmcp/src/model/annotated.rs` (round 1; docstring revised in rounds 2, 3 and 5 and in the fix
of round 5 (rewrapping only), the definition unchanged; name `utcNow`: lead decision ANSD1).
Imported by the root `Defs.lean`. The statement that uses it is AN04 in
`formal/specs/Specs/Model/Annotated.lean` (top-level), with the step lemma
`chrono.offset.utc.Utc.now_spec` in `formal/proofs/Proofs/External/Chrono.lean`; the proofs in
`formal/proofs/Proofs/Model/Annotated.lean`.

One definition: the value of the model of `chrono::Utc::now` (`chrono.offset.utc.Utc.now`,
`formal/trusted/Rmcp/FunsExternal.lean`, section "`annotated.rs` builders"), which the top-level
statement AN04 `Annotations::with_timestamp_now` (upstream `annotated.rs` lines 65–67, the `Source:`
lines of `Rmcp/Funs.lean`) is written in, so that AN04 names no intermediate function (human
decision AND7b), and which the unrestated step lemma `chrono.offset.utc.Utc.now_spec` concludes.

**Clock rule** (human decisions AND7, AND7a, AND7b, AND7c; `formal/docs/TRUSTED_BASE.md`, "Review
rules", paragraph "Extension"). Of the restricted names (`with_timestamp_now`, `Utc::now`,
`ExtModel.nowMs`, `ExtModel.nowSubmilliNanos`), `utcNow` names only `ExtModel.nowMs` and
`ExtModel.nowSubmilliNanos`; any mention of `utcNow` counts as a mention of both. Only the spec
theorem of AN04, its restatement and the step lemma `chrono.offset.utc.Utc.now_spec` may mention it.
No statement has a premise or conclusion about its value, and none relates two calls of
`with_timestamp_now` or `Utc::now`.

**Line citations.** `chrono 0.4.46` (pinned in `PINNED_DEPS`), files under `chrono-0.4.46/src/`.
-/

namespace Defs.Annotated

open Aeneas.Std

/-- **The value of the model of `Utc::now`**: the `DateTime<Utc>` of the one clock reading of the
model, with the Unix timestamp `nowMs / 1000` (floor division; Lean's `/` on `Int` rounds towards
negative infinity for the positive divisor `1000`), the sub-second nanoseconds
`(nowMs % 1000) * 1_000_000 + nowSubmilliNanos` (below `1_000_000_000`, since `nowMs % 1000` is in
`0..1000` and `nowSubmilliNanos < 1_000_000`) and the offset `Utc`.

Rust: `Utc::now()` (`offset/utc.rs` lines 95–99, the non-wasm branch) reads `SystemTime::now()`,
takes the duration since the Unix epoch and returns `DateTime::from_timestamp(secs, subsec_nanos)`
with the offset `Utc`; `nowMs` is that reading's `timestamp_millis()`
(`timestamp() * 1000 + timestamp_subsec_millis()`, `datetime/mod.rs` lines 231–234), from which the
timestamp and the milliseconds of the sub-second part are recovered exactly, and `nowSubmilliNanos`
is the rest (`timestamp_subsec_nanos() % 1_000_000`).

This is the expression of the model `chrono.offset.utc.Utc.now` (the step lemma
`chrono.offset.utc.Utc.now_spec` says the model returns it). One-reading caveat: in Rust each call
of `Utc::now` reads the clock anew; the model has one reading, so this one value stands for every
call, and no statement may relate two calls. Inherited exception (K) of a statement that uses this
value (not a premise; exception (K) of the `request_state.rs` table of `formal/specs/README.md`,
stated exception "Clock" of `formal/docs/TRUSTED_BASE.md`): `Utc::now` panics if the system clock is
before 1970 or outside chrono's range (`offset/utc.rs` lines 96–98:
`expect("system time before Unix epoch")` and `from_timestamp(..).unwrap()`), whereas its model
always returns this value, so such a statement promises a result where Rust panics. -/
def utcNow : chrono.datetime.DateTime chrono.offset.utc.Utc chrono.offset.utc.Utc :=
  { dtUtc := { utcTimestamp := ExtModel.nowMs.val / 1000
               utcSubsecNanos := (ExtModel.nowMs.val % 1000).toNat * 1000000
                 + ExtModel.nowSubmilliNanos.val }
    dtOffset := {} }

end Defs.Annotated
