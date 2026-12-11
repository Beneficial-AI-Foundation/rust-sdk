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
# Definitions for the top-level statements of the SSE retry policies (TR30, TR31)

Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`, drafter B) on 2026-12-10 for the
specification stage of the `transport/` cycle (round 1; targets of human decision TRD1). Signed off
by the spec owner on 2026-12-10 (TRD16). Imported from the `Defs` root since the sign-off. The
statements that use it (TR30 and TR31, top-level) are proved in
`formal/proofs/Proofs/Transport/TransportClient.lean` and restated in
`formal/specs/Specs/Transport/Common/ClientSideSse.lean`.

The delay that `ExponentialBackoff::retry` (TR31,
`crates/rmcp/src/transport/common/client_side_sse.rs` lines 229–247 at upstream `7caec76`,
unmodified; the method lines 230–246) returns, written as a number of nanoseconds: a `Duration` is
determined by its nanosecond count (`as_nanos`, `secs * 10^9 + nanos` with `nanos < 10^9`), so a
statement that gives the count of a result gives the result. Plain definitions only, written from
the Rust sources (`rust-src` of `nightly-2026-11-25`, `library/core/src/time.rs` and
`library/core/src/num/uint_macros.rs`), not copied from the trusted models
(`core.time.Duration.saturating_mul`, `ExtModel.saturatingPowU32`). TR30 uses only
`retryLimitReached`; the other top-level statements of drafter B (TR32–TR37, TR44) need no
definition of this module (TR35 and TR37 use `Defs.Skill.UsizeFits`).
-/

open Aeneas Aeneas.Std

namespace Defs.TransportClient

/-- **The attempt limit of a retry policy is reached** for attempt `n`: there is a limit `m`
(`max_times = Some(m)`) and `n ≥ m` (`client_side_sse.rs` lines 181–185 for `FixedInterval` and
231–235 for `ExponentialBackoff`: `if let Some(max_times) = self.max_times && current_times >=
max_times { return None; }`). No limit is never reached; the limit `0` is reached at once. -/
def retryLimitReached (maxTimes : Option Nat) (n : Nat) : Bool :=
  match maxTimes with
  | some m => decide (m ≤ n)
  | none => false

/-- **The length of a `Duration` in nanoseconds**: `secs * 10^9 + nanos`, `Duration::as_nanos`
(`core/src/time.rs` lines 721–723; the fields `secs: u64` and `nanos`, always below
`NANOS_PER_SEC = 10^9`, lines 83–86). Two `Duration`s with the same count are equal (the
nanoseconds are below `10^9`, `core.time.Duration.nanos_lt`). -/
def durationNanos (d : core.time.Duration) : Nat :=
  d.secs.val * 1000000000 + d.nanos.val

/-- **`Duration::MAX` in nanoseconds**: `u64::MAX` seconds and `NANOS_PER_SEC - 1` nanoseconds
(`core/src/time.rs` line 252), `(2^64 - 1) * 10^9 + 999_999_999`. -/
def maxDurationNanos : Nat := (2 ^ 64 - 1) * 1000000000 + 999999999

/-- **The multiplier of attempt `n`**: `2u32.saturating_pow(n as u32)` (`client_side_sse.rs`
line 240). The cast `n as u32` keeps the low 32 bits of the `usize` (Rust reference, "Numeric
cast": casting to a smaller integer truncates), so the exponent is `n % 2^32`; `saturating_pow`
is `checked_pow` or `u32::MAX` (`core/src/num/uint_macros.rs` lines 2725–2730), and `2^e`
fits in a `u32` exactly when `e < 32`. So the multiplier is `2^(n % 2^32)` below 32 and
`u32::MAX = 2^32 - 1` (not `2^32`) from 32 on, and it falls back to `1` at `n = 2^32` (recorded
behaviour TRSR-B1). -/
def backoffMultiplier (n : Nat) : Nat :=
  if n % 2 ^ 32 < 32 then 2 ^ (n % 2 ^ 32) else 2 ^ 32 - 1

/-- **The delay of `ExponentialBackoff::retry` for attempt `n`**, in nanoseconds, when the attempt
limit does not apply (`client_side_sse.rs` lines 240–245): the base duration times the
multiplier (`backoffMultiplier`), saturated at `Duration::MAX` (`Duration::saturating_mul`,
`core/src/time.rs` lines 903–908: the product, or `Duration::MAX` when its seconds exceed
`u64::MAX`, which is when the nanosecond count exceeds `maxDurationNanos`), then, with a
`max_delay`, the smaller of the two (`Ord::min`, `core/src/cmp.rs` lines 1137–1142, on the
derived order of `Duration`, line 81, which is the order of the nanosecond counts). -/
def backoffDelayNanos (base : core.time.Duration) (maxDelay : Option core.time.Duration)
    (n : Nat) : Nat :=
  let delay := min (durationNanos base * backoffMultiplier n) maxDurationNanos
  match maxDelay with
  | none => delay
  | some m => min delay (durationNanos m)

end Defs.TransportClient
