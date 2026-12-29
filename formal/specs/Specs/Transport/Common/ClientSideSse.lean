/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Transport.TransportClient

@[expose] public section

/-!
# Public API of `crates/rmcp/src/transport/common/client_side_sse.rs` (TR30–TR34)

The 5 top-level statements, in Rust source order: TR30 `<FixedInterval as SseRetryPolicy>::retry`
(line 180), TR34 `Default for FixedInterval` (line 195), TR33 `Default for ExponentialBackoff` (line
220), TR31 `<ExponentialBackoff as SseRetryPolicy>::retry` (line 230) and TR32 `<NeverRetry as
SseRetryPolicy>::retry` (line 254), all `ORIGINAL`; line numbers are upstream `7caec76`. Definitions
used: `Defs.TransportClient` (`formal/specs/Defs/TransportClient.lean`). The methods of the private
`SseEventSizeLimiter` of the same file (T01–T03) are internal, in
`formal/proofs/Proofs/Internal/Transport/Common/ClientSideSse.lean`.

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| TR30 | `SseRetryPolicy::retry` for `FixedInterval` | `None` when `max_times = Some(m)` and `current_times ≥ m` (`retryLimitReached`), else `Some(duration)`: `Some(0)` never retries, `None` retries forever (TRSR-B3). | none |
| TR34 | `Default for FixedInterval` | No attempt limit, one second. | none |
| TR33 | `Default for ExponentialBackoff` | No attempt limit, base one second, no `max_delay` (TRSR-B2, TRSR-B3). | none |
| TR31 | `SseRetryPolicy::retry` for `ExponentialBackoff` | The limit as TR30; else the base times `2^(current_times mod 2^32)` saturated at `u32::MAX`, saturated at `Duration::MAX`, capped by `max_delay` if set (`backoffDelayNanos`): back to the base at `current_times = 2^32` (TRSR-B1, bug H81); uncapped up to about 136 years for a one-second base (TRSR-B2). | none |
| TR32 | `SseRetryPolicy::retry` for `NeverRetry` | Always `None`. | none |

Each row says that the call does not panic and that its result satisfies the guarantee.

Classification (TRD20): TRSR-B1 is the bug H81 and TRSR-B2 and TRSR-B3 are recorded behaviours, not
bugs (`formal/docs/FINDINGS.md`); the theorem docstrings keep their signed-off wording.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), `overflow-checks=true`, `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`;
until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).

## Not covered

Not translated, so no statement: `BoxedSseResponse` (line 15); `BoundedSseStreamError` (line 21);
`SseEventSizeLimiter::new` (line 38); `BoundedSseByteStream` with its `Stream` impl (from line 99);
`bounded_sse_stream` (line 144) and `is_event_too_large_error` (line 157); the trait
`SseRetryPolicy` itself (line 168; its impls are TR30–TR32); `NeverReconnect` with its
`SseStreamReconnect` impl (from line 260); `ReconnectErrorDisposition` (line 274); the trait
`SseStreamReconnect` (from line 284); `SseAutoReconnectStream` with `new`, `new_after_event_id`,
`never_reconnect`, its state enum and its `Stream` impl (from line 311); and the tests (from line
564). The constants `DEFAULT_MAX_SSE_EVENT_SIZE` (line 18), `FixedInterval::DEFAULT_MIN_DURATION`
(line 191) and `ExponentialBackoff::DEFAULT_DURATION` (line 216) have no statement of their own.
Not covered either: allocation failure.

## Provenance

Each statement was signed off by the spec owner (Hoang Le Truong) on 2026-12-10 (TRD16); the
definitions it names were accepted (TRD17). The statements are byte-identical to the signed-off
drafts (checked mechanically, comments stripped and whitespace normalised). The theorem docstrings
are reproduced unchanged. Each statement is restated as a theorem `Theorems.<module>.<function>`
(`_spec` dropped; `_fail` and `_eq` companions keep their names), proved by the spec theorem in
`formal/proofs/Proofs/Transport/TransportClient.lean` and followed by the assumptions its proof
depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace
of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged, and appear
in Rust source order (TRD23).
-/

open Aeneas Aeneas.Std Result

namespace rmcp.transport.common.client_side_sse

/-- **Spec theorem for `<FixedInterval as SseRetryPolicy>::retry`** (TR30)

`None` when the attempt limit is reached (`max_times = Some(m)` and `current_times ≥ m`), else
`Some(duration)` (`client_side_sse.rs` lines 179–188, the method lines 180–187, the limit test
lines 181–185; `Defs.TransportClient.retryLimitReached`).
So `max_times = Some(0)` never retries, and `None` retries forever (TRSR-B3). No premise. -/
theorem
    _root_.Theorems.client_side_sse.FixedInterval.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry
    (self : FixedInterval) (current_times : Usize) :
    FixedInterval.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry self current_times
      ⦃ (result : Option core.time.Duration) =>
      result = if Defs.TransportClient.retryLimitReached (self.max_times.map (·.val))
          current_times.val then none else some self.duration ⦄ :=
  rmcp.transport.common.client_side_sse.FixedInterval.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry_spec
    self current_times

/--
info: 'Theorems.client_side_sse.FixedInterval.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.client_side_sse.FixedInterval.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry

/-- **Spec theorem for `Default for FixedInterval`** (TR34)

No attempt limit and a duration of one second (`DEFAULT_MIN_DURATION =
Duration::from_millis(1000)`, line 191; `client_side_sse.rs` lines 194–201, the method lines
195–200). No premise. -/
theorem _root_.Theorems.client_side_sse.FixedInterval.Insts.CoreDefaultDefault.default :
    FixedInterval.Insts.CoreDefaultDefault.default ⦃ (result : FixedInterval) =>
      result.max_times = none ∧
      result.duration.secs = 1#u64 ∧ result.duration.nanos = 0#u32 ⦄ :=
  rmcp.transport.common.client_side_sse.FixedInterval.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.client_side_sse.FixedInterval.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.client_side_sse.FixedInterval.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `Default for ExponentialBackoff`** (TR33)

No attempt limit, a base duration of one second (`DEFAULT_DURATION = Duration::from_millis(1000)`,
line 216) and no `max_delay` (`client_side_sse.rs` lines 219–227, the method lines 220–226): retried
forever with a delay that is not capped (TRSR-B2). No premise. -/
theorem _root_.Theorems.client_side_sse.ExponentialBackoff.Insts.CoreDefaultDefault.default :
    ExponentialBackoff.Insts.CoreDefaultDefault.default ⦃ (result : ExponentialBackoff) =>
      result.max_times = none ∧
      result.base_duration.secs = 1#u64 ∧ result.base_duration.nanos = 0#u32 ∧
      result.max_delay = none ⦄ :=
  rmcp.transport.common.client_side_sse.ExponentialBackoff.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.client_side_sse.ExponentialBackoff.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.client_side_sse.ExponentialBackoff.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `<ExponentialBackoff as SseRetryPolicy>::retry`** (TR31)

`None` when the attempt limit is reached, as TR30 (`Some(0)` never retries, `None` retries
forever, TRSR-B3); otherwise `Some(d)` with `d`, in nanoseconds,
`Defs.TransportClient.backoffDelayNanos base_duration max_delay current_times`: the base times
`2^(current_times mod 2^32)` saturated at `u32::MAX`, saturated at `Duration::MAX`, then capped by
`max_delay` if set (`client_side_sse.rs` lines 229–247, the method lines 230–246: the limit test
lines 231–235, the multiplier line 240, the product line 241, the cap lines 242–245). The exponent
is the truncating cast `current_times as u32` (line 240), so the delay drops back to the base at
`current_times = 2^32` (TRSR-B1); without `max_delay` the delay grows to the base times
`u32::MAX = 2^32 − 1`, saturated at `Duration::MAX`: about 136 years for the default base of one
second (TR33) (TRSR-B2).
A `Duration` is determined by its nanosecond count, so this gives the result. No premise. -/
theorem
    _root_.Theorems.client_side_sse.ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry
    (self : ExponentialBackoff) (current_times : Usize) :
    ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry self
      current_times ⦃ (result : Option core.time.Duration) =>
      result.map Defs.TransportClient.durationNanos =
        if Defs.TransportClient.retryLimitReached (self.max_times.map (·.val)) current_times.val
        then none
        else some (Defs.TransportClient.backoffDelayNanos self.base_duration self.max_delay
          current_times.val) ⦄ :=
  rmcp.transport.common.client_side_sse.ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry_spec
    self current_times

/--
info: 'Theorems.client_side_sse.ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.client_side_sse.ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry

/-- **Spec theorem for `<NeverRetry as SseRetryPolicy>::retry`** (TR32)

Always `None` (`client_side_sse.rs` lines 253–257, the method lines 254–256). No premise. -/
theorem
    _root_.Theorems.client_side_sse.NeverRetry.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry
    (self : NeverRetry) (_current_times : Usize) :
    NeverRetry.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry self _current_times
      ⦃ (result : Option core.time.Duration) =>
      result = none ⦄ :=
  rmcp.transport.common.client_side_sse.NeverRetry.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry_spec
    self _current_times

/--
info: 'Theorems.client_side_sse.NeverRetry.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.client_side_sse.NeverRetry.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry

end rmcp.transport.common.client_side_sse
