/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Defs.CodecState

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Defs.CodecState (CodecValid sealAt)
open rmcp.model.request_state (RequestStateCodec)

/-- For a content of n bytes, where 2 × n + 512 is not more than the longest Rust string, and a
codec that is in order, sealing the request state does not panic: `seal` ends and returns exactly
the token that `sealAt`, the Lean model of the private function `seal_at`, gives for this content,
without associated data and without an expiry. In order means, for a codec with a key ring, that the
key ids are all different and have 1 to 255 bytes, that every key has at least 32 bytes, and that
the ids used for sealing and as fallbacks belong to keys. The time is one reading of the clock: the
claim says nothing about two calls, which in Rust read different times. Not covered: a system clock
before 1970 or outside the range of `chrono`, where Rust panics (for `open` even for a malformed
token, as the clock is read first), and an HMAC transcript of 2^61 − 64 bytes or more or a key of
2^61 bytes or more. This is about a translated copy of the SDK's code with some changes; that the
copy behaves the same is tested, not proved. What holds for every claim, such as what is assumed
about other libraries, is listed in `formal/SPEC/README.md`. -/
theorem Theorems.request_state.RequestStateCodec.seal_of_length_le (self : RequestStateCodec)
    (payload : Slice Std.U8)
    (h_valid : CodecValid self)
    (h_length : 2 * payload.val.length + 512 ≤ ExtModel.maxStringBytes) :
    rmcp.model.request_state.RequestStateCodec.seal self payload ⦃ (result : String) =>
      sealAt self payload.val [] none ExtModel.nowMs.val = some (ExtModel.utf8 result) ⦄ := sorry
