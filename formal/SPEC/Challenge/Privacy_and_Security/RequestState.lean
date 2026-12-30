/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Defs.CodecState

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Defs.CodecState (openAt resultBytes strBytes FallbacksKnownForToken)
open rmcp.model.request_state (RequestStateCodec RequestStateError)

/-- A sealed request state, which a client keeps for the server and sends back, is opened only if it
passes all checks. `open` returns the content exactly when the token has the form `rs1.…` or `rs2.…`
with well-formed parts, its HMAC-SHA256 tag is right, with empty associated data, under a key that
the codec accepts for this token, and it has not expired at the time read from the clock. Otherwise
it returns the error of the first check that failed. For an `rs1` token it is assumed that every
fallback key id of the codec belongs to one of its keys. HMAC-SHA256 is taken as given: that nobody
without the key can make a right tag is not proved. The time is one reading of the clock: the claim
says nothing about two calls, which in Rust read different times. Not covered: a system clock before
1970 or outside the range of `chrono`, where Rust panics (for `open` even for a malformed token, as
the clock is read first), and an HMAC transcript of 2^61 − 64 bytes or more or a key of 2^61 bytes
or more. This is about a translated copy of the SDK's code with some changes; that the copy behaves
the same is tested, not proved. What holds for every claim, such as what is assumed about other
libraries, is listed in `formal/SPEC/README.md`. -/
theorem Theorems.request_state.RequestStateCodec.open (self : RequestStateCodec) (sealed : Str)
    (h_fallbacks : FallbacksKnownForToken self (strBytes sealed)) :
    rmcp.model.request_state.RequestStateCodec.open self sealed ⦃
      (result : core.result.Result (alloc.vec.Vec Std.U8) RequestStateError) =>
      resultBytes result = openAt self (strBytes sealed) [] ExtModel.nowMs.val ⦄ := sorry
