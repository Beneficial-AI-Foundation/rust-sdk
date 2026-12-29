/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Defs.CodecState

open Aeneas Aeneas.Std Result
open Defs.CodecState (openAt resultBytes strBytes FallbacksKnownForToken)
open rmcp.model.request_state (RequestStateCodec RequestStateError)

/-- A sealed request state, which a client keeps for the server and sends back, is opened only if it
passes all checks. `open` returns the content exactly when the token has the form `rs1.…` or `rs2.…`
with well-formed parts, its HMAC-SHA256 tag is right, with empty associated data, under a key that
the codec accepts for this token, and it has not expired at the time read from the clock. Otherwise
it returns the error of the first check that failed. It does not panic, if the clock can be read
and, for an `rs1` token, every fallback key id of the codec belongs to one of its keys. HMAC-SHA256
is taken as given: that nobody without the key can make a right tag is not proved. This is about a
translated copy of the SDK's code with some changes; that the copy behaves the same is tested, not
proved. -/
theorem Theorems.request_state.RequestStateCodec.open (self : RequestStateCodec) (sealed : Str)
    (h_fallbacks : FallbacksKnownForToken self (strBytes sealed)) :
    rmcp.model.request_state.RequestStateCodec.open self sealed ⦃
      (result : core.result.Result (alloc.vec.Vec Std.U8) RequestStateError) =>
      resultBytes result = openAt self (strBytes sealed) [] ExtModel.nowMs.val ⦄ := sorry
