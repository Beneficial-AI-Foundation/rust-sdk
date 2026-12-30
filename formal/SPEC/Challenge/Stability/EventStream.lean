/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Proofs.Defs.Sse

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open rmcp.transport.common.client_side_sse (SseEventSizeLimiter)

/-- The client's limiter for the size of server-sent events does not panic. For every state of the
limiter and every piece of the stream, `observe` ends without a panic, and its answer and its new
state are those of a short definition in Lean that goes through the bytes one by one. It adds, for
each finished line of the current event that is not a comment, its bytes plus one; the empty line
that ends an event starts the count again. The bytes of a line that is not finished count as well.
The asynchronous code that calls the limiter is not covered. This is about the SDK's own code,
translated to Lean. What holds for every claim, such as what is assumed about other libraries, is
listed in `formal/SPEC/README.md`. -/
theorem Theorems.client_side_sse.SseEventSizeLimiter.observe (self : SseEventSizeLimiter)
    (chunk : Slice U8) :
    rmcp.transport.common.client_side_sse.SseEventSizeLimiter.observe self chunk ⦃
      (result : core.result.Result Unit Unit × SseEventSizeLimiter) =>
      Defs.Sse.ofLimiter result.2 =
        (Defs.Sse.observe Usize.max (Defs.Sse.ofLimiter self) chunk.val).state ∧
      result.1 = Defs.Sse.toResult
        (Defs.Sse.observe Usize.max (Defs.Sse.ofLimiter self) chunk.val).ok ⦄ := sorry

/-- Accepting a piece of the stream never takes a server-sent event over the size limit. If the
counted size is within the limit before the piece and the limiter accepts the piece, the counted
size is within the limit afterwards, and the limit has not changed. The counted size is made up of
the lengths of the lines, not of the raw bytes; `observe` says more about it. The asynchronous code
that calls the limiter is not covered. This is about the SDK's own code, translated to Lean. What
holds for every claim, such as what is assumed about other libraries, is listed in
`formal/SPEC/README.md`. -/
theorem Theorems.client_side_sse.SseEventSizeLimiter.max_size_eq_and_satAdd_le_of_observe_eq_ok
    (self self' : SseEventSizeLimiter)
    (chunk : Slice U8)
    (h_bound :
      Defs.Sse.satAdd Usize.max self.retained_size.val self.line_size.val ≤ self.max_size.val)
    (h_ok : rmcp.transport.common.client_side_sse.SseEventSizeLimiter.observe self chunk =
      ok (.Ok (), self')) :
    self'.max_size = self.max_size ∧
    Defs.Sse.satAdd Usize.max self'.retained_size.val self'.line_size.val ≤
      self'.max_size.val := sorry

/-- How the network cuts the stream into pieces makes no difference for the limit on the size of a
server-sent event. One piece gets the same answer, and leaves the limiter in the same state, as its
two parts one after the other. If the first part is already refused, so is the whole piece, with the
same state. The asynchronous code that calls the limiter is not covered. This is about the SDK's own
code, translated to Lean. What holds for every claim, such as what is assumed about other libraries,
is listed in `formal/SPEC/README.md`. -/
theorem Theorems.client_side_sse.SseEventSizeLimiter.observe_append (self : SseEventSizeLimiter)
    (a b ab : Slice U8)
    (h_ab : ab.val = a.val ++ b.val) :
    rmcp.transport.common.client_side_sse.SseEventSizeLimiter.observe self ab = (do
      let (r, s) ← rmcp.transport.common.client_side_sse.SseEventSizeLimiter.observe self a
      match r with
      | .Ok () => rmcp.transport.common.client_side_sse.SseEventSizeLimiter.observe s b
      | .Err () => ok (.Err (), s)) := sorry
