/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open rmcp
open rmcp.model.SubscriptionFilter (supported_by intersection is_subset_of)

/-- Every JSON-RPC message counts as exactly one of four things: a request, a response, a
notification or an error. For each message, exactly one of the functions `into_request`,
`into_response`, `into_notification` and `into_error` returns a value, and none of them panics. How
messages are read from JSON is not covered. This is about the SDK's own code, translated to Lean.
What holds for every claim, such as what is assumed about other libraries, is listed in
`formal/SPEC/README.md`. -/
theorem Theorems.model.JsonRpcMessage.exactly_one_some
    {Req Resp Noti : Type} (self : model.JsonRpcMessage Req Resp Noti) :
    (do
      let a ← rmcp.model.JsonRpcMessage.into_request self
      let b ← rmcp.model.JsonRpcMessage.into_response self
      let c ← rmcp.model.JsonRpcMessage.into_notification self
      let d ← rmcp.model.JsonRpcMessage.into_error self
      ok [a.isSome, b.isSome, c.isSome, d.isSome])
      ⦃ (result : List Bool) => result.count true = 1 ⦄ := sorry

/-- The filter that the server accepts for a subscription (`subscriptions/listen`) is never wider
than what the client asked for, and never wider than the part of it that the server supports. This
holds for every requested filter, every filter that the program chooses and all capabilities of the
server; "not wider" is the answer of the function `is_subset_of`. The claim is about this
calculation, not about sending the filter or the later notifications. This is about a translated
copy of the SDK's code with some changes; that the copy behaves the same is tested, not proved. What
holds for every claim, such as what is assumed about other libraries, is listed in
`formal/SPEC/README.md`. -/
theorem Theorems.model.SubscriptionFilter.listen_accepted_is_subset_of
    (requested candidate : model.SubscriptionFilter)
    (capabilities : model.capabilities.ServerCapabilities) :
    (do
      let advertised ← supported_by requested capabilities
      let handler_accepted ← intersection requested candidate
      let accepted ← intersection handler_accepted advertised
      let to_requested ← is_subset_of accepted requested
      let to_advertised ← is_subset_of accepted advertised
      ok (to_requested, to_advertised)) = ok (true, true) := sorry
