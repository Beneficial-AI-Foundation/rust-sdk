/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Defs.CodecState

open Aeneas Aeneas.Std Result
open Defs.CodecState (CodecValid sealAt)
open rmcp.model.request_state (RequestStateCodec)

/-- Sealing a request state does not panic. For a content of n bytes, where 2 × n + 512 is not more
than the longest Rust string, `seal` ends and returns exactly the token that its specification gives
for this content, without associated data and without an expiry. It is assumed that the clock can be
read and that the codec is in order. For a codec with a key ring this means that the key ids are all
different and have 1 to 255 bytes, that every key has at least 32 bytes, and that the ids used for
sealing and as fallbacks belong to keys. This is about a translated copy of the SDK's code with some
changes; that the copy behaves the same is tested, not proved. -/
theorem Theorems.request_state.RequestStateCodec.seal_of_length_le (self : RequestStateCodec)
    (payload : Slice Std.U8)
    (h_valid : CodecValid self)
    (h_length : 2 * payload.val.length + 512 ≤ ExtModel.maxStringBytes) :
    rmcp.model.request_state.RequestStateCodec.seal self payload ⦃ (result : String) =>
      sealAt self payload.val [] none ExtModel.nowMs.val = some (ExtModel.utf8 result) ⦄ := sorry
