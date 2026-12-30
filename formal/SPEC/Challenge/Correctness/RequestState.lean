/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Defs.CodecState

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Defs.Wire
open Defs.CodecState (CodecValid sealExpiry SealFits resultBytes)
open rmcp.model.request_state (SealOptions RequestStateCodec RequestStateError)

/-- What was sealed comes back unchanged. If a codec seals a request state and the same codec opens
the token with the same associated data before it has expired, the result is exactly the original
content, and neither step panics. This is about the internal functions `seal_at` and `open_at`,
which are told the time. For a codec with a key ring it is assumed that the key ids are all
different and have 1 to 255 bytes, that every key has at least 32 bytes, that the ids used for
sealing and as fallbacks belong to keys, and that a codec which seals in the form `rs1` has this key
among its fallbacks. The token must not be too long for a Rust string. This is about a translated
copy of the SDK's code with some changes; that the copy behaves the same is tested, not proved. What
holds for every claim, such as what is assumed about other libraries, is listed in
`formal/SPEC/README.md`. -/
theorem Theorems.request_state.RequestStateCodec.seal_at_roundtrip (self : RequestStateCodec)
    (payload : Slice Std.U8)
    (options : SealOptions) (now now' : Std.I64)
    (h_valid : CodecValid self)
    (h_rs1 : ∀ keys kid rs1_fallbacks, self.keys = .Ring keys (.Rs1 kid) rs1_fallbacks →
      kid ∈ rs1_fallbacks.val)
    (h_fits : SealFits self payload.val.length options.associated_data.val.length)
    (h_live : ¬ Expired (sealExpiry options.ttl now.val) now'.val) :
    rmcp.model.request_state.RequestStateCodec.seal_at self payload options now ⦃
      (token : String) =>
      (∃ sealed : Str, (sealed : Slice Std.U8).val = ExtModel.utf8 token) ∧
      ∀ sealed : Str, (sealed : Slice Std.U8).val = ExtModel.utf8 token →
      rmcp.model.request_state.RequestStateCodec.open_at self sealed options.associated_data
        now' ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) RequestStateError) =>
        resultBytes result = .ok payload.val ⦄ ⦄ := sorry
