/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Proofs.Defs.McpHeaders

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.McpHeaders

/-- A text that went through the SDK's encoder for HTTP headers cannot break out of its header line.
Whatever the text is, the result of `encode_header_value` has only printable ASCII characters and
spaces, with no space or tab at either end, so it has no line break and no other control character.
It is assumed that the encoded text is not too long for a Rust string. That every header is made
with this encoder is not part of the claim. This is about a translated copy of the SDK's code with
some changes; that the copy behaves the same is tested, not proved. What holds for every claim, such
as what is assumed about other libraries, is listed in `formal/SPEC/README.md`. -/
theorem Theorems.mcp_headers.isBareHeaderValue_encode_header_value (value : Str)
    (h_fits : EncodeFits value.val) :
    rmcp.transport.common.mcp_headers.encode_header_value value ⦃ (result : String) =>
      IsBareHeaderValue (utf8Bytes result) ∧ IsFieldValue (utf8Bytes result) ⦄ := sorry
