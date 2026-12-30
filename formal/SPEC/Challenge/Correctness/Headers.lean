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

/-- A text that the SDK encodes for an HTTP header comes back unchanged: `encode_header_value`
succeeds, and `decode_header_value` makes exactly the original text from the result. It is assumed
that the encoded text is not too long for a Rust string. Header values that were made in another way
are not covered. This is about a translated copy of the SDK's code with some changes; that the copy
behaves the same is tested, not proved. What holds for every claim, such as what is assumed about
other libraries, is listed in `formal/SPEC/README.md`. -/
theorem Theorems.mcp_headers.decode_header_value_encode_header_value (value : Str) (v : String)
    (h_value : value.val = utf8Bytes v) (h_fits : EncodeFits value.val) :
    rmcp.transport.common.mcp_headers.encode_header_value value ⦃ (encoded : String) =>
      (∃ s : Str, s.val = utf8Bytes encoded) ∧
      ∀ s : Str, s.val = utf8Bytes encoded →
        rmcp.transport.common.mcp_headers.decode_header_value s ⦃ (result : Option String) =>
          result = some v ⦄ ⦄ := sorry
