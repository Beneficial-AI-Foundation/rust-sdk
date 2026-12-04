/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal

@[expose] public section

/-!
# Definitions for the tool-call API statements of `model.rs` (D01–D11)

Signed off by the spec owner (Hoang Le Truong) on 2026-12-04 (decision DS1) together with the
statements; drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) for the specification stage
of the tool-call API (after review rounds 1–3), in the draft's section "Definitions", and moved
here unchanged at incorporation. The statements are in `formal/specs/Specs/Model.lean` (section
"Tool-call API (D01–D11)"); the proofs in `formal/proofs/Proofs/Model/ToolCall.lean`.

`JsonTextFits` is the size premise (J) of `CallToolResult::structured` (D04),
`CallToolResult::structured_error` (D05) and of the two compositions that call them: the compact
JSON text of the value (`ExtModel.jsonText`, the model of `prim::value_to_string` of translation
patch 19, hunk H1) fits in a Rust `String`.
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace Defs.ToolCall

/-- **(J) The compact JSON text of a value fits in a Rust `String`**: `ExtModel.jsonText value`
(what `value.to_string()` writes, upstream lines 4325 and 4352; patched `prim::value_to_string`,
lines 3779–3781) has at most `isize::MAX` UTF-8 bytes (`ExtModel.maxStringBytes`), the success
condition of `ExtModel.growString` in the model of `prim::value_to_string`. A float contributes
its opaque text `ExtModel.f64JsonText` of at most `ExtModel.f64JsonTextMaxBytes` = 24 bytes
(decision DD2a), so the property follows from the size of the value with each float counted at 24
bytes, and its negation from the size of the value without its floats; it is computable for
values without floats, and only values within 24 bytes per float of the bound are undetermined.
It is the same proposition as
`Defs.Sampling.MessageFits (ExtModel.jsonText value)`, kept as its own definition (lead
decision). Rust-side context: it fails only for a value holding at least about `isize::MAX / 6`
bytes of strings and keys or about `isize::MAX / 30` values, far beyond the `2^57`-byte address
space of `x86_64-unknown-linux-gnu`. -/
def JsonTextFits (value : serde_json.value.Value) : Prop :=
  (ExtModel.jsonText value).utf8ByteSize ≤ ExtModel.maxStringBytes

end Defs.ToolCall
