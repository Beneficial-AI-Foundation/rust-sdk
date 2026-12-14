/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Defs.Bytes

@[expose] public section

/-!
# Definitions for the top-level statements of the synchronous `handler/server` code (HS01–HS15)

Signed off by the spec owner (Hoang Le Truong) on 2026-12-08 (decision HSS1) together with the 32
statements (the signed-off file had sha256
`ae976a20677136f2397f4e54de870fbf926c2c363c978ec74480d75b35e57f0e`; only this module docstring has
changed since, its new text signed off on 2026-12-08, decision HSS2); drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) for the specification
stage of the `handler/server` cycle (round 1, revised in round 3; targets of human decision HSD1).
Imported by the root `Defs.lean`. The statements are in
`formal/specs/Specs/Handler/Server/ToolNameValidation.lean` (HS01, top-level) and
`formal/proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean` (HS02, internal); the proofs
in `formal/proofs/Proofs/Handler/Server/ToolNameValidation.lean`.

The vocabulary of the one top-level statement that needs a definition, HS01
`validate_and_warn_tool_name` (`crates/rmcp/src/handler/server/tool_name_validation.rs` lines
123–132 at `7caec76`): the characters a tool name may contain and the validity of a name, written
from the Rust source (the module doc, lines 3–7, the literal of the allowed set, lines 72–75, and
the checks of `validate_tool_name`, lines 32–44, 70–96 and 100–105), not copied from the trusted
model `ExtModel.toolNameAllowedByte`. The internal statement HS02 uses `toolNameChars` from this
file (not `isValidToolName`). The definitions used only by internal statements (HS04, HS04a–HS04d,
HS15) are in `formal/proofs/Proofs/Defs/Handler.lean` (human decision 2026-11-24), moved there
unchanged from the signed-off draft. Plain definitions only.
-/

/-!
Note (added after sign-off, decision TRRD11, 2026-12-14; the signed-off module docstring above and
the definitions are unchanged): TRR03 `ToolRouter::add_route` calls HS01, so since the `ToolRouter`
cycle HS01 is an intermediate function and its statement is restated, unchanged, in
`formal/proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean`; the file
`formal/specs/Specs/Handler/Server/ToolNameValidation.lean` named above is removed. `toolNameChars`
and `isValidToolName` are thus used only by internal statements and stay in this file as an
exception (as `TranscriptV1Fits`, `formal/CONTRIBUTING.md`).
-/

open Aeneas Aeneas.Std

namespace Defs.Handler

/-- **The bytes a tool name may contain**: the UTF-8 bytes of the literal
`"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-"` that `validate_tool_name`
collects into its set of valid characters (`tool_name_validation.rs` lines 72–75; the module doc,
lines 5–6: ASCII letters, digits, `_`, `-`, `.`). All of them are ASCII, so each is one byte. -/
def toolNameChars : List U8 :=
  utf8Bytes "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-"

/-- **A valid tool name**, given by its bytes (the `&str` `name`): not empty (line 32), at most 128
bytes (`name.len() > 128` is rejected, line 36; `str::len` counts bytes, not characters), and every
byte one of `toolNameChars` (lines 70–96). For a UTF-8 name (every Rust `&str`) the last clause is
"every character is an ASCII letter, a digit, `_`, `-` or `.`": an allowed character is one ASCII
byte, and every byte of a multi-byte character is at least 128, so outside the set. On a valid name
bytes and characters coincide, so the byte count of the length check decides validity exactly as a
character count would (it matters only for which warning an invalid name gets, recorded behaviour
HSR1). Spaces and commas are not in the set, so a name containing one is not valid, although the
comment at line 46 calls them "warnings, not validation failures" (HSR3); a leading or trailing
`-` or `.` is allowed (only a warning, lines 55–68). The second length check (lines 100–105) adds
nothing: it is reached only for a non-empty name of at most 128 bytes (HSR2). -/
def isValidToolName (bytes : List U8) : Bool :=
  !bytes.isEmpty && decide (bytes.length ≤ 128) && bytes.all (fun b => decide (b ∈ toolNameChars))

end Defs.Handler
