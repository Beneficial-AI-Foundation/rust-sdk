/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Handler.Server.ToolNameValidation

@[expose] public section

/-!
# Internal spec file for `tool_name_validation.rs` (HS03, HS02)

| ID | Function | Statement | Guarantee | Assumptions |
|---|---|---|---|---|
| HS03 | `ToolNameValidationResult::new` (private) | `ToolNameValidationResult.new_spec` | `{is_valid, warnings}` | none |
| HS02 | `validate_tool_name` (private) | `validate_tool_name_spec` | empty: invalid, `["Tool name cannot be empty"]`; over 128 bytes: invalid, the "exceeds maximum length of 128 characters (current: n)" text with the byte count (H67); else the space, comma, dash, dot warnings in that order, then invalid with the opaque invalid-characters warning (H75) and the "Allowed characters" line if a byte is outside the set, valid otherwise; the second length check is dead (H68) | inherited exception (N) |

The public API of `tool_name_validation.rs` that `formal/specs/` states is its top-level function
HS01 (`formal/specs/Specs/Handler/Server/ToolNameValidation.lean`). Its private helpers HS03
`ToolNameValidationResult::new` (upstream lines 20–24, `ORIGINAL`; called by HS02) and HS02
`validate_tool_name` (lines 27–108; patched lines 26–83, hunk V1 of translation patch 22; called by
HS01) are stated here, signed off by the spec owner (Hoang Le Truong) on 2026-12-08 (decision HSS1)
with their theorem docstrings, which are reproduced unchanged; HS02's keeps its pre-classification
labels "HSR1", "HSR2", "HSR3" (now bugs H67, H68, H69; decision HSS5). HS02 uses
`Defs.Handler.toolNameChars` (`formal/specs/Defs/Handler.lean`). Exception (N), the no-content rule
for `ExtModel.toolNameInvalidCharsMessage` (decisions HSD3, HSD8), the translated configuration and
the items not covered are as in `formal/specs/Specs/Handler/Server/ToolNameValidation.lean`.

## Provenance

*Proofs.* Each statement is restated as the theorem named in its docstring ("Restated as …"), proved
by the spec theorem in `formal/proofs/Proofs/Handler/Server/ToolNameValidation.lean` and followed by
the assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`. The
restatements stay in the namespace of the function (`theorem _root_.Theorems.…`), so that the
statement text is unchanged; statement identity with the signed-off draft (decision HSS1) was
checked mechanically (comments stripped, whitespace normalised).
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

namespace rmcp.handler.server.tool_name_validation

/-- **Spec theorem for
`rmcp::handler::server::tool_name_validation::ToolNameValidationResult::new`** (HS03)

Exactly the struct `{ is_valid, warnings }` of its two arguments (lines 20–24). No premise.
Placement: internal (private; called by HS02). Restated as
`Theorems.tool_name_validation.ToolNameValidationResult.new`. -/
theorem _root_.Theorems.tool_name_validation.ToolNameValidationResult.new
    (is_valid : Bool) (warnings : alloc.vec.Vec String) :
    ToolNameValidationResult.new is_valid warnings ⦃
      (result : ToolNameValidationResult) =>
      result = { is_valid, warnings } ⦄ :=
  rmcp.handler.server.tool_name_validation.ToolNameValidationResult.new_spec is_valid warnings

/--
info: 'Theorems.tool_name_validation.ToolNameValidationResult.new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool_name_validation.ToolNameValidationResult.new

/-- **Spec theorem for `rmcp::handler::server::tool_name_validation::validate_tool_name`** (HS02)

The validity flag and the list of warnings, in the Rust order of checks (lines 27–108; patched
lines 26–83, hunk V1), for a name given by its bytes (`name.val`; no UTF-8 premise: every check is
on bytes):

1. empty name (line 32): invalid, the one warning `"Tool name cannot be empty"`;
2. more than 128 bytes (line 36; `str::len` counts bytes): invalid, the one warning
   `"Tool name exceeds maximum length of 128 characters (current: n)"` with `n` the byte length in
   decimal (lines 39–42; patched `prim::too_long_message`); the text says "characters" but counts
   bytes (recorded behaviour HSR1: 65 `é` give "current: 130");
3. otherwise the pattern warnings, each at most once and in this order: a space anywhere
   (lines 47–49), a comma anywhere (lines 51–53), a leading or trailing `-` (lines 56–61), a leading
   or trailing `.` (lines 63–68) (the `char` tests of hunk V1 are the byte infix, prefix and suffix
   of the one-byte encodings); then
   * if some byte is outside the allowed set (`Defs.Handler.toolNameChars`, lines 70–96): invalid,
     the pattern warnings followed by the invalid-characters warning, which is the opaque
     `ExtModel.toolNameInvalidCharsMessage name.val` (no-content rule, HSD3, HSD8: one text per name
     in the model; in Rust the order of the listed characters follows a fresh `RandomState`, so the
     text can vary between calls), and the fixed `"Allowed characters are: …"` (lines 90–93);
   * else: valid, the pattern warnings (only the dash and dot ones can occur, as a space and a comma
     are outside the set).

The second length check (lines 98–105) can never be taken: it is reached only after the checks of
lines 32 and 36 returned, so for a non-empty name of at most 128 bytes, and its message
`"Tool name length must be between 1 and 128 characters"` is never produced (recorded behaviour
HSR2; the translation keeps the dead branch). Spaces and commas are both a warning and an invalid
character, so a name with one is invalid, contrary to the comment of line 46 ("warnings, not
validation failures") (recorded behaviour HSR3). No premise. Exception (N), not a premise: the
`HashSet`s of `prim::invalid_chars_message` take `RandomState::new`, which panics if the operating
system's random source fails; the model never fails. Placement: internal (private; called by HS01).
Restated as `Theorems.tool_name_validation.validate_tool_name`. -/
theorem _root_.Theorems.tool_name_validation.validate_tool_name («name» : Str) :
    validate_tool_name «name» ⦃ (result : ToolNameValidationResult) =>
      if «name».val = [] then
        result.is_valid = false ∧ result.warnings.val = ["Tool name cannot be empty"]
      else if 128 < «name».val.length then
        result.is_valid = false ∧
        result.warnings.val =
          ["Tool name exceeds maximum length of 128 characters (current: " ++
            toString «name».val.length ++ ")"]
      else
        let patternWarnings : List String :=
          (if utf8Bytes " " <:+: «name».val then
            ["Tool name contains spaces, which may cause parsing issues"] else []) ++
          (if utf8Bytes "," <:+: «name».val then
            ["Tool name contains commas, which may cause parsing issues"] else []) ++
          (if utf8Bytes "-" <+: «name».val ∨ utf8Bytes "-" <:+ «name».val then
            ["Tool name starts or ends with a dash, which may cause parsing issues in some contexts"]
            else []) ++
          (if utf8Bytes "." <+: «name».val ∨ utf8Bytes "." <:+ «name».val then
            ["Tool name starts or ends with a dot, which may cause parsing issues in some contexts"]
            else [])
        if «name».val.all (fun b => decide (b ∈ toolNameChars)) then
          result.is_valid = true ∧ result.warnings.val = patternWarnings
        else
          result.is_valid = false ∧
          result.warnings.val =
            patternWarnings ++
              [ExtModel.toolNameInvalidCharsMessage «name».val,
                "Allowed characters are: A-Z, a-z, 0-9, underscore (_), dash (-), and dot (.)"] ⦄ :=
  rmcp.handler.server.tool_name_validation.validate_tool_name_spec «name»

/--
info: 'Theorems.tool_name_validation.validate_tool_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool_name_validation.validate_tool_name

end rmcp.handler.server.tool_name_validation
