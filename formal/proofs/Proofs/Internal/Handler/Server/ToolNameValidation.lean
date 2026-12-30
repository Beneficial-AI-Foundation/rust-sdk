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
# Internal spec file for `tool_name_validation.rs` (HS03, HS02, HS01)

| ID | Function | Statement | Guarantee | Assumptions |
|---|---|---|---|---|
| HS03 | `ToolNameValidationResult::new` (private) | `ToolNameValidationResult.new_spec` | `{is_valid, warnings}` | none |
| HS02 | `validate_tool_name` (private) | `validate_tool_name_spec` | empty: invalid, `["Tool name cannot be empty"]`; over 128 bytes: invalid, the "exceeds maximum length of 128 characters (current: n)" text with the byte count (H67); else the space, comma, dash, dot warnings in that order, then invalid with the opaque invalid-characters warning (H75) and the "Allowed characters" line if a byte is outside the set, valid otherwise; the second length check is dead (H68) | inherited exception (N) |
| HS01 | `validate_and_warn_tool_name` | `validate_and_warn_tool_name_spec` | `true` iff the name is not empty, has at most 128 bytes and every byte is one of `A`–`Z`, `a`–`z`, `0`–`9`, `.`, `_`, `-` (`isValidToolName`); a space or comma makes it invalid (H69); nothing about logging; the result rejects nothing (H70) | inherited exception (N) |

`tool_name_validation.rs` has no top-level statement. Its private helpers HS03
`ToolNameValidationResult::new` (upstream lines 20–24, `ORIGINAL`; called by HS02) and HS02
`validate_tool_name` (lines 27–108; patched lines 26–83, hunk V1 of translation patch 22; called by
HS01) are stated here, signed off by the spec owner (Hoang Le Truong) on 2026-12-08 (decision HSS1)
with their theorem docstrings, which are reproduced unchanged; HS02's keeps its pre-classification
labels "HSR1", "HSR2", "HSR3" (now bugs H67, H68, H69; decision HSS5). Its public function HS01
`validate_and_warn_tool_name` is called by `ToolRouter::add_route`, proved as TRR03 (linkage
`patch-25`), so it is intermediate and restated here too (human decision TRRD11, 2026-12-14; until
then it was top-level and restated in `formal/specs/Specs/Handler/Server/ToolNameValidation.lean`).
HS01 was signed off on 2026-12-08 (decision HSS1) with its theorem docstring, which is reproduced
byte for byte; that docstring still says "Placement: top-level, `Specs`", a sentence superseded by
decision TRRD11. It keeps its pre-classification labels: "HSR3" is now bug H69, "HSR4" bug H70 and
"HSR9" bug H74 (decision HSS5, `formal/docs/FINDINGS.md`). HS02 uses `Defs.Handler.toolNameChars`
(`formal/specs/Defs/Handler.lean`). Exception (N), the no-content rule for
`ExtModel.toolNameInvalidCharsMessage` (decisions HSD3, HSD8), the translated configuration and the
items not covered are as in the sections below.

## Target of HS01

HS01 `validate_and_warn_tool_name` (upstream lines 123–132; `pub fn` of the
`pub mod tool_name_validation`), translated from the patched copy: hunk V1 of translation patch 22
moves the `char` patterns, the `format!` and `HashSet` code and the `tracing` events of the file
into a module `tool_name_validation::prim`, modelled in `formal/trusted/Rmcp/FunsExternal.lean`
(linkage `patch-22`). Its one SDK caller, `ToolRouter::add_route` (`router/tool.rs` line 438; line
488 of the copy with translation patches 01–25), is proved as TRR03 (linkage `patch-25`;
`formal/proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`), so HS01 is intermediate (human
decision TRRD11; until 2026-12-14 it was top-level and restated in
`formal/specs/Specs/Handler/Server/ToolNameValidation.lean`). Restated here as
`Theorems.tool_name_validation.validate_and_warn_tool_name`.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (the feature list
of plan Section 15, human decision H1), with `overflow-checks=true` and `debug-assertions=true`;
Charon 0.1.343, Aeneas `nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas
`nightly-2026.12.08-0a8562f`; until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).
Line numbers are upstream `7caec76` unless marked "patched" (the copy with translation patches
01–22).

Definitions used: `Defs.Handler.isValidToolName` and `Defs.Handler.toolNameChars`
(`formal/specs/Defs/Handler.lean`), written from the Rust literal and checks, not copied from the
trusted model `ExtModel.toolNameAllowedByte`.

## Premises and exceptions

No premise. Inherited exception, **not a premise**: **(N)** the `HashSet`s of
`invalid_chars_message` (reached through HS02) take `RandomState::new`, which panics if the
operating system's random source fails; the model never fails (accepted, human decision 2026-12-08).
The `tracing` events of `issue_tool_name_warning` are `ok ()` in the model (decision HSD6): the
statement says nothing about logging.

## Not covered

Not translated, so no statement: the derived `Debug`, `Clone`, `PartialEq`, `Eq` of the private
`ToolNameValidationResult` (line 12) and upstream's `mod tests` (lines 133–261). The events of
`issue_tool_name_warning` (lines 110–121; patched `prim`, hunk V1) are modelled as `ok ()` (decision
HSD6), so their log output has no statement (bug H74, the tool name written to the log without
escaping by rmcp). The registration of a tool (`ToolRouter::add_route`, `merge`, `router/tool.rs`
lines 436–447; bug H70) is stated by TRR03 and TRR04 (`Router/Tool.lean`); this statement
states validity only. Not covered either: allocation failure and exception (N).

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

/-- **Spec theorem for `rmcp::handler::server::tool_name_validation::validate_and_warn_tool_name`**
(HS01)

`true` exactly when the name is valid (`Defs.Handler.isValidToolName name.val`): not empty, at most
128 bytes, and every byte one of `A`–`Z`, `a`–`z`, `0`–`9`, `.`, `_`, `-` (lines 123–132: the
`is_valid` of `validate_tool_name`, HS02). For a UTF-8 name (every Rust `&str`) the last condition
is "every character is one of these ASCII characters". A name with a space or a comma is invalid
(HSR3); a leading or trailing `-` or `.` is valid. When there are warnings, the function also emits
`tracing` events (`issue_tool_name_warning`, lines 110–121; patched `prim`, hunk V1), modelled as
`ok ()`: this statement says nothing about logging. No premise. Exception (N), not a premise: the
`HashSet`s of `invalid_chars_message` (reached through HS02) take `RandomState::new`, which panics
if the operating system's random source fails; the model never fails.

Recorded behaviour HSR4 (not a claim of this statement): the result does not reject or block
anything, as intended: the module doc states the rules as SHOULD (lines 3, 7) and the warning text
says "Tool registration will proceed, but this may cause compatibility issues." (line 116). Its one
SDK caller, `ToolRouter::add_route` (`router/tool.rs` lines 436–440; also through `merge`, lines
442–447), discards it and inserts the route whatever the name: a tool named `""`, `"bad name"`, a
200-byte name or one with Cyrillic homoglyphs (`"t\u{43e}\u{43e}l"`) is registered and listed by
`list_all` (scratch probe of round 1). Agent-safety note: a host or an LLM agent must not take "the
SDK validates tool names" to mean that a listed tool name conforms to the SEP; names that look alike
(homoglyphs, invisible characters) reach the client unchanged, and only a `WARN` log records the
violation; the name is formatted into that log line without escaping by rmcp (HSR9, second route,
filed under HSR9 by the owner, human decision 2026-12-08). `add_route` stores the route with
`HashMap::insert` (`router/tool.rs` line 439), so a later route with the same name silently replaces
an earlier one, and `merge` lets a later tool shadow an earlier one. Placement: top-level, `Specs`.
Restated as `Theorems.tool_name_validation.validate_and_warn_tool_name`. -/
theorem _root_.Theorems.tool_name_validation.validate_and_warn_tool_name («name» : Str) :
    validate_and_warn_tool_name «name» ⦃ (result : Bool) =>
      result = isValidToolName «name».val ⦄ :=
  rmcp.handler.server.tool_name_validation.validate_and_warn_tool_name_spec «name»

/--
info: 'Theorems.tool_name_validation.validate_and_warn_tool_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tool_name_validation.validate_and_warn_tool_name

end rmcp.handler.server.tool_name_validation
