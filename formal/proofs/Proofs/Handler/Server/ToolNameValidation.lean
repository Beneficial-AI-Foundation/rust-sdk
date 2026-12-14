/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.External.WP
public import Proofs.External.String
public import Proofs.External.ElicitationSchema
public import Proofs.Model.Skill.Common
public import Proofs.Transport.Auth

@[expose] public section

/-!
# Spec theorems for `handler/server/tool_name_validation.rs` (HS01–HS03)

HS03 `ToolNameValidationResult::new` (upstream lines 20–24, `ORIGINAL`), HS02 `validate_tool_name`
(lines 27–108; patched lines 26–83, hunk V1 of patch 22) and HS01 `validate_and_warn_tool_name`
(lines 123–132, patch 22). All three are restated in
`formal/proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean`: HS03 and HS02 are private,
and HS01 is intermediate, called by `ToolRouter::add_route`, proved as TRR03 (linkage `patch-25`)
(human decision TRRD11, 2026-12-14). HS01's signed-off docstring, reproduced byte for byte, still
says "Placement: top-level, `Specs`"; decision TRRD11 supersedes that sentence. Definitions:
`Defs.Handler.toolNameChars`, `Defs.Handler.isValidToolName` (`formal/specs/Defs/Handler.lean`).

Statements as signed off by the spec owner (Hoang Le Truong) on 2026-12-08, with their signed-off
theorem docstrings, copied from the draft byte for byte (checked mechanically, comments stripped and
whitespace normalised). Line citations: upstream `7caec76` unless marked "patched" (the copy with
translation patches 01–22).

Proved by unfolding the patched body with the byte models of its `prim` helpers (`contains`,
`starts_with`, `ends_with`, `too_long_message`, `invalid_chars_message`, `issue_tool_name_warning`).
The test of the allowed set is related to the trusted model `ExtModel.toolNameAllowedByte` by
`Defs.Handler.decide_mem_toolNameChars` (checked by `decide +kernel` over the 256 byte values);
HS02 then splits on the seven byte tests, HS01 follows from HS02 (`step`).
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

namespace Defs.Handler

/-- Membership in `Defs.Handler.toolNameChars` (written from the Rust literal) is the trusted byte
test `ExtModel.toolNameAllowedByte` of the `prim` model, checked by `decide +kernel` over the 256
byte values. -/
theorem decide_mem_toolNameChars (b : U8) :
    decide (b ∈ toolNameChars) = ExtModel.toolNameAllowedByte b := by
  have key : ∀ n < 256, decide (ExtModel.byte n ∈ toolNameChars) =
      ExtModel.toolNameAllowedByte (ExtModel.byte n) := by decide +kernel
  have hb : b = ExtModel.byte b.val :=
    (Proofs.Model.Skill.eq_byte_iff b b.val (Proofs.Transport.Auth.u8_val_lt b)).2 rfl
  have hk := key b.val (Proofs.Transport.Auth.u8_val_lt b)
  rwa [← hb] at hk

end Defs.Handler

/-! ## HS01–HS03: tool-name validation (`tool_name_validation.rs` lines 11–132) -/

namespace rmcp.handler.server.tool_name_validation

/-- **Spec theorem for
`rmcp::handler::server::tool_name_validation::ToolNameValidationResult::new`** (HS03)

Exactly the struct `{ is_valid, warnings }` of its two arguments (lines 20–24). No premise.
Placement: internal (private; called by HS02). Restated as
`Theorems.tool_name_validation.ToolNameValidationResult.new`. -/
@[step]
theorem ToolNameValidationResult.new_spec (is_valid : Bool) (warnings : alloc.vec.Vec String) :
    ToolNameValidationResult.new is_valid warnings ⦃
      (result : ToolNameValidationResult) =>
      result = { is_valid, warnings } ⦄ := by
  simp only [ToolNameValidationResult.new, WP.spec_ok]

/-- The UTF-8 bytes of the one-character string `" "` (the `char` pattern of hunk V1). -/
theorem utf8_singleton_space : ExtModel.utf8 (String.singleton ' ') = utf8Bytes " " := by
  decide +kernel
/-- The UTF-8 bytes of the one-character string `","` (the `char` pattern of hunk V1). -/
theorem utf8_singleton_comma : ExtModel.utf8 (String.singleton ',') = utf8Bytes "," := by
  decide +kernel
/-- The UTF-8 bytes of the one-character string `"-"` (the `char` pattern of hunk V1). -/
theorem utf8_singleton_dash : ExtModel.utf8 (String.singleton '-') = utf8Bytes "-" := by
  decide +kernel
/-- The UTF-8 bytes of the one-character string `"."` (the `char` pattern of hunk V1). -/
theorem utf8_singleton_dot : ExtModel.utf8 (String.singleton '.') = utf8Bytes "." := by
  decide +kernel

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
@[step]
theorem validate_tool_name_spec («name» : Str) :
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
                "Allowed characters are: A-Z, a-z, 0-9, underscore (_), dash (-), and dot (.)"] ⦄ := by
  have hU : 4294967295 ≤ Usize.max := by
    simp only [Usize.max, Usize.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have h0 : 0 < Usize.max := by omega
  have h1 : 1 < Usize.max := by omega
  have h2 : 2 < Usize.max := by omega
  have h3 : 3 < Usize.max := by omega
  have h4 : 4 < Usize.max := by omega
  have h5 : 5 < Usize.max := by omega
  by_cases he : name.val = []
  · simp [validate_tool_name, core.str.Str.is_empty, he,
      Proofs.External.ElicitationSchema.to_owned_toStr, lift, Std.Array.to_slice,
      alloc.slice.Slice.into_vec, ToolNameValidationResult.new, alloc.vec.Vec.val, Slice.from_val]
  by_cases hl : 128 < name.val.length
  · simp [validate_tool_name, core.str.Str.is_empty, he, hl, core.str.Str.len,
      handler.server.tool_name_validation.prim.too_long_message, lift, Std.Array.to_slice,
      alloc.slice.Slice.into_vec, ToolNameValidationResult.new, alloc.vec.Vec.val, Slice.from_val]
  have hall : («name».val.all fun b => decide (b ∈ toolNameChars)) =
      «name».val.all ExtModel.toolNameAllowedByte := by
    congr 1; funext b; exact decide_mem_toolNameChars b
  rw [hall]
  simp only [validate_tool_name, core.str.Str.is_empty, he, core.str.Str.len,
    handler.server.tool_name_validation.prim.contains,
    handler.server.tool_name_validation.prim.starts_with,
    handler.server.tool_name_validation.prim.ends_with,
    handler.server.tool_name_validation.prim.invalid_chars_message,
    utf8_singleton_space, utf8_singleton_comma, utf8_singleton_dash, utf8_singleton_dot,
    Proofs.External.ElicitationSchema.to_owned_toStr, bind_ok]
  have hE : («name».val.isEmpty = true) = False := by simp [he]
  have hL : (Slice.len «name» > 128#usize) = False := by
    simp only [eq_iff_iff, iff_false, gt_iff_lt, UScalar.lt_equiv]; scalar_tac
  have hl' : «name».val.length ≤ 128 := Nat.le_of_not_lt hl
  simp only [hE, hL, ite_false]
  by_cases a1 : utf8Bytes " " <:+: «name».val <;>
  by_cases a2 : utf8Bytes "," <:+: «name».val <;>
  by_cases a3 : utf8Bytes "-" <+: «name».val <;> by_cases a4 : utf8Bytes "-" <:+ «name».val <;>
  by_cases a5 : utf8Bytes "." <+: «name».val <;> by_cases a6 : utf8Bytes "." <:+ «name».val <;>
  by_cases a7 : «name».val.all ExtModel.toolNameAllowedByte <;>
  simp [a1, a2, a3, a4, a5, a6, a7, Proofs.External.WP.push_eq_ok, ToolNameValidationResult.new,
    alloc.vec.Vec.from_val, h0, h1, h2, h3, h4, h5, hl']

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
@[step]
theorem validate_and_warn_tool_name_spec («name» : Str) :
    validate_and_warn_tool_name «name» ⦃ (result : Bool) =>
      result = isValidToolName «name».val ⦄ := by
  unfold validate_and_warn_tool_name
  apply WP.spec_bind (validate_tool_name_spec «name»)
  intro r hr
  have hv : r.is_valid = isValidToolName «name».val := by
    simp only [isValidToolName]
    by_cases h1 : «name».val = []
    · rw [ite_eq_left h1] at hr; simp [hr.1, h1]
    rw [ite_eq_right h1] at hr
    by_cases h2 : 128 < «name».val.length
    · rw [ite_eq_left h2] at hr; simp [hr.1, h2]
    rw [ite_eq_right h2] at hr
    by_cases h3 : («name».val.all fun b => decide (b ∈ toolNameChars)) = true
    · rw [ite_eq_left h3] at hr; simp [hr.1, h1, Nat.le_of_not_lt h2, h3]
    · rw [ite_eq_right h3] at hr
      simp only [Bool.not_eq_true] at h3
      simp [hr.1, h3]
  simp only [alloc.vec.Vec.is_empty,
    handler.server.tool_name_validation.prim.issue_tool_name_warning, bind_ok]
  split <;> simp [hv]

end rmcp.handler.server.tool_name_validation
