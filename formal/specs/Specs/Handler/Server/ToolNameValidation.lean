/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Handler.Server.ToolNameValidation

@[expose] public section

/-!
# Public API of `crates/rmcp/src/handler/server/tool_name_validation.rs` (HS01)

The one top-level statement of `tool_name_validation.rs`, signed off by the spec owner (Hoang Le
Truong) on 2026-12-08 (decision HSS1) with its theorem docstring, which is reproduced unchanged, and
proved in `formal/proofs/Proofs/Handler/Server/ToolNameValidation.lean`. The private helpers HS02
`validate_tool_name` and HS03 `ToolNameValidationResult::new` are stated in
`formal/proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean`. The theorem docstring keeps
its pre-classification labels: "HSR3" is now bug H69, "HSR4" bug H70 and "HSR9" bug H74 (decision
HSS5, `formal/docs/FINDINGS.md`).

| ID | Function | Statement | Guarantee | Assumptions |
|---|---|---|---|---|
| HS01 | `validate_and_warn_tool_name` | `validate_and_warn_tool_name_spec` | `true` iff the name is not empty, has at most 128 bytes and every byte is one of `A`–`Z`, `a`–`z`, `0`–`9`, `.`, `_`, `-` (`isValidToolName`); a space or comma makes it invalid (H69); nothing about logging; the result rejects nothing (H70) | inherited exception (N) |

## Target

HS01 `validate_and_warn_tool_name` (upstream lines 123–132; `pub fn` of the
`pub mod tool_name_validation`), translated from the patched copy: hunk V1 of translation patch 22
moves the `char` patterns, the `format!` and `HashSet` code and the `tracing` events of the file
into a module `tool_name_validation::prim`, modelled in `formal/trusted/Rmcp/FunsExternal.lean`
(linkage `patch-22`). Its one SDK caller, `ToolRouter::add_route` (`router/tool.rs` line 438), is
not a target, so HS01 is top-level. Restated as
`Theorems.tool_name_validation.validate_and_warn_tool_name`.

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (the feature list
of plan Section 15, human decision H1), with `overflow-checks=true` and `debug-assertions=true`;
Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f` (until 2026-12-11 Charon 0.1.329, Aeneas
`nightly-2026.11.28-b434e6e`). Line numbers are upstream `7caec76` unless marked "patched" (the copy
with translation patches 01–22).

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
lines 436–447; bug H70) is not a target: the statement states validity only. Not covered either:
allocation failure and exception (N).

## Provenance

*Proofs.* The statement is restated as the theorem named in its docstring ("Restated as …"), proved
by the spec theorem in `formal/proofs/Proofs/Handler/Server/ToolNameValidation.lean` and followed by
the assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`. The
restatement stays in the namespace of the function (`theorem _root_.Theorems.…`), so that the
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
