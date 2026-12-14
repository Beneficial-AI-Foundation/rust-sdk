/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Defs.Meta

@[expose] public section

/-!
# Definitions used only by the internal `handler/server` and version-negotiation statements

The definitions were signed off by the spec owner (Hoang Le Truong) on 2026-12-08 together with the
statements (decision HSS1); drafted by AI (Claude Code, `claude-opus-5-5`) for the specification
stage of the `handler/server` cycle (HS01–HS15). This module docstring is new text written at
incorporation, signed off by the spec owner on 2026-12-08 with the other module docstrings of
decision HSS2.

The definitions of `Defs.Handler` that only internal statements use (human decision 2026-11-24 on
`proofs/Proofs/Defs/`, precedent XS3): the handshake test of a version, the last greatest element of
a list (the order of `Iterator::max_by`), the newest version with the handshake and the text of a
version at an index, used by HS04 `negotiate_protocol_version` and its private helpers HS04a–HS04d
(in `formal/proofs/Proofs/Internal/Service/Server.lean`), and the text of a `Cow<'static, str>`
message, used by HS15 `into_tool_argument_error` (in
`formal/proofs/Proofs/Internal/Handler/Server/Router/Tool.lean`). The definitions of the public
statement HS01 (`toolNameChars`, `isValidToolName`) are in `formal/specs/Defs/Handler.lean`, in the
same Lean namespace. Plain definitions only, written from the Rust source; their text (bodies and
docstrings) is the signed-off text of the draft, unchanged.
-/

/-!
Note (decision TRRD11, 2026-12-14; the signed-off module docstring above is unchanged): HS01 is no
longer a public statement; it is restated, unchanged, in
`formal/proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean`, and its definitions stay in
`formal/specs/Defs/Handler.lean` as an exception.
-/

open Aeneas Aeneas.Std
open rmcp
open Defs (utf8Bytes)
open Defs.Meta (versionBytes)

namespace Defs.Handler

/-- **The version has the initialization handshake**: its UTF-8 bytes are lexicographically less
than those of `"2026-07-28"` (`ProtocolVersion::has_initialize`, `model.rs` lines 230–232:
`self.as_str() < Self::NO_INITIALIZE.as_str()`, `NO_INITIALIZE` = `V_2026_07_28`, lines 169, 183;
the value stated by I03 `has_initialize_spec`). A byte order, not a date order (IR1): `""` and
`"1.0"` have it, `"draft"` does not. -/
def hasHandshake (v : model.ProtocolVersion) : Bool :=
  decide (versionBytes v < utf8Bytes "2026-07-28")

/-- **The last greatest element**: the last element `x` of `l` whose key is `≥` the key of every
element of `l` (lexicographic order of byte lists), `none` for the empty list. For a non-empty list
it is `some`, as the byte order is total. This is what `Iterator::max_by` returns (rust-src of the
pinned nightly-2026-11-25: `core/src/iter/traits/iterator.rs` lines 3361–3378, `reduce` of
`cmp::max_by`, `core/src/cmp.rs` lines 1791–1797: the later of two equal elements wins), the order
of `newest_version_with_initialize` (`service/server.rs` line 516:
`left.as_str().cmp(right.as_str())`). -/
def lastGreatest {α : Type} (key : α → List U8) (l : List α) : Option α :=
  l.reverse.find? (fun x => l.all (fun y => decide (key y ≤ key x)))

/-- **The newest version with the handshake**: of the versions that have the handshake, in list
order, the last one whose text is greatest in byte order (`newest_version_with_initialize`,
`service/server.rs` lines 511–518: `filter(has_initialize).max_by(as_str cmp).cloned()`); `none`
when no version has the handshake. -/
def newestWithHandshake (versions : List model.ProtocolVersion) : Option model.ProtocolVersion :=
  lastGreatest versionBytes (versions.filter hasHandshake)

/-- The text bytes of the version at index `i`, `[]` past the end (the statements that use it have
premises keeping every index they read in bounds). -/
def bytesAt (versions : List model.ProtocolVersion) (i : Nat) : List U8 :=
  ((versions[i]?).map versionBytes).getD []

/-- **The text of a `Cow<'static, str>` message**, as bytes: the `str` it dereferences to (`Deref
for Cow`, `alloc/src/borrow.rs` lines 350–355, rust-src of the pinned nightly-2026-11-25): the
borrowed bytes, or the UTF-8 bytes of the owned `String` (as `Defs.Task.resultTypeBytes` for
`ResultType`). -/
def cowBytes : alloc.borrow.Cow Str String → List U8
  | .Borrowed b => b.val
  | .Owned s => utf8Bytes s

end Defs.Handler
