/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Defs.Bytes
public import Proofs.Defs.MetadataResolver
public import Proofs.Defs.AuthMetadata

@[expose] public section

/-!
# Shared text helpers of the internal `transport/` statements

Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-10 for the specification stage
of the `transport/` cycle (drafter A, round-1 fixes; moved here in the round-2 fixes, human decision
TRD14). Spec owner: Hoang Le Truong. Signed off by the spec owner on 2026-12-10 (TRD16). Imported
from the `Proofs` root since the sign-off. Used only by internal statements (TR02, TR12–TR13c,
proved in `formal/proofs/Proofs/Transport/TransportServer.lean`; TR24–TR26 through
`Defs.Tower.originValue?`, proved in `formal/proofs/Proofs/Transport/TransportClient.lean`; restated
in `formal/proofs/Proofs/Internal/Transport/Common/HttpHeader.lean` and
`formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`), hence a `Proofs` module
(human decision 2026-11-24).

Written from the Rust library sources (`rust-src` of the pinned toolchain `nightly-2026-11-25`,
`library/core/src/…`), not copied from the trusted models of
`formal/trusted/Rmcp/FunsExternal.lean`. Reused signed-off definitions:
`Defs.AuthMetadata.isUnicodeWhitespace` (A07, `char::is_whitespace`) and
`Defs.MetadataResolver.asciiToLower` (N11, `u8::to_ascii_lowercase`).

Text is handled at the level of characters where the Rust code works on `char`s (the `&str`
helpers), through `textOf`, the Lean `String` whose UTF-8 encoding is a given byte list; the
statements that use it assume or prove that the bytes are UTF-8. Byte offsets are UTF-8 byte
counts, `byteLength`.
-/

open Aeneas Aeneas.Std

namespace Defs.Text

/-- **The text of a byte list**: the Lean `String` whose UTF-8 encoding is `l` (Lean's
`String.fromUTF8?`, which accepts exactly the encodings of lists of Unicode scalar values, the set
Rust's `core::str::from_utf8` accepts, `core/src/str/converts.rs` lines 89–98 with
`run_utf8_validation`, `core/src/str/validations.rs` line 126), or `""` if `l` is not valid UTF-8.
A statement uses it only for bytes it knows to be UTF-8 (a premise `ExtModel.IsUtf8 l`, or ASCII
bytes); then `utf8Bytes (textOf l) = l`. Written with Lean's decoder directly, not through the
trusted `ExtModel.strOfBytes?` (equal by definition), so that the statements do not read their
bytes through a model of the code they check. -/
def textOf (l : List U8) : String :=
  (String.fromUTF8? ⟨(l.map (fun b => b.val.toUInt8)).toArray⟩).getD ""

/-- **The number of UTF-8 bytes of a string** (`str::len`, `core/src/str/mod.rs` lines 155–157,
`self.as_bytes().len()`: the length in bytes, not in `char`s). -/
def byteLength (s : String) : Nat := (utf8Bytes s).length

/-- **The leading white space of a string**: its longest prefix of `White_Space` characters
(`Defs.AuthMetadata.isUnicodeWhitespace`), the part that `str::trim_start` removes
(`core/src/str/mod.rs` lines 2245–2247, `self.trim_start_matches(char::is_whitespace)`;
`trim_start_matches`, lines 2444–2452, drops the matches from the front). -/
def leadingWhitespace (s : String) : String :=
  String.ofList (s.toList.takeWhile Defs.AuthMetadata.isUnicodeWhitespace)

/-- **`str::eq_ignore_ascii_case` on bytes** (`core/src/str/mod.rs` lines 2875–2877,
`self.as_bytes().eq_ignore_ascii_case(other.as_bytes())`; `<[u8]>::eq_ignore_ascii_case`,
`core/src/slice/ascii.rs` lines 66–87: equal lengths, then every pair of bytes equal after
`u8::to_ascii_lowercase`, `u8::eq_ignore_ascii_case`, `core/src/num/mod.rs` line 744). The byte
lowercasing is the signed-off `Defs.MetadataResolver.asciiToLower` (`u8::to_ascii_lowercase`,
`core/src/num/mod.rs` lines 717–720: `*self | (self.is_ascii_uppercase() as u8 *
ASCII_CASE_MASK)`, with `ASCII_CASE_MASK = 0b0010_0000`, line 591; `A`–`Z` to `a`–`z`, every other
byte unchanged). -/
def eqIgnoreAsciiCase (a b : List U8) : Bool :=
  decide (a.map Defs.MetadataResolver.asciiToLower = b.map Defs.MetadataResolver.asciiToLower)

end Defs.Text
