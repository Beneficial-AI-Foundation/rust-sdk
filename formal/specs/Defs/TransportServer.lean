/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal
public import Defs.Bytes
public import Defs.IntParse
public import Defs.Skill

@[expose] public section

/-!
# Definitions for the top-level `transport/` statements of drafter A (TR03, TR08, TR09)

Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-10 for the specification stage
of the `transport/` cycle (round 1, drafter A; targets of human decision TRD1; round-1 and round-2
fixes of the same day). Spec owner: Hoang Le Truong. Signed off by the spec owner on 2026-12-10
(TRD16). Imported from the `Defs` root since the sign-off. The statements are proved in
`formal/proofs/Proofs/Transport/TransportServer.lean` and restated in
`formal/specs/Specs/Transport/Common/ServerSideHttp.lean` (TR03) and
`formal/specs/Specs/Transport/StreamableHttpServer/Session/Local.lean` (TR08, TR09).

Only the namespace `Defs.TransportServer`, used by top-level statements, is here (lead decision
under human decision TRD14, accepted (TRD17)); as a `Defs` module it imports only Aeneas, `Rmcp`,
`RmcpExternal` and other `Defs` modules (`formal/CONTRIBUTING.md`, "Library layering"). The
definitions of drafter A used only by internal statements are in `Proofs` modules: `Defs.Text`
(`Proofs/Defs/Text.lean`), `Defs.HttpHeader` (`Proofs/Defs/HttpHeader.lean`) and `Defs.Tower`
(`Proofs/Defs/TowerHttp.lean`, lead decision under TRD14, accepted (TRD17)), in the `Proofs` root
since the sign-off.

The definitions are written from the Rust source (upstream `7caec76`; for the patch-23 targets the
patched copy, whose lines are marked "patched") and the sources of the crates it calls, not
copied from the trusted models of `formal/trusted/Rmcp/FunsExternal.lean`. Library line numbers
are those of `rust-src` of the pinned toolchain `nightly-2026-11-25` (`library/core/src/…`) and of
`uuid-1.26.1` (the crate version of `PINNED_DEPS` in `scripts/aeneas-translate.sh`). They use the
trusted names only where the statement must name a trusted type: the error kinds
`ExtModel.IntErrorKind` and `core.time.Duration`. The lowercase hexadecimal digit is the
signed-off `Defs.Skill.isLowerHexDigit` (K06), reused, not redefined.
-/

open Aeneas Aeneas.Std

/-! ## Session ids (TR03) -/

namespace Defs.TransportServer

/-- **The bytes of a hyphenated lowercase version-4 UUID** (RFC 9562 §4 and §5.4). `Uuid::new_v4`
(`uuid-1.26.1/src/v4.rs` lines 33–39) masks 128 random bits with
`0xFFFFFFFFFFFF4FFFBFFFFFFFFFFFFFFF` and sets `0x40008000000000000000`: the version nibble is `4`
and the top two bits of the variant nibble are `10`. Its `Display` (`src/fmt.rs` lines 31–35,
`LowerHex`, lines 55–59, through `as_hyphenated`) is the hyphenated lowercase form
(`format_hyphenated`, lines 203–234: the 32 digits of `format_simple`, lines 189–201, with the
lowercase digits of `nibble_to_hex`, lines 184–187, and `-` inserted at 8, 13, 18, 23). So: 36
bytes, `-` (45) at the positions 8, 13, 18 and 23, the version digit `4` (52) at position 14, a
variant digit `8`, `9`, `a` or `b` (56, 57, 97, 98) at position 19, and a lowercase hexadecimal
digit (`Defs.Skill.isLowerHexDigit`, `0`–`9` or `a`–`f`) everywhere else. This holds for every value
of the 122 random bits, so it is a fact about every session id, not about a particular one (review
rule "`transport/` values", human decision of 2026-12-09). -/
def isSessionIdText (l : List U8) : Bool :=
  decide (l.length = 36) &&
    (List.range 36).all (fun i =>
      match l[i]? with
      | none => false
      | some b =>
        if i = 8 ∨ i = 13 ∨ i = 18 ∨ i = 23 then decide (b.val = 45)
        else if i = 14 then decide (b.val = 52)
        else if i = 19 then decide (b.val ∈ [56, 57, 97, 98])
        else Defs.Skill.isLowerHexDigit b)

/-! ## Event ids (TR08) -/

/-- **The outcome of an unsigned `from_str` in radix 10 with the maximum `max`** (`usize::from_str`
with `max = usize::MAX`, `u64::from_str` with `max = u64::MAX`; `core/src/num/mod.rs`,
`from_str_int_impl`, line 1608, instantiated for the unsigned types at line 1881, with `from_str`
at line 1649 and `from_ascii_bytes_radix_impl`, lines 1784–1875): empty input is `Empty` (lines
1792–1794); a lone `+` or `-` is `InvalidDigit` (lines 1800–1802); one leading `+` is dropped (line
1803; a `-` is not, line 1804 applies to signed types only, so it is an invalid digit); then,
reading the digits from the left, the first prefix of digits whose value exceeds `max` gives
`PosOverflow`, and otherwise any byte that is not an ASCII digit gives `InvalidDigit`. Since a
longer prefix of digits never has a smaller value, overflow happens before the first non-digit
exactly when the leading digits (`List.takeWhile`) exceed `max`. Leading zeros are allowed. -/
def parseUnsigned (max : Nat) (s : List U8) : Except ExtModel.IntErrorKind Nat :=
  let digitsOutcome (ds : List U8) : Except ExtModel.IntErrorKind Nat :=
    if max < IntParse.digitsValue (ds.takeWhile IntParse.isAsciiDigit) then .error .PosOverflow
    else if ds.all IntParse.isAsciiDigit then .ok (IntParse.digitsValue ds)
    else .error .InvalidDigit
  match s with
  | [] => .error .Empty
  | [c] =>
    if c = IntParse.plus ∨ c = IntParse.minus then .error .InvalidDigit else digitsOutcome [c]
  | c :: rest => if c = IntParse.plus then digitsOutcome rest else digitsOutcome (c :: rest)

/-- **The byte `/`** (47), the separator of `<index>/<request_id>` (`session/local.rs` line 182,
the doc comment of `EventId`; line 215, `split_once("/")`). -/
def slash : U8 := 47#u8

/-- **The outcome of `EventId::from_str`** as numbers (`session/local.rs` lines 212–230): if the
text has a `/`, it is split at the first one (`str::split_once`, line 215; `core/src/str/mod.rs`
lines 2005–2009, the first match); the part before is the index (`usize`, line 216) and the part
after the request id (`u64`, line 217), parsed in that order, the first failing parse giving its
error kind; the result is `(some request id, index)`. Without a `/` the whole text is the index
and the result is `(none, index)` (line 223). Both error paths are reported as `InvalidIndex` by
the code (recorded behaviour TRSR-A1); this definition gives only the error kind. -/
def eventIdOf (s : List U8) : Except ExtModel.IntErrorKind (Option Nat × Nat) :=
  match s.findIdx? (· = slash) with
  | none => (parseUnsigned Usize.max s).map (fun index => (none, index))
  | some i => do
    let index ← parseUnsigned Usize.max (s.take i)
    let requestId ← parseUnsigned U64.max (s.drop (i + 1))
    pure (some requestId, index)

/-! ## Durations (TR09) -/

/-- **`Duration::from_secs(n)`**: `n` whole seconds and no nanoseconds (`core/src/time.rs` lines
306–308, `Duration { secs, nanos: Nanoseconds::ZERO }`). -/
def seconds (n : U64) : core.time.Duration :=
  { secs := n, nanos := 0#u32, nanos_lt := by decide }

end Defs.TransportServer
